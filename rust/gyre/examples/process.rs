//! Local four-process committee. Pipes carry only public setup, protocol frames and approvals.
use gyre::{
    circuit::Form,
    coordinator::{Book, Coordinator, Event},
    member::Member,
    message::DONE,
    online::request,
    task::{Committee, Held, Identity, Kind, Share, Sharing, Task},
    transport::link_record,
};
use std::{
    fs,
    io::{self, BufRead, Read, Write},
    path::PathBuf,
    process::{Child, Command, Stdio},
};
fn random<const N: usize>() -> [u8; N] {
    let mut b = [0; N];
    getrandom::fill(&mut b).unwrap();
    b
}
fn put(mut w: impl Write, b: &[u8]) {
    w.write_all(&u32::try_from(b.len()).unwrap().to_be_bytes())
        .unwrap();
    w.write_all(b).unwrap();
    w.flush().unwrap()
}
fn get(mut r: impl Read) -> Vec<u8> {
    let mut n = [0; 4];
    r.read_exact(&mut n).unwrap();
    let len = u32::from_be_bytes(n) as usize;
    assert!(len <= 32 * 1024 * 1024);
    let mut b = vec![0; len];
    r.read_exact(&mut b).unwrap();
    b
}
fn committee(keys: Vec<Vec<u8>>, label: [u8; 32]) -> Committee {
    Committee {
        keys,
        label,
        links: vec![],
        origin: [0; 64],
        parent: [0; 64],
        f: 1,
        t: 3,
    }
}
fn task(c: &Committee, s: Option<Sharing>) -> Task {
    let sign = s.is_some();
    Task {
        committee: c.clone(),
        sharing: s,
        kind: if sign { Kind::Sign } else { Kind::Keygen },
        attempts: if sign { 8 } else { 0 },
        at_once: usize::from(sign),
        form: Form::Short,
        target: None,
    }
}
fn worker(i: u32) {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let me = Identity::new(&random()).unwrap();
    put(&mut output, &me.public);
    let label = get(&mut input).try_into().unwrap();
    let mut c = committee((0..4).map(|_| get(&mut input)).collect(), label);
    assert_eq!(me.public, c.keys[i as usize - 1]);
    let purpose = c.purpose().unwrap();
    let link = me.link_seed(&purpose, &random());
    let record = link_record(&me, &link, &purpose, &random());
    put(&mut output, &record);
    c.links = (0..4).map(|_| get(&mut input)).collect();
    assert!(c.valid() && c.links[i as usize - 1] == record);
    let mut share: Option<Share> = None;
    let mut member: Option<Member> = None;
    let mut choices: [Option<Vec<u8>>; 3] = [None, None, None];
    loop {
        let cmd = get(&mut input);
        let data = &cmd[1..];
        let answer = match cmd[0] {
            0 => break,
            1 => {
                let held = share.as_ref().map_or(Held::Nothing, Held::Whole);
                let (m, hello) = Member::join(
                    &me,
                    task(&c, share.as_ref().map(|s| s.sharing.clone())),
                    i,
                    &link,
                    held,
                    &random(),
                )
                .unwrap();
                member = Some(m);
                hello
            }
            2 => {
                let m = member.as_mut().unwrap();
                let mut ans = m.step(Some(&me), data).expect("protocol step");
                if ans == [DONE] && share.is_none() {
                    if let Some((s, cert)) = m.take_share(Held::Nothing) {
                        share = Some(s);
                        ans = cert;
                    }
                }
                ans
            }
            3 => {
                let slot = data[0] as usize;
                let msg = &data[1..];
                let prev = &mut choices[slot];
                if prev.as_ref().is_some_and(|p| p != msg) {
                    vec![]
                } else {
                    *prev = Some(msg.to_vec());
                    assert!(member.as_mut().unwrap().approve(&c.name(), b"", msg));
                    let pk = share.as_ref().unwrap().sharing.key.encoded();
                    let mut x = mldsa::Xof::shake256();
                    x.absorb(pk);
                    x.absorb(data);
                    let mut context = vec![71, 66, 50, data[0]];
                    context.extend(mldsa::Xof::shake256().with(pk).digest32());
                    me.sign(&context, &x.digest64(), &random())
                }
            }
            _ => panic!("unknown command"),
        };
        put(&mut output, &answer)
    }
}
struct Peer(Child);
impl Peer {
    fn send(&mut self, b: &[u8]) {
        put(self.0.stdin.as_mut().unwrap(), b)
    }
    fn recv(&mut self) -> Vec<u8> {
        get(self.0.stdout.as_mut().unwrap())
    }
    fn call(&mut self, op: u8, b: &[u8]) -> Vec<u8> {
        self.send(&[&[op][..], b].concat());
        self.recv()
    }
}
impl Drop for Peer {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
fn begin(peers: &mut [Peer], t: Task, book: &Book) -> Coordinator {
    let hellos: Vec<_> = peers.iter_mut().map(|p| Some(p.call(1, &[]))).collect();
    Coordinator::new(t, book.clone(), &hellos).expect("coordinator")
}
fn drive(peers: &mut [Peer], co: &mut Coordinator) -> Event {
    for _ in 0..512 {
        let replies = co
            .outgoing()
            .into_iter()
            .map(|(i, m)| (i, Some(peers[i as usize - 1].call(2, &m))))
            .collect();
        match co.incoming(replies) {
            Event::Continue => (),
            e => return e,
        }
    }
    panic!("round limit")
}
fn main() {
    let arg = std::env::args().nth(1).unwrap();
    if arg == "--worker" {
        return worker(std::env::args().nth(2).unwrap().parse().unwrap());
    }
    let out = PathBuf::from(arg);
    let mut peers: Vec<_> = (1..=4)
        .map(|i| {
            Peer(
                Command::new(std::env::current_exe().unwrap())
                    .arg("--worker")
                    .arg(i.to_string())
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .spawn()
                    .unwrap(),
            )
        })
        .collect();
    let mut c = committee(peers.iter_mut().map(Peer::recv).collect(), random());
    for p in &mut peers {
        p.send(&c.label);
        for k in &c.keys {
            p.send(k)
        }
    }
    c.links = peers.iter_mut().map(Peer::recv).collect();
    for p in &mut peers {
        for l in &c.links {
            p.send(l)
        }
    }
    assert!(c.valid());
    fs::write(out.join("members"), c.keys.concat()).unwrap();
    let mut book = Book::new(&c.name(), 4, 1);
    let mut co = begin(&mut peers, task(&c, None), &book);
    let Event::Key(sharing, holders, _) = drive(&mut peers, &mut co) else {
        panic!("DKG")
    };
    assert_eq!(holders.len(), 4);
    book = co.book().clone();
    let key = sharing.key.encoded();
    fs::write(out.join("issuer.raw"), key).unwrap();
    println!("READY");
    io::stdout().flush().unwrap();
    let mut lines = io::stdin().lock().lines();
    for (slot, name) in ["root", "leaf", "denial"].iter().enumerate() {
        let msg = if slot == 2 {
            b"two approvals".to_vec()
        } else {
            assert_eq!(lines.next().unwrap().unwrap(), *name);
            fs::read(out.join(format!("{name}.tbs"))).unwrap()
        };
        for attempt in 0..32 {
            let mut co = begin(&mut peers, task(&c, Some(*sharing.clone())), &book);
            assert!(matches!(drive(&mut peers, &mut co), Event::Ready));
            for (i, m) in co.outgoing() {
                peers[i as usize - 1].call(2, &m);
            }
            let mut receipts = vec![];
            for (i, p) in peers.iter_mut().enumerate() {
                if (slot == 2 && i >= 2) || (slot < 2 && i == 3 - slot) {
                    continue;
                }
                let mut data = vec![slot as u8];
                data.extend_from_slice(&msg);
                let receipt = p.call(3, &data);
                assert!(!receipt.is_empty());
                receipts.push(i as u8);
                receipts.extend(receipt);
                if slot < 2 {
                    data[1] ^= 1;
                    assert!(p.call(3, &data).is_empty());
                }
            }
            assert!(co.sign(&request(b"", &msg).unwrap(), &[], &[]));
            let event = drive(&mut peers, &mut co);
            if slot == 2 {
                assert!(matches!(event, Event::Failed));
                println!("DENIED");
                break;
            }
            match event {
                Event::Signature(sig, _) => {
                    harness::stock::assert_verifies(key, b"", &msg, &sig);
                    let mut changed = msg.clone();
                    changed[0] ^= 1;
                    harness::stock::assert_refused(key, b"", &changed, &sig);
                    fs::write(out.join(format!("{name}.sig")), sig).unwrap();
                    fs::write(out.join(format!("{name}.votes")), receipts).unwrap();
                    println!("SIGNED {name}");
                    io::stdout().flush().unwrap();
                    break;
                }
                Event::Exhausted(_) => assert!(attempt < 31),
                _ => panic!("signing failed"),
            }
        }
    }
    for p in &mut peers {
        p.send(&[0]);
        assert!(p.0.wait().unwrap().success());
    }
}
