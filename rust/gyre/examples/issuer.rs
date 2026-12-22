//! Research harness only. All committee members live in this one process.
#[path = "support/net.rs"]
mod net;
use gyre::task::Kind;
use harness::{Meter, seed::Seeds};
use net::Net;
use std::{
    fs,
    io::{self, BufRead, Write},
    path::PathBuf,
};

fn main() {
    let out = PathBuf::from(std::env::args_os().nth(1).expect("output dir"));
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fresh));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).expect("DKG");
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 8, 1);
    let key = task.sharing.as_ref().unwrap().key.encoded();
    fs::write(out.join("issuer.raw"), key).unwrap();
    println!("READY");
    io::stdout().flush().unwrap();
    let mut input = io::stdin().lock().lines();
    for name in ["root", "leaf"] {
        assert_eq!(input.next().unwrap().unwrap(), name);
        let msg = fs::read(out.join(format!("{name}.tbs"))).unwrap();
        let sig = (0..32)
            .find_map(|_| {
                let mut batch = net.prepare(&mut meter, &mut group, &task).expect("prepare");
                net.sign(&mut meter, &mut group, &mut batch, &msg, 3)
            })
            .expect("attempt budget exhausted");
        harness::stock::assert_verifies(key, b"", &msg, &sig);
        let mut changed = msg.clone();
        changed[0] ^= 1;
        harness::stock::assert_refused(key, b"", &changed, &sig);
        fs::write(out.join(format!("{name}.sig")), sig).unwrap();
        println!("SIGNED {name}");
    }
    let mut batch = net
        .prepare(&mut meter, &mut group, &task)
        .expect("prepare denial test");
    assert!(
        net.sign(&mut meter, &mut group, &mut batch, b"two approvals", 2)
            .is_none()
    );
    println!("DENIED");
}
