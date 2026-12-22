//! The circuits of a batch, side by side: what each round asks of the box, and what remains after the last.
use crate::check::Claims;
use crate::circuit::{ATTEMPT_ROUNDS, Attempt, KEY_ROUNDS, Keygen, N2, Ready, Round, attempt_values};
use crate::field::Shares;
use crate::task::{Kind, Task};
use alloc::vec::Vec;
use mldsa::ring::{mul, sub};

/// The circuits, with the calls that wait for their values.
pub struct Work {
    taken: usize,
    attempts: Vec<Attempt>,
    live: Vec<bool>,
    keygen: Option<Keygen>,
    asked: Vec<Round>,
    /// The claims of all rounds so far, those of void circuits included.
    pub claims: Claims,
}

/// The rounds of products that a task takes.
pub fn rounds(kind: Kind) -> usize {
    match kind {
        Kind::Keygen => KEY_ROUNDS,
        Kind::Sign => ATTEMPT_ROUNDS,
        Kind::Reshare => 0,
    }
}

/// The values that one live circuit opens in round taken + 1.
pub fn opens(task: &Task, taken: usize) -> usize {
    if task.kind == Kind::Keygen { Keygen::opens(taken) } else { Attempt::opens(task.form, taken) }
}

impl Work {
    /// Cuts the fresh values from place at into tapes.
    pub fn new(task: &Task, attempts: usize, fresh: &[u32], at: usize) -> Work {
        let size = attempt_values(task.form);
        let mut list = Vec::with_capacity(attempts);
        for a in 0..attempts {
            let from = at + a * size;
            list.push(Attempt::new(task.form, Shares(fresh[from..from + size].to_vec())));
        }
        let keygen = if task.kind == Kind::Keygen {
            Some(Keygen::new(Shares(fresh[at..at + task.work_values()].to_vec())))
        } else {
            None
        };
        let circuits = if task.kind == Kind::Keygen { 1 } else { attempts };
        let claims = Claims::with_room(circuits * (size + N2));
        Work {
            taken: 0,
            attempts: list,
            live: alloc::vec![true; circuits],
            keygen,
            asked: Vec::new(),
            claims,
        }
    }

    /// The rounds taken so far.
    pub fn taken(&self) -> usize {
        self.taken
    }

    /// The circuits that are not void.
    pub fn live(&self) -> usize {
        let mut count = 0;
        for a in 0..self.live.len() {
            if self.live[a] {
                count += 1;
            }
        }
        count
    }

    /// Forms the next calls of the live circuits, and gives the local values x y - l and the plain values in order.
    pub fn ask(&mut self) -> Shares {
        self.asked = Vec::new();
        let mut size = 0;
        for a in 0..self.live.len() {
            if self.live[a] {
                let round = match &self.keygen {
                    Some(run) => run.ask(),
                    None => self.attempts[a].ask(),
                };
                size += round.opens();
                self.asked.push(round);
            }
        }
        let mut local = Shares::with_room(size);
        for k in 0..self.asked.len() {
            let round = &self.asked[k];
            for i in 0..round.x.0.len() {
                local.0.push(sub(mul(round.x.0[i], round.y.0[i]), round.l.0[i]));
            }
            local.0.extend_from_slice(&round.plain.0);
        }
        local
    }

    fn take_one(&mut self, task: &Task, a: usize, opened: &[u32]) -> bool {
        match &mut self.keygen {
            Some(run) => run.take(opened),
            None => match &task.sharing {
                Some(sharing) => self.attempts[a].take(&sharing.key.stock.a, opened),
                None => false,
            },
        }
    }

    /// Takes the opened values of the calls, which must have the length that ask gave.
    pub fn take(&mut self, task: &Task, opened: &[u32]) {
        let mut at = 0;
        let mut k = 0;
        for a in 0..self.live.len() {
            if self.live[a] {
                let size = self.asked[k].opens();
                self.claims.add(&self.asked[k], opened, at);
                self.live[a] = self.take_one(task, a, &opened[at..at + size]);
                at += size;
                k += 1;
            }
        }
        self.asked = Vec::new();
        self.taken += 1;
    }

    /// The attempts that are not void, after the last round.
    pub fn ready(&self) -> Vec<Ready> {
        let mut out = Vec::new();
        for a in 0..self.attempts.len() {
            if self.live[a] {
                out.push(self.attempts[a].ready());
            }
        }
        out
    }

    /// The shares of rho, s1 and s2 in a row, if key generation ran and is not void.
    pub fn fresh_key(&self) -> Option<Shares> {
        match &self.keygen {
            Some(run) if self.live[0] => {
                let key = run.ready();
                let mut out = Shares::with_room(16 + key.s1.0.len() + key.s2.0.len());
                out.0.extend_from_slice(&key.rho.0);
                out.0.extend_from_slice(&key.s1.0);
                out.0.extend_from_slice(&key.s2.0);
                Some(out)
            }
            _ => None,
        }
    }
}
