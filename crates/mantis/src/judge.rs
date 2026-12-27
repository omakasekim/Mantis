//! Who is wrong when a counterexample is found: the implementation, the proof around it, or the
//! specification. Mantis says what the evidence supports, before anybody repairs anything. It is advice for
//! the agent and the person; the specification stays as it is.

use mantis_core::{Counterexample, Obligation, Outcome};
use serde::{Deserialize, Serialize};

use crate::answer::Side;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Judgement {
    /// `None`: the evidence does not decide.
    pub side: Option<Side>,
    pub reason: String,
}

/// An earlier refutation in this run: the obligation, its values, and the hash of the candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Earlier {
    pub obligation: String,
    pub values: Vec<(String, String)>,
    pub candidate: String,
}

/// The counterexample that says most: one that a run of the code has shown, or else the first one.
pub fn first_refuted(obligations: &[Obligation]) -> Option<(&str, &Counterexample)> {
    let all = || {
        obligations.iter().filter_map(|o| match &o.outcome {
            Outcome::Refuted(c) => Some((o.name.as_str(), c)),
            _ => None,
        })
    };
    all().find(|(_, c)| c.confirmed).or_else(|| all().next())
}

/// How many different implementations must fail on the same input before the specification is suspected.
const SUSPICIOUS: usize = 3;

pub fn judge(obligation: &str, c: &Counterexample, candidate: &str, earlier: &[Earlier]) -> Judgement {
    if !c.confirmed {
        return Judgement {
            side: Some(Side::Proof),
            reason: "running the code on these values has not shown a failure. The state may be one that the program \
                     never reaches, so an invariant is probably false or too weak; or the code is wrong in a way that \
                     was not reproduced."
                .into(),
        };
    }
    let mut others: Vec<&str> = earlier
        .iter()
        .filter(|e| e.obligation == obligation && e.values == c.values && e.candidate != candidate)
        .map(|e| e.candidate.as_str())
        .collect();
    others.sort_unstable();
    others.dedup();
    if others.len() + 1 >= SUSPICIOUS {
        return Judgement {
            side: Some(Side::Specification),
            reason: format!(
                "{} different implementations fail this obligation on the same input. It may ask for something \
                 impossible there: a person should look at what the specification says about this input.",
                others.len() + 1
            ),
        };
    }
    Judgement {
        side: Some(Side::Implementation),
        reason: "the code was run on this input and does what the specification forbids. The specification counts as \
                 written, so the code is to be changed; if the code does what is wanted, only a person can change the \
                 specification."
            .into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(x: &str, confirmed: bool) -> Counterexample {
        Counterexample { values: vec![("x".into(), x.into())], confirmed, explanation: String::new() }
    }

    #[test]
    fn follows_the_evidence() {
        let e = |x: &str, c: &str| Earlier {
            obligation: "o".into(),
            values: vec![("x".into(), x.into())],
            candidate: c.into(),
        };
        let side = |c, earlier: &[Earlier]| judge("o", &c, "c", earlier).side;
        assert_eq!(side(at("1", false), &[]), Some(Side::Proof));
        assert_eq!(side(at("1", true), &[]), Some(Side::Implementation));
        // The same candidate twice, or other inputs, are no evidence against the specification.
        assert_eq!(
            side(at("1", true), &[e("1", "a"), e("1", "a"), e("2", "b"), e("1", "c")]),
            Some(Side::Implementation)
        );
        assert_eq!(side(at("1", true), &[e("1", "a"), e("1", "b")]), Some(Side::Specification));
    }
}
