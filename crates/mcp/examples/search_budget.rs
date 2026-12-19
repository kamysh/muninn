//! Evaluate one isolated run. A failed measurement is still printed in full.
//! Input is newline-delimited JSON on stdin. See docs/development.md.
use anyhow::{ensure, Result};
use serde::Deserialize;
use std::collections::{BTreeMap, HashSet};
use std::io::{self, BufRead};
use uuid::Uuid;

#[derive(Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum Mode {
    Words,
    Exact,
    Approximate,
    Hybrid,
    Structural,
    Notes,
}

#[derive(Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum Checkout {
    Main,
    Linked,
}

#[derive(Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Decision {
    Accepted,
    Busy,
    StorageFailure,
}

#[derive(Deserialize)]
#[serde(tag = "event", rename_all = "snake_case", deny_unknown_fields)]
enum Event {
    Finished {
        offered: usize,
    },
    Baseline {
        files: usize,
        passages: usize,
        ready: usize,
        linked_files: usize,
    },
    Repair {
        start_ns: u64,
        end_ns: u64,
        missing: usize,
        remaining: usize,
    },
    Memory {
        watcher_kib: u64,
        group_kib: u64,
        load: Load,
    },
    Search {
        id: Uuid,
        mode: Mode,
        checkout: Checkout,
        cold: bool,
        decision: Decision,
        // All timestamps use the same monotonic origin. The fixture never
        // pauses for internal work, including save, retries or reconnects.
        arrival_ns: u64,
        admitted_ns: Option<u64>,
        reply_ns: Option<u64>,
        removed_ns: Option<u64>,
        published_ns: Option<u64>,
        resumed_ns: Option<u64>,
    },
}

#[derive(Debug, Deserialize, Clone, Copy)]
#[serde(rename_all = "snake_case")]
enum Load {
    Settled,
    Serving,
    Incremental,
    Rebuilding,
}

const MS: u64 = 1_000_000;
const WARM: u64 = 2000 * MS;
const COLD: u64 = 5000 * MS;

#[derive(PartialEq, Debug)]
enum Outcome {
    Delivered(u64),
    Removed,
    Miss,
}

fn outcome(start: u64, end: Option<u64>, removal: Option<u64>, budget: u64) -> Result<Outcome> {
    ensure!(removal.is_none_or(|r| r >= start), "removal before start");
    if let Some(end) = end {
        ensure!(removal.is_none_or(|r| end < r), "delivery after removal");
        let elapsed = end
            .checked_sub(start)
            .ok_or_else(|| anyhow::anyhow!("reply before start"))?;
        Ok(if elapsed <= budget {
            Outcome::Delivered(elapsed)
        } else {
            Outcome::Miss
        })
    } else if removal.is_some_and(|r| r - start <= budget) {
        Ok(Outcome::Removed)
    } else {
        Ok(Outcome::Miss)
    }
}

#[derive(Default)]
struct Samples(Vec<Option<u64>>);

impl Samples {
    fn summarize(&mut self) -> (usize, f64, f64, bool) {
        // Missing replies sort after all delivered replies, never as zero.
        self.0.sort_unstable_by_key(|t| t.unwrap_or(u64::MAX));
        let n = self.0.len();
        let percentile = |p: usize| {
            self.0
                .get((n * p).div_ceil(100).saturating_sub(1))
                .copied()
                .flatten()
                .map_or(f64::INFINITY, |ns| ns as f64 / MS as f64)
        };
        let median = percentile(50usize);
        let tail = percentile(95);
        (
            n,
            median,
            tail,
            n >= 100 && median <= 150.0 && tail <= 500.0,
        )
    }
}

fn evaluate(events: Vec<Event>) -> Result<bool> {
    let Some((Event::Finished { offered }, rows)) = events.split_last() else {
        anyhow::bail!("missing final observation, run incomplete");
    };
    let offered = *offered;
    let mut pass = true;
    let mut windows = Vec::new();
    let mut peak = [None; 4];
    let mut baseline = false;
    for event in rows {
        match *event {
            Event::Finished { .. } => anyhow::bail!("multiple runs in one input"),
            Event::Baseline {
                files,
                passages,
                ready,
                linked_files,
            } => {
                ensure!(!baseline, "duplicate baseline");
                baseline = true;
                pass &= files == 10000
                    && linked_files == files
                    && passages == 100000
                    && ready == passages;
                println!("baseline files={files}/{linked_files} coverage={ready}/{passages}");
            }
            Event::Memory {
                watcher_kib,
                group_kib,
                load,
            } => {
                ensure!(watcher_kib <= group_kib, "inconsistent process sample");
                let value = if matches!(load, Load::Settled) {
                    watcher_kib
                } else {
                    group_kib
                };
                let sample = &mut peak[load as usize];
                *sample = Some(value.max(sample.unwrap_or(0)));
            }
            Event::Repair {
                start_ns,
                end_ns,
                missing,
                remaining,
            } => {
                ensure!(
                    end_ns > start_ns && windows.last().is_none_or(|&(_, end)| end <= start_ns),
                    "invalid repair interval"
                );
                windows.push((start_ns, end_ns));
                let elapsed = end_ns - start_ns;
                pass &= missing == 1000 && remaining == 0 && elapsed <= 200_000 * MS;
                println!(
                    "repair missing={missing} remaining={remaining} ms={:.3}",
                    elapsed as f64 / MS as f64
                );
            }
            Event::Search { .. } => (),
        }
    }
    pass &= baseline && !windows.is_empty();
    for (label, sample, limit) in [
        ("idle watcher", peak[0], Some(64)),
        ("serving group", peak[1], None),
        ("incremental group", peak[2], Some(512)),
        ("rebuild group", peak[3], Some(640)),
    ] {
        println!("{label} peak KiB {sample:?}");
        pass &= sample.is_some_and(|k| k > 0 && limit.is_none_or(|m: u64| k <= m * 1024));
    }
    let mut cohorts = BTreeMap::<_, Samples>::new();
    let mut ids = HashSet::new();
    let (mut cold_count, mut busy, mut storage, mut removed, mut misses) = (0, 0, 0, 0, 0);
    for event in events {
        let Event::Search {
            id,
            mode,
            checkout,
            cold,
            decision,
            arrival_ns,
            admitted_ns,
            reply_ns,
            removed_ns,
            published_ns,
            resumed_ns,
        } = event
        else {
            continue;
        };
        ensure!(ids.insert(id), "repeated operation ID {id}");
        if decision != Decision::Accepted {
            ensure!(
                admitted_ns.is_none()
                    && reply_ns.is_none()
                    && removed_ns.is_none()
                    && published_ns.is_none()
                    && resumed_ns.is_none(),
                "refused call has a ticket"
            );
            if decision == Decision::Busy {
                busy += 1;
            } else {
                storage += 1;
            }
            continue;
        }
        let t = admitted_ns.ok_or_else(|| anyhow::anyhow!("no admission time for {id}"))?;
        ensure!(
            arrival_ns <= t && reply_ns.is_none_or(|r| t <= r) && removed_ns.is_none_or(|r| t <= r),
            "invalid admission chronology"
        );
        ensure!(
            published_ns.is_none() || reply_ns.is_some(),
            "publication without an initial reply"
        );
        ensure!(
            resumed_ns.is_none() || published_ns.is_some(),
            "completion without publication"
        );
        let repairing = windows.iter().any(|&(start, end)| start <= t && t < end);
        let budget = if cold { COLD } else { WARM };
        let sample = match outcome(arrival_ns, reply_ns, removed_ns, budget)? {
            Outcome::Removed => {
                removed += 1;
                continue;
            }
            Outcome::Miss => {
                misses += 1;
                println!(
                    "miss {id} {mode:?} {checkout:?} elapsed_ns={:?}",
                    reply_ns.map(|r| r - arrival_ns)
                );
                reply_ns.map(|r| r - arrival_ns)
            }
            Outcome::Delivered(ns) => Some(ns),
        };
        if let Some(published) = published_ns {
            ensure!(
                reply_ns.is_some_and(|r| r <= published),
                "publication before indexing response"
            );
            if outcome(published, resumed_ns, removed_ns, WARM)? == Outcome::Miss {
                println!("continuation miss {id}");
                misses += 1;
            }
        } else {
            ensure!(resumed_ns.is_none(), "completion without publication");
        }
        if cold {
            cold_count += 1;
        } else {
            cohorts
                .entry((repairing, checkout, mode))
                .or_default()
                .0
                .push(sample);
        }
    }
    println!("offered={} accepted={} busy={busy} storage_failures={storage} removed={removed} misses={misses} cold={cold_count}",ids.len(),ids.len()-busy-storage);
    ensure!(ids.len() == offered, "missing search observations");
    pass &= misses == 0 && cold_count > 0 && storage == 0 && cohorts.len() == 24;
    for ((repair, checkout, mode), mut samples) in cohorts {
        let (n, median, tail, ok) = samples.summarize();
        println!("repair={repair} {checkout:?} {mode:?} n={n} median_ms={median:.3} p95_ms={tail:.3} pass={ok}");
        pass &= ok;
    }
    Ok(pass)
}

fn main() -> Result<()> {
    let events = io::stdin()
        .lock()
        .lines()
        .map(|line| Ok(serde_json::from_str(&line?)?))
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        evaluate(events)?,
        "search performance requirements failed or evidence incomplete"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unfinished_or_underfilled_runs_cannot_qualify() {
        assert!(evaluate(vec![]).is_err());
        assert!(evaluate(vec![Event::Finished { offered: 1 }]).is_err());
        assert!(!evaluate(vec![Event::Finished { offered: 0 }]).unwrap());
    }
    #[test]
    fn delivery_does_not_erase_a_miss() -> Result<()> {
        assert_eq!(
            outcome(0, Some(WARM), None, WARM)?,
            Outcome::Delivered(WARM)
        );
        assert_eq!(
            outcome(0, Some(WARM + 1), Some(WARM + 2), WARM)?,
            Outcome::Miss
        );
        assert_eq!(outcome(0, None, Some(WARM), WARM)?, Outcome::Removed);
        assert_eq!(outcome(0, None, Some(WARM + 1), WARM)?, Outcome::Miss);
        assert_eq!(outcome(0, None, None, WARM)?, Outcome::Miss);
        assert!(outcome(0, Some(WARM), Some(WARM), WARM).is_err());
        Ok(())
    }
    #[test]
    fn missing_replies_stay_in_the_denominator() {
        let mut samples = Samples(vec![Some(MS); 94]);
        samples.0.extend([None; 6]);
        assert_eq!(samples.summarize(), (100, 1.0, f64::INFINITY, false));
        samples.0[94] = Some(500 * MS);
        assert_eq!(samples.summarize(), (100, 1.0, 500.0, true));
    }
}
