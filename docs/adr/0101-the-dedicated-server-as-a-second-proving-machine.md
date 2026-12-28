# 0101 The dedicated server as a second proving machine

## Status

Accepted (2026-12-26, decided by the maintainer; with #285, whose gate is the first commit run on the dedicated server). Amends [ADR 0060](0060-proving-machine-on-google-cloud.md) (one proving machine) and [ADR 0062](0062-proof-on-demand.md) (where the status `prove` comes from).

## Date

2026-12-26

## Context

- The gate's status `prove` has come from one machine, a virtual machine on Google Cloud (c4-standard-24, Intel Xeon Platinum 8581C, 12 cores, one thread per core). It is started for each run, needs a valid gcloud session at the start and at the collection, and takes about 650 minutes for a proof from scratch (652 minutes for the gate of #278).
- Since December 2026 the author also rents a dedicated server: AMD Ryzen 9 7950X3D, 16 cores, 128 GB of memory, always on. The proof scripts drive it as a host of kind `ssh` (#285, `docs/process.md`).
- The server was compared with the Google machine by two proofs from scratch of the same commit as the gate of #278, check by check:
  - **With two hardware threads per core** (32 provers at once): 463 minutes, but one check unproved, the postcondition of `Bind_H` on the P-256 instance, stopped at the time limit by every prover. Per check, the server took 1.50 times the processor time of the Google machine (median; tenth and ninetieth percentiles 1.29 and 1.83).
  - **With one thread per core** (16 provers at once, the processor's second threads switched off by the author): 551 minutes for the whole gate, every check proved, 49,889 checks matched one to one. Per check, the server took 0.90 times the Google machine's processor time (median; tenth and ninetieth percentiles 0.81 and 1.04). The longest checks of CVC5 stay slower on the server: `Bind_H` 193.5 s against 147.4 s, the slowest assertion of `Lemma_Product_Step` 122.7 s against 105.6 s.
- The tool versions were identical on both machines, as `scripts/tool-versions.sh` prints them at the start of each run. The system's own differs. GNAT, gnatprove, Why3, CVC5, Z3, Alt-Ergo, Lean, Rust and Python do not.
- The number of parallel jobs is not an input of the proof. GNATprove runs with `-j0`, one job per processor the system shows. The digest of the proof inputs ([ADR 0088](0088-proof-inputs-and-the-reuse-of-a-proof.md)) holds the text `-j0`, not the number. So the same commit has the same digests on both machines.
- A second comparison came from the gate of this record's pull request, a proof from scratch on the server (561a44e, 28 December 2026, 543 minutes), against the Google machine's gate of 318267b, which has the same proof inputs. All 49,968 checks matched and were proved on both. Per check, the server took 0.88 times the Google machine's processor time (median; tenth and ninetieth percentiles 0.80 and 1.02). The largest ratio on one check was 1.63: an assertion of `Lemma_Low128_All` (`gf2_128.adb:459`), 56.6 s on the Google machine and 92.2 s on the server.
- The server's processor has two halves of eight cores: one with a larger cache, one with a higher frequency. One subprogram, `Clmul64` at `clmul64.adb:344`, was proved three times on each half, pinned to it. Its slowest check, proved by CVC5 in 77,946 steps every time, took 82.4 to 82.5 s on the first half and 81.2 to 81.7 s on the second. The processor time of all its attempts was equal within 1 per cent. Alt-Ergo alone was about 8 per cent faster on the second half.
- Two jobs were run at once on the server, the partition `prover` and the subprogram `Round_Step` (`catalogue_hash.adb:821`), and compared with each alone:
  - together they finished in 148 minutes, one after the other in 144;
  - each waited for cores: the partition took 2.1 times as long, `Round_Step`'s proof 37 per cent longer;
  - the processor time of each check barely changed: 1.2 per cent more in the median, for the checks of 10 s or more.

## Decision

1. **Two proving machines.** The status `prove` counts from either the Google machine or the dedicated server. Each gate runs on one of them, chosen by the maintainer when launching it.
2. **The server's configuration: one prover per core.** The processor's second hardware threads stay switched off, by a kernel parameter (`nosmt`) that survives a restart. GNATprove's `-j0` then means 16 jobs. A change of this setting is a change of the proving machine and needs the maintainer's agreement, as a change of the Google machine does.
3. **One job per machine at a time.** Two jobs on one machine finish no sooner than one after the other, and each is slowed by waiting for cores (Context). The processor time of each check is nearly unchanged, so the reason is the gate's length, not the 60-second rule.
4. **How a reader tells where a gate ran.** The status `prove` says "on prove-runner" for the Google machine and "on prove-server" for the dedicated server. The log of every run starts with the tools' versions and the system it ran on. A proof reused from an earlier commit names that commit; its own status names its machine.
5. **The 60-second rule is unchanged.** No check above 60 seconds of processor time, in the per-check results of the machine that ran the gate. Why it holds unchanged:
   - per check, the two machines are within 10 per cent of each other in the median (0.90 and 0.88 in the two comparisons; ninety per cent of the checks at or below 1.04);
   - a check at 60 seconds on one machine stays well below the provers' limit of 241 seconds on the other. The largest ratio measured on one check is 1.63 (`Lemma_Low128_All`, Context): a check at 60 seconds would read about 98, less than half the limit;
   - the two halves of the server's processor give the same times within 1 per cent on the slowest check measured (Context).

   The reference processor of [the primer's B9.5](../guide/00-primer-spark.md#b95-a-slower-machine) stays the Google machine's.
6. **Where the rule stands at this record's date.** The rule does not hold on `main` today. The last proof from scratch on each machine has the same proof inputs: the gate of 318267b on the Google machine (#268, 27 December 2026) and the gate of 561a44e on the server (this record's pull request, 28 December 2026). Eight checks are above 60 seconds on one of them or both. They are tracked by #298, which brings them to 40 seconds or less:

   | Check | Google machine | Server |
   | --- | --- | --- |
   | `Lemma_Low128_All`, assertion (`gf2_128.adb:459`) | 56.6 s | 92.2 s |
   | `Lemma_Mac_Close`, P-256 field, assertion (`p256_field.adb:916`) | 72.8 s | 82.2 s |
   | `Lemma_Kara_Bit`, postcondition (`gf2_128.adb:406`) | 50.3 s | 72.8 s |
   | `Fixed_Rows`, GF(2^128) instance of the Ligero prover, postcondition (`ligero_prover.adb:386`) | 70.0 s | 65.1 s |
   | `Lemma_Mac_Close`, Q-256 field, assertion (`q256_field.adb:956`) | 66.3 s | 65.5 s |
   | `Quad_Rows`, GF(2^128) instance of the Ligero prover, assertion (`ligero_prover.adb:483`) | 66.1 s | 65.8 s |
   | `Lemma_Rev_Shift`, assertion (`clmul64.adb:642`) | 48.2 s | 66.3 s |
   | `Place_Pads`, loop invariant (`mdoc_inputs.adb:660`) | 56.0 s | 62.8 s |

   The two `Lemma_Mac_Close`, `Fixed_Rows` and `Quad_Rows` were four of the ten that #268 listed; it brought the other six under 60. The target is 40 seconds, not 60, because a check that nothing touched moves between gates: the postcondition of `Merge_Runs` went from 43.2 s to 52.5 s between the gates of 02c7412 and 318267b.

7. **The space guard's figures.** The threshold stays 50,000 MB free at the start of a run, on both machines. On the server the proof from scratch used at most 31,326 MB above its start, with up to 19,675 MB in `/tmp` at once; with two threads per core, 39,372 MB and 27,066 MB. The server's disk has about 1.6 TB free.
8. **What the Google machine keeps.**
   - **The performance measurements.** Measurements compare commits within one session of one machine ([ADR 0067](0067-performance-milestones-by-trust.md)). The series so far are on the Google machine, and they stay there.
9. **The weekly proof** runs on the dedicated server, started by a scheduled job of the maintainer's laptop on Monday at 03:00. Nothing is scheduled on the server itself. The run needs no cloud session, so the job can start and collect it unattended. Until that job exists again, adapted to the server, the maintainer starts the weekly proof by hand on the server.
10. **When the machines disagree.** A check proved on one machine and not on the other fails the gate on the machine that ran it. It is reported, and treated as a slow check to harden, as the postcondition of `Bind_H` was (#268).
11. **The first commit run on the server.** The gate of this record's pull request runs on the server as a proof from scratch (`--full`), although the change is to documents only. It is the commit run on a host of kind `ssh` that #285 asks for, and the first gate counted from the server.

## Alternatives considered

- **Keep the Google machine as the only proving machine.** Every gate keeps waiting for one machine of about 650 minutes, and for a valid gcloud session.
- **Move every gate to the server, and stop the Google machine.** The performance series would have to restart on a new machine, and the Google machine would no longer be there to compare with. Not chosen for now; a later record can do it.
- **Keep both threads of each core on the server.** 463 minutes instead of 551. But per check the server is then half as slow again: a check of 60 seconds on the Google machine reads about 90 on the server, and one check reached the provers' limit. The 60-second rule would have to be restated per machine.
- **Two jobs at once on one machine.** Measured and not chosen (point 3).

## Consequences

- The whole proof was reproduced on a processor of another vendor, check by check: 49,889 checks proved on both, with the same tools. That is evidence of its own for a reader: no check depends on the processor that ran it.
- Two gates can run at once, one per machine, for two pull requests.
- A proof proved on one machine may be reused by a run on the other: the digests are the same, and the tool versions too.
- The guide's figures of gate length name their machine.
- `docs/process.md` changes: "The proving machine" becomes "The proving machines", with the server's configuration, one job per machine and the state of the 60-second rule.
- #285 is closed by this record's gate.

## Verification impact

None on the proofs: no contract, assurance level or prover setting changes. The status `prove` keeps its meaning: every check of `make check` passed on a machine with the pinned tools. One job per machine at a time leaves the per-check times as they are measured alone.

## References

- [ADR 0060](0060-proving-machine-on-google-cloud.md), [ADR 0062](0062-proof-on-demand.md), [ADR 0067](0067-performance-milestones-by-trust.md), [ADR 0088](0088-proof-inputs-and-the-reuse-of-a-proof.md).
- `docs/process.md`, "The proving machines" and "Proof rules".
- [The primer, B9.5](../guide/00-primer-spark.md#b95-a-slower-machine).
- #285, #268, #298.
