# Minimum support of AME(4,6) — research record and verification guide

Jaewoo Lee · 25 December 2026

**Theorem 1.** For every complex AME(4,6) pure state and every choice of one orthonormal basis per party, at least 60 coefficients in the resulting product basis are nonzero. A known real example attains 60. The minimum is taken over all states and all such bases. This leaves open whether each local-unitary orbit contains a 60-term representative.

[Palash Pandya, Table I and §VI](https://arxiv.org/abs/2610.16673v2) gives a 60-term example and asks how far the lower bound of 38 can be raised. [Cole Dexter's note of 1 December 2026](https://github.com/cole-dexter/research/blob/8c58bac7793bc73b9bd7c036cfb879af30fec187/notes/ame-six-support.md) gives a lower bound of 44. My [manuscript](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/AME46.pdf) gives a computer-assisted lower bound of 60 in §§2–15 and describes a Lean proof of the exact minimum in §16. Tyler Goodell reported the same minimum in a separate computer-assisted argument for [Open Quantum Problems E14, issue #199](https://github.com/jpbruneton/open_quantum_problems/issues/199).

## Chronology

| Date and time (UTC unless marked) | Record | What it establishes |
| --- | --- | --- |
| 17 December 2026 (Korea) | Private draft MS02 | Theorem 1 already states the exact minimum and gives a computer-assisted argument. The final Lean proof came later. |
| 19 December 2026, 18:28 UTC (20 December, 03:28 KST) | Private GitHub archive | I archived the MS02 manuscript and source package identified below. |
| 23 December 2026, 05:44:39 UTC | [Tyler Goodell, v1.0.0](https://github.com/DonKonkey/ame46-minimum-support/releases/tag/v1.0.0) | Public release of a proposed computer-assisted proof. |
| 23 December 2026, 06:45:21 UTC | [Jaewoo Lee, v0.1.0](https://github.com/jaewoolee013/ame46-minimum-support/releases/tag/v0.1.0) | Public release of research draft 4, the Lean proof and verification data. |

The first two entries come from my private records. The last two are GitHub release times. Goodell's release came first. I include the earlier draft to document the independent development of my argument. The release times alone cannot establish who first obtained the result.

### Private draft fingerprints

These SHA-256 digests allow a later reviewer to compare the exact files. Publishing them here does not independently establish the draft date. The private files remain unpublished.

```text
985a3bbdbe8255430b8dfa2c0a40388916bffcd41c07ba4252e41bdd9a16cddf  D-R03-F2-MS02.pdf
e7019072d410ae86d13d8640a2a2e88750fdf6544f2cdde31a913e40b8db8fc3  D-R03-F2-MS02-source.zip
```

## How to check the theorem

1. Read [`D.minimum60 : IsLeast D.attainable 60`](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/lean/Minimum60.lean) alongside [`D.Plain41.minimum60_plain`](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/lean/Plain41.lean). The latter exposes the six Gram identities for the three balanced flattenings of the complex coefficient array.
2. Compare the [matrix formulation](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/tools/External42.lean) with [`Audit42.lowerAll` and `Audit42.exact60`](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/tools/Finish42.lean). The former makes the quantification over states and local bases explicit. The latter gives the exact minimum in the matrix formulation.
3. Download `AME46-source-v0.1.0.zip` and `AME46-data-v0.1.0.zip` from [v0.1.0](https://github.com/jaewoolee013/ame46-minimum-support/releases/tag/v0.1.0). Check the release digests against `SHA256SUMS`. Extract the source into a fresh case-sensitive directory and place the unopened data ZIP beside the README. The repository alone lacks the certificate data.
4. Follow the [pinned README](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/README.md) on Linux x86-64 with Lean 4.19.0. From the source root, run the following commands and compare the output with the [expected log](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/reference/expected.log).

```bash
python3 -I tools/prepare.py
(cd bootstrap && bash tools/restore.sh ../deps)
bash tools/build.sh
```

The Lean proof and the computational argument share reductions. The Lean proof establishes the theorem without certifying every intermediate enumeration in the manuscript. It makes no claim about the correctness of Goodell's proof.

## Contributions

I selected the problem, directed the investigation and ran checks on an earlier version. GPT developed the computational argument and main programs, began the Lean formalization and drafted the manuscript. Claude contributed alternative implementations, reviewed parts of the work and completed the Lean proof. A separate GPT session checked the build and compared the formulation with a second matrix model. See the [contribution statement](https://github.com/jaewoolee013/ame46-minimum-support/blob/40eca9f1070339d8347a0a3b610b7b1048d28887/AUTHORSHIP.md) for details. This research draft has not been peer reviewed.
