# Staked Responsibility: the Lean formalization

This package holds the Lean 4 files that the papers *Staked Responsibility* I to III cite as
machine-checked: thirteen statements files, with every proof open, and eighteen proof files, in which the same
377 statements are proved. Paper II's computational record names each file with its sha256. The files here
are those files, byte for byte, with one exception: one comment of `G.lean` (see "Redaction" below).

- **Paper I**, *Question and Design*: the enforcement rules of §2.3, the sponsor's bounds of §2.6 and the
  swarm's enforcement in §2.8; the panels of §2.2, and the worked example, the example with five parties and
  the twelfth round of §2.3.
- **Paper II**, *Mathematics*: Propositions 1 to 10, Corollaries 3.1, 5.1, 6.1, 10.1 and 10.2, three
  counterexamples, a certificate checker, and the figures of §§3 to 9 that the record names as checked; and
  the parts of Propositions 11 to 15 and 18 to 33 (§§9 and 12) that the record names as checked, with the
  figures of §§9 and 12 it names.
- **Paper III**, *Comparisons and Protocols*: the arithmetic of the figures of §3.4 on labels.

`CONCORDANCE.md` and `concordance.csv` link each claim of the papers to its declaration, its line in a
module and its line in a statements file.

Until 3 December 2026 the papers were called *Answering for Successors*, and this package was
`AnsweringForSuccessors`. Only the names of the package, its library and its module folder have changed,
and with them the names of the modules (`AnsweringForSuccessors.M1` is now `StakedResponsibility.M1`).
The Lean files are the same files, byte for byte, with the same sha256. Their comments still give the
former title, and their declarations keep the namespace `AfS`, the former title's initials, because
renaming it would change every file and the hashes that the papers cite.

## This version: milestones G, G2, H, I and M8 added

The first release of this package (`StakedResponsibility-2026-12-03.tar.gz`) held milestones M1 to M7: twelve
modules, seven statements files and 220 statements. This version adds the files with which Paper II's
computational record checks Propositions 11 to 15 and 18 to 33 (its paragraphs "Propositions 11 to 15 and the
population model", "Propositions 18 to 22", "Propositions 23 to 28" and "Propositions 29 to 33"): six modules, `G`,
`G2`, `H`, `I`, `M8` and `M8b`, their six statements files and 157 statements. Those paragraphs say that the files
are "not yet in the release package"; this version is the package that holds them. Every module but `G` is its source file
in `upside_study/lean/`, byte for byte, with the sha256 that the record gives; `G` differs from its source in one
comment (see "Redaction" below). Each keeps its own namespace
(`GRule`, `G2`, `H4`, `I5`, `M8` and `M8b`), as the files of M1 to M7 keep `AfS`. Nothing of M1 to M7 has changed.

## Verify

```
scripts/verify.sh
```

Run it from the package's root, in a fresh clone or in the unpacked archive. It needs
[elan](https://github.com/leanprover/elan) (or `lake` and `lean` of Lean 4.36.0 on `PATH`), `git`, `curl`,
`python3`, and `shasum` or `sha256sum`. It downloads mathlib v4.36.0 and its dependencies from GitHub and
mathlib's prebuilt files from mathlib's cache, about 8 GB in `.lake/`. It builds nothing of mathlib: if the
cache is incomplete it stops. On a Mac with an Apple M4 Pro the first release's run took about 9 minutes, of
which its twelve modules took about 3; the eighteen modules of this version are timed in the record of its run.

The script does seven things and prints a summary. It exits with status 0 only if all pass.

1. **Toolchain.** `lean --version` reports the version that `lean-toolchain` names.
2. **Files.** The eighteen modules and thirteen statements files match `SHA256SUMS`, which holds the hashes
   that the computational record gives (for `G.lean`, the hash after the redaction below). `SHA256SUMS` also holds the hashes of `NOTICE` and `CITATION.cff`.
3. **Statements, word for word.** Every theorem of the statements files is proved once, with its statement
   word for word (whitespace aside), in a proof module (`scripts/check_statements.py`). This runs the
   milestones' own check scripts, kept in `scripts/original_checks/` unchanged but for the redaction below, on links that carry the
   original file names. Milestones 1 and 2, which have one proof file each, are checked with the logic of
   `check_split.py`. Milestone M8 (modules `M8` and `M8b`) is checked by its own `M8_check_statements.py` in its
   mode `verbatim`, unchanged but for its directory. The scripts of G, G2, H and I also read Lean's output of
   their run of record, which is not in this package, so their statement checks are run with their own logic,
   copied into `scripts/check_statements.py`; step 6 checks the axioms in their place.
4. **mathlib.** `lake exe cache get`, then `lake build --no-build +Mathlib:olean`, which fails if any
   module of mathlib would have to be built.
5. **Build.** `lake build`, one module at a time and then the whole library. Lean's warnings are counted and
   listed in `.lake/verify/warnings.txt`. They do not fail the build.
6. **Axioms.** For each module, a generated file that imports only that module runs `#print axioms` on
   every declaration of `concordance.csv` in it (`scripts/audit_axioms.py`). The audit fails on any axiom
   other than `propext`, `Classical.choice` and `Quot.sound`, on `sorryAx`, on an unknown name and on any
   error.
7. **Kernel replay.** `lake env leanchecker StakedResponsibility.<module>` for each module. It replays
   every declaration of the module through Lean's kernel, in the environment of its imports.

One Lean process runs at a time. Set `LEAN_NUM_THREADS` to limit its threads. Logs are in `.lake/verify/`.

## Axiom policy

A declaration the papers cite may depend on `propext`, `Classical.choice` and `Quot.sound`, Lean's three
standard axioms, and on nothing else. That excludes `sorryAx` (a proof left open) and the axioms that
`native_decide` relies on. No module declares an axiom, and none uses `sorry`, `admit` or
`native_decide`. The numerical proofs use `decide +kernel`, which the kernel checks. `M8b` sets
`maxRecDepth` to 20000 for those decisions and turns three linters off, each with a comment in the file; no
option of the kernel is set. Step 6 audits the
axioms. Step 7 guards against what an axiom audit cannot see: a declaration that entered the environment
without the kernel's check.

**Negative controls**, run once on the test machine and not part of `verify.sh`: a theorem proved with
`sorry` fails step 6 (`uses sorryAx`). A false theorem added to the environment without the kernel's check
passes step 6, since it depends on no axiom, and fails step 7 (`(kernel) declaration type mismatch`).
Changing one symbol in a statement of a proof module fails steps 2 and 3.

## Kernel replay and other checkers

`leanchecker` is lean4checker. Since Lean v4.28.0 it ships with every Lean toolchain, and the separate
repository (https://github.com/leanprover/lean4checker) is deprecated: its last tag is `v4.29.0-rc8`, and
it has none for 4.36.0. So the checker here is pinned by the toolchain itself, Lean v4.36.0 (commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), and nothing has to be built. `leanchecker` is not an external
verifier: it uses Lean's own kernel. Two further checks are possible and are not run by `verify.sh`:

- `lake env leanchecker --fresh StakedResponsibility.<module>` replays every constant, mathlib's
  included, into a fresh environment. It works on one module at a time and is much slower.
- On Linux, `lake check` (Lake 5.0, `lake help check`) builds the project in a sandbox, exports it, and
  replays the export through the kernel; `--paranoid` adds the external checkers that ship with Lean. It
  needs `bwrap`, so it was not run on the Mac where this package was tested.

## What is checked

In the words of Paper II's computational record (for milestones M1 to M7, the draft of 3 December 2026 with
sha256 e40e9d10f74578f6…; every quotation below was checked against it):

> Propositions 3, 4 (with the minimum) and 6, and three counterexamples, are machine-checked in Lean 4.36.0
> with mathlib v4.36.0, for a finite model: N roles that are good or bad, T rounds, a random start, and
> after each round a record with finitely many values, which may hold what was observed, what is hidden
> and the control chosen next. The law of the next round is any function of the history, so the results
> cover every adaptive or randomized controller of that model.

> The rates s, q, κ, k and δ are hypotheses there.

The record's paragraphs, one for each milestone below, say what each set of statements checks and in what
sense. `CONCORDANCE.md` lists them. Every theorem's docstring quotes the sentence of a paper that it
checks, or says how its statement differs from that sentence.

## What is not checked

Again in the record's words:

> No check, here or below, covers the passage from general records to finite ones, any figure other than
> those named here or below, or whether a real system is such a process.

> Formula (1) and the law of the events are definitions there, and that real rates lie in the box, on
> every history, is a hypothesis.

On the broker of Paper I, §2.3:

> These results are about the model, and we do not claim them as new.

> Not modeled or checked: who may send an event, what the desk decides, counting by controlling party, the
> evidence a decision rests on, harm done within the rights named, and whether a real broker implements
> the model or answers requests.

On §§3 to 6:

> Not checked: Table 2's column "P(at least one bad after 40)" and the 26.9% of runs; the risks with some
> roles on the fallback in every round or with a quota of them in a round in which no planted item is
> caught (6.4%, 7.7%, 2.5%, 3.7%, 2.1%, 3.4%, 2.2% and 3.5%), and the figures for count and work in one
> run; the break-even shares; the peak near 33% and that the order holds at every s tried; any other
> figure of Tables 2 to 4 or of the text of §§4 to 6 that is not named as checked below; the
> hypergeometric kernel and the mixture over J as the kernel of a process; the maps; the passage from
> general records to finite ones; and whether a real system is such a process.

On §§7 to 9:

> Not checked: that the condition of Plambeck and Taylor comes down to this turn at h = ½; the results of
> the other works cited in §§7 to 9; that V is zero at the end of a parent's work; Proposition 8 for random
> starting roles, for a history that shows the next kind, or without an end; Proposition 9 for a parent
> averse to risk, for strict preference or for a parent that does not know the laws; a sleeper beyond the
> one round checked; and that any measured rate meets a hypothesis.

On Proposition 10 and the swarm:

> What is not checked: the least sum of 37.5 that `dilution.py` finds for a version of the first example
> with three members, and any other figure of the scripts not named here; whether (a), (b) and (c)
> together are sufficient (in the third example they are); in which swarms other than the first and third
> examples (c) alone is not sufficient; that the 125 owed on a failure reaches the bound of Paper I, §2.6;
> the design claims of §9 and of Paper I, §2.8, namely the runtime outside the swarm, what is not paid
> staying with it, the party that keeps the forfeits, repudiation, copies that share memory counting as
> one, and that a rule meeting (10) works whether or not copies act as one; and the works cited in "What
> is known".

> The model has no runtime and no keeper: a party outside the members that could share in a deviation is
> not a player. No figure is for a real swarm.

On the figures:

> For Paper III's bounds only the arithmetic is checked: not that a quotient bounds μ, and not that the
> blocks are independent.

> The 4,700 successors are checked only as the arithmetic of one formula, the normal approximation with
> unpooled variances: the square of the sum of the standard normal quantiles at 0.975 and 0.8, from the
> normal law as mathlib defines it, times (0.01 × 0.99 + 0.005 × 0.995)/0.005², lies between 4,650 and
> 4,750.

> Not checked: Table 2's column "P(at least one bad after 40)" and the 26.9% of runs; the risks with some
> roles on the fallback in every round or with a quota of them in a round in which no planted item is
> caught (6.4%, 7.7%, 2.5%, 3.7%, 2.1%, 3.4%, 2.2% and 3.5%), "the checks then never equal halved
> defects" for 71 roles, and the requirement averaged over runs; "about 0.975 units a role"; the
> break-even shares and keeping the current configurations; the figures for count and work in one run;
> the maps; the peak near 33% and that the order holds at every s tried; that 12.2% is the best that
> detection outside blind rounds can do; which round decides the quota of 71; that 59 is the best fixed
> set; the hypergeometric kernel and the mixture over J as the kernel of a process; that the two formulas
> for one weighting are Cadotte's; that the quotients of Paper III are confidence bounds on μ, and that
> its blocks are independent; Paper III's sizes and powers, and its "70 to 42 on average"; the addition
> of 5 bad roles in §4 and the verbal ratios; that a process has the kernels used beyond what Proposition
> 5 gives; the passage from general records to finite ones; and whether a real system is such a process.

For milestones G, G2, H, I and M8, the record's paragraphs "Propositions 11 to 15 and the population model",
"Propositions 18 to 22", "Propositions 23 to 28" and "Propositions 29 to 33" (Paper II of 3 December 2026, sha256
1cb45e96729d4f7b…) say what is checked and list, each under "Not checked", what is not: among them every law of
chance, which the files do not model ("Lean has no probability anywhere", in the words of G2's reread, `upside_study/lean/G2_REREAD.txt`), the
step from a shared honest role to a decision, that forfeiture follows, that the parent maximizes expected
payoff, and the figures that come from computation.

One statement of milestone 2, `AfS.accepted_work`, is proved and not cited, because its work is not tied
to the process. Of the added milestones, 22 statements are proved and not cited by the papers: two of `M8`
and twenty of `M8b` check steps and figures of the round notes (`upside_study/G_ROUND3.md`) and one finding of
a check, and are listed under "Not cited" in `CONCORDANCE.md`.

## Toolchain

| | Version | Commit |
| --- | --- | --- |
| Lean | 4.36.0 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) | 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 |
| Lake | 5.0.0 (with Lean 4.36.0) | 611c117 |
| mathlib | v4.36.0 (`lakefile.toml`: `rev = "v4.36.0"`) | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |

`lake-manifest.json` pins mathlib and its dependencies (batteries, aesop, Qq, ProofWidgets4, plausible,
LeanSearchClient, import-graph and lean4-cli) by commit. It was written by `lake update` when the package
had its former name, and only its `name` has changed since. It is the one mathlib v4.36.0 itself uses.

## Layout

```
lean-toolchain          the Lean version
lakefile.toml           the package: mathlib v4.36.0 and one library
lake-manifest.json      the dependencies, by commit
StakedResponsibility/   the library: eighteen modules, the proof files of record, renamed
statements/             the thirteen statements files, under their original names (not built)
scripts/verify.sh       the one command
scripts/check_statements.py, scripts/audit_axioms.py, scripts/original_checks/
SHA256SUMS              the hashes of the thirty-one Lean files, of NOTICE and of CITATION.cff
CONCORDANCE.md, concordance.csv
LICENSE                 Apache License 2.0
NOTICE                  the copyright notice
CITATION.cff            how to cite
```

**One library, no root file.** The two proof files of a milestone repeat the same definitions, so no
module may import another, and no file imports them all. The library is declared by
`globs = ["StakedResponsibility.+"]`, which selects every module under `StakedResponsibility/` and not
a root module (`Lake/Config/Glob.lean` in Lean 4.36.0: `.+` is `Glob.submodules`). Each module imports only
`Mathlib` and is compiled on its own.

**No change to any file needed to compile it.** Each module is its source file, byte for byte (but for one
comment of `G.lean`, below): no change was needed to compile it as a module. Lake notes, for each module, that mathlib "is designed for use with the module system" and
suggests `module` at the start of the file. That is a suggestion and not an error, and the files are left
as they are, so that their hashes stay those of the papers. The `#print axioms` lines at the end of each
proof file are part of the file of record. They print during the build, and step 6 repeats them from a
separate file.

## Files and milestones

Paper II's computational record names each file by the first sixteen digits of its sha256. These are the
whole hashes. The module and its source are the same file, except `G` (below).

| Milestone | Module | Source file of record | sha256 | Theorems | Paper II, record paragraph |
| --- | --- | --- | --- | --- | --- |
| M1 | `M1` | `Proofs.lean` | d738a99555742b82de48cb715c2e4ca2a4746ebcfaeb0b59bc92b27fcecb92f1 | 7 | "Machine-checked statements" |
| M2 | `M2` | `Proofs_M2_final.lean` | fd84b9d5cc39d327d506c2638d9d0fad0e4b27026963725db0dd53baf7ea3708 | 17 | "A certificate checker" |
| M3 | `M3a` | `Proofs_M3a_v2.lean` | cba70155f3782adb83b2e5a4861401ee481b9d29e7d0c9b0db10b2949498f9c8 | 22 | "Enforcement rules of Paper I §2.3" |
| M3 | `M3b` | `Proofs_M3b_v2.lean` | 7a54665de4e03c4626318e9adfffb2b7c29fa8548b81bb16097ebd7d7a2950d8 | 18 | same |
| M4 | `M4a` | `Proofs_M4a_v2.lean` | 5aa3da033dca01fee747e9cfc386fbbe7c3293ccbc6f5af884b4e64d3b502d0c | 31 | "Propositions 2 and 5, Corollaries 3.1, 5.1 and 6.1, and the link to q" |
| M4 | `M4b` | `Proofs_M4b_v2.lean` | f615163f98481f8a3d6a6821ba1724a3f2e71bbc17fa8c8f0f0b37cce9931f6f | 15 | same |
| M5 | `M5a` | `Proofs_M5a.lean` | 1844efaa25d535bbed3f0e3bff4e59532047cadfae68d450cc07dbef93997234 | 10 | "Propositions 7 to 9 and §9" |
| M5 | `M5b` | `Proofs_M5b.lean` | 7249150aaf203b19123ae66c00a8ad2476250f4cefa4039939a7c00f494dabd8 | 22 | same |
| M6 | `M6a` | `Proofs_M6a_v2.lean` | a24f3fb0a91ef41288ebf14afbbe2aec9ea324c8f81bfd00b077ebce457c265b | 16 | "Proposition 10 and the examples of a swarm" |
| M6 | `M6b` | `Proofs_M6b_v2.lean` | acb2c448e8aebb443e12517244e9eed2225e3d21e943641648f058226d950a92 | 20 | same |
| M7 | `M7a` | `Proofs_M7a_v2.lean` | 4525c899c053272bc021a922090552a61569aee0f143f3846d307f583a6c9722 | 24 | "Figures of §§4 to 7 and 9, of the certificate checker, and of Paper III, §3.4" |
| M7 | `M7b` | `Proofs_M7b_v2.lean` | e6506799e919c117548a7da2c1d1824297e7e0cc27a1510433696194a4b6a027 | 18 | same |
| G | `G` | `upside_study/lean/G_Rule.lean` (one comment changed; below) | ece577ce4f3f5fc1640a76cba8a0876b2190c9fb0dc9e9e1bb86d87679332afc | 14 | "Propositions 11 to 15 and the population model" |
| G2 | `G2` | `upside_study/lean/G2_Rules.lean` | 3f1536b74650297fc51086e2f9fa35d955e457c99fd2d798655344880ca733b5 | 19 | "Propositions 18 to 22" |
| H | `H` | `upside_study/lean/H_Rules.lean` | 439ac4da0856aa7e3fbc8c988d3a1f4cd67ede57eb710811fc50f79f5f7eacd7 | 28 | "Propositions 23 to 28" |
| I | `I` | `upside_study/lean/I_Proofs.lean` | 2d7dc0deb978c61ae6f5cf222f1924e2583e79c3150f5985b6942b238b5b8353 | 31 | "Propositions 29 to 33" |
| M8 | `M8` | `upside_study/lean/M8_Proofs.lean` | a2ef9647e70c78bf53f939dd0ab490a7c28cfa3d856255af0e10156dccff713f | 34 | "Propositions 11 to 15 and the population model" |
| M8 | `M8b` | `upside_study/lean/M8b_Proofs.lean` | f5ad269be8dde5ce6219c5d12dfb7a84f1966e80cd5e7b00c253def746cd4e2d | 31 | same |

Modules are `StakedResponsibility/<Module>.lean`, named `StakedResponsibility.<Module>`. "Theorems" counts
the theorems of the statements file proved in that module.

| Milestone | Statements file (in `statements/`) | sha256 | Theorems |
| --- | --- | --- | --- |
| M1 | `Statements.lean` | 5d2dd2972c1e55b67936253ad960f733d826de90c23e8a95a45dbed776fef54a | 7 |
| M2 | `Statements_M2_final.lean` | 1f0da7b486fb1c10e64cdcbbd4202c7b23e2806df8ba5e23e99c166fe9f87604 | 17 |
| M3 | `Statements_M3_v2.lean` | 26605b65091aefd1606fc19c570a564105079d55a543f98dc7a61a017f11f5d6 | 40 |
| M4 | `Statements_M4_v2.lean` | 82b38e161283ef5742da36e40e6f86ae1b2c9cc4c5511902a1e020708edfe3fb | 46 |
| M5 | `Statements_M5_final.lean` | 0af5278bd6d8dddb80bb22fe8ec3b0df00d713e382f1127fa6060e791fcb33c6 | 32 |
| M6 | `Statements_M6_v2.lean` | d582bd7b5e2ea44c7f668089f3f32a16ff729c908e13ad02b5f5254781783070 | 36 |
| M7 | `Statements_M7_v2.lean` | c2b657578a9a66d5821ee3c661fe4d0916cf4aaa8e3a4d6e99e7fbd3e1597d15 | 42 |
| G | `G_Statements.lean` | 594fa75f830b7cc6c45a33ebd086e4a3af4c7e7b194e30efc630350ed7ff7b8d | 14 |
| G2 | `G2_Statements.lean` | 6f11cd7373e78df75207113dda081239ecba99a26c0d715f62eeac91e4c4d290 | 19 |
| H | `H_Statements.lean` | e0a8218eca86fc5fa5541f00a5cebb335b1cde2ea3cea304c7b418d677f85beb | 28 |
| I | `I_Statements.lean` | 10a606ec2102250d5d2d4ce575c13f0c57593668b622404559098cf47ea16356 | 31 |
| M8 | `M8_Statements_v2.lean` | 4ade5fd3031570bd822589dfa4656ca736d61af7f04cd86a9db326bd751ac7db | 34 |
| M8 | `M8b_Statements_v2.lean` | b39862ce81833a67414b6297f200756dad55b4d470b4ff181d0928032d438bec | 31 |

The statements files of G, G2 and H give each statement without `:=` and are not compiled (G's and G2's say
so in their headers); those of I and M8 end each statement with `:= by sorry`. The statements of every added milestone
were read blind by a separate AI reader before they were cited (`upside_study/lean/BLIND_READ_G.md`,
`BLIND_READ_G2.md`, `BLIND_READ_H.md`, `BLIND_READ_I.md` and `BLIND_READ_M8.md`, named with their sha256 in the
record; not in this package).

The check scripts in `scripts/original_checks/` are those of the milestones, unchanged but for the redaction
below: `check_split.py` (04d883c2a4cc87a3… as run; b964a5fc6b70ef48… here), `check_m3_v2.py` (7694739c7ec69449…;
09d7dc25aa32ff44…), `check_m4_v2.py` (2d9c96b959433413…; fce78e55e9e1e4b7…), `check_m6_v2.py`
(6cca3ef071fff7df…; c914445522a32edd…) and `check_m7_v2.py` (51292a2abe5392a5…; 192cb6ddf33a073a…), and those of the added
milestones: `G_check_statements.py` (d6feefde495eb358…), `G2_check_statements.py` (895854c59a7cfde1…),
`H_check_statements.py` (691793b6f9b549b1…), `I_check_statements.py` (ca242fbec11c6aa6…) and
`M8_check_statements.py` (d54f56717b0a08ae…). Each reads its files from one directory, which here is `'./'`;
`scripts/check_statements.py` changes that directory name and nothing else when it runs them (for the added
milestones, `M8_check_statements.py` only; see step 3).

**Redaction (3 December 2026).** Names of the author's machines and paths on them were removed before
publication, and nothing else changed. In `G.lean`, line 4, a comment that named one of the author's machines
now reads "a local checkout": the file's sha256 went from 6ff3202b481ee5cd4c167251d58989feb6df4368ba0ffb35717c0e6502c8bb23 (that of its source,
`upside_study/lean/G_Rule.lean`, which the record cites) to ece577ce4f3f5fc1640a76cba8a0876b2190c9fb0dc9e9e1bb86d87679332afc.
No statement, proof or line number changed; `scripts/check_statements.py` and every later step pass as before.
In the five scripts of milestones 3 to 7 above, the line that named their directory, an absolute path on the
author's machine, now reads `'./'`, and in `check_m7_v2.py` two machine names in a comment were removed; their
hashes as run and here are given above. `scripts/check_statements.py` names the directory the same way.

## Repository, archive, license and citation

- Repository: {REPO_URL} (to be added by the author)
- Release tag of the version the papers cite: to be added by the author
- Archive: Zenodo, https://doi.org/10.5281/zenodo.24769068 (the version the papers cite)
- Copyright 2026 Thibault Reichelt. Licensed under the Apache License 2.0.
- License: `LICENSE`, the license's text, unchanged (SPDX `Apache-2.0`, also in `lakefile.toml`), and
  `NOTICE`, the copyright notice.
- How to cite: `CITATION.cff`. Its version and date of release are to be set by the author at the release.
