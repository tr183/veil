# Staked Responsibility: the Lean formalization (release of 3 December 2026)

This package holds the Lean 4 files that the papers *Staked Responsibility* I to III cite as machine-checked:
63 modules in four libraries, 2,696 theorem and lemma declarations, and the statements files in which the cited
statements were written first, with every proof open. Each module is its proof file of record, byte for byte;
`SHA256SUMS` holds every file's hash. `concordance.csv` links each cited claim to its declaration, its line in a
module and its line in a statements file.

The previous release (`StakedResponsibility_v2`) held the eighteen modules of milestones M1 to M8 (M1 to M7b, G,
G2, H, I, M8 and M8b), thirteen statements files and 377 statements. This release keeps all of them, with one
module changed (below), and adds the results of 3 December 2026 that Paper II's Computational record names as checked
in Lean and "not yet in the release package":

- **N1** (Corollary 8.1, Propositions 34 and 35) and **N2** (Proposition 36, the keeper of forfeits);
- **N3** (the bound with rates that change by round, after Proposition 3), **N4** (Corollary 4.1, both parts),
  **N5** (Corollary 4.2), **N6** (Corollary 4.2 needs its δ; chances of failure for each round add up),
  **Anytime** (Corollary 4.3) and **AnytimeDrift** (Corollary 4.3(iv));
- **MapA**, **MapB** and **MapC** (Lemma 45 and Propositions 47 to 49, 51 and 53), **Map46** (Propositions 46 and
  50), **P50Cap** (Proposition 50(b)) and **Map52** (Proposition 52 and the certificates), all of §10;
- **MapCert**, with **MapCertCommon** and the thirteen data files of **MapCertData** (the certificates of Table 7,
  checked end to end: the paragraph "The certificates of Table 7 in Lean" of Paper II's Computational record, §10);
- **Prop22Bound** (§9, the paragraph "Proposition 22 as a bound": Corollaries 4.1 to 4.3 for a removal chance of at
  least Λ and entries with mean at most b_E) and **Mix51** (§10, the paragraph "Mixing actions" after Proposition 51),
  both added on 4 December 2026 and named in Paper II's Computational record ("Propositions 18 to 22" and "Lemma 45
  and Propositions 47 to 49, 51 and 53 in Lean");
- the library **Limits** (Propositions 16, 17 and 54 of §11, and **Arms**, Corollary 54.1);
- the libraries **EnforceableCore** and **WorkCap**, the model of the runtime of Paper II, §9, in its eighth version
  (v8: the loss rule, the pending-report hold and the work cap), which checks Propositions 37 to 44.

**StakedResponsibility.I changed.** Proposition 32(a) was corrected on 3 December 2026: `I5.stake_unbounded` now
asks that the total variation be at most 1 (`∀ M : ℝ, ∃ tv : ℝ, 0 < tv ∧ tv ≤ 1 ∧ M < Δ / tv`, with witness
min 1 (Δ/(|M| + 1))), and its proof changed. The correction is in Paper II. This release builds that version:
`I.lean` 6c89de184148ba7b85cfa0ac210a52bf38039fb4c01eeeedebdb376e5198089f, with `statements/I_Statements.lean`
9a5811c33222f7a1f728149265d506d97b84a996823540f620eef72cd2097e6c. The superseded pair, which Paper II's record still
cites by its first sixteen digits (`I.lean` 2d7dc0deb978c61ae6f5cf222f1924e2583e79c3150f5985b6942b238b5b8353,
`I_Statements.lean` 10a606ec2102250d5d2d4ce575c13f0c57593668b622404559098cf47ea16356), is not in this release. The
two versions differ in that one statement and its proof only; every other statement of I, its line numbers and the
other 30 theorems are unchanged.

Module names and namespaces are those of the source folders. The files of M1 to M8 keep the namespace `AfS` of the
papers' former title, *Answering for Successors*, and so do the added files (`AfS`, `AfS.Map`, `AfS.Limits`,
`AfS.Core`, `AfS.WorkCap`), because renaming them would change the hashes the papers cite.

## Verify

```
scripts/verify.sh
```

Run it from the package's root, in a fresh copy. It exits with status 0 only if every step passes, and with 1
otherwise.

**Requirements.**

- **Lean 4.36.0**: `lake` and `lean` of `leanprover/lean4:v4.36.0` on `PATH` ([elan](https://github.com/leanprover/elan)
  selects them from `lean-toolchain`). `leanchecker` ships with that toolchain.
- **mathlib v4.36.0**, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, pinned with its dependencies (batteries,
  aesop, Qq, ProofWidgets4, plausible, LeanSearchClient, import-graph and lean4-cli) by commit in
  `lake-manifest.json`. It is not in this package. By default `verify.sh` fetches it and its dependencies from
  GitHub and mathlib's prebuilt files from mathlib's cache (`lake exe cache get`, about 8 GB in `.lake/`), which
  needs `git` and `curl`. To use a checkout of that commit already built on the machine, set `MATHLIB_PATH` to it:

  ```
  MATHLIB_PATH=/path/to/mathlib4 scripts/verify.sh
  ```

  `scripts/local_mathlib.py` then checks the checkout's commit and its dependencies' commits against
  `lake-manifest.json` and, after step 2, writes `lakefile.toml` and `lake-manifest.json` with mathlib as a path
  dependency and its packages directory as the package's; the release's two files are put back when the script
  ends, and the files are checked against `SHA256SUMS` again.
- `python3`, and `shasum` or `sha256sum`.

Either way nothing of mathlib is built: if it is not up to date, the script stops. One Lean process runs at a time.
`LEAN_NUM_THREADS` limits its threads (with `MATHLIB_PATH` it is also passed to Lean as `--threads`). Logs are in
`.lake/verify/`.

**What it does.**

1. **Toolchain.** `lean --version` reports the version that `lean-toolchain` names.
2. **Files.** Every file of the package matches `SHA256SUMS`.
3. **Statement checks** (`scripts/run_statement_checks.py`, text only). Every statements file is checked against
   its proof module, word for word, by the script its milestone was checked with, kept unchanged in
   `scripts/original_checks/` (table below). M1 to M8 run through `scripts/check_statements.py`, the previous
   release's script, which now pairs `statements/I_Statements.lean` of 3 December with the built `I.lean`. The
   limits' statements are checked against `statements/limits/Audit.lean`, which restates each under the name
   `audit_<name>` and proves it with the theorem; step 6 elaborates that file. Last, every module is scanned,
   comments removed, for `sorry`, the tactic `admit`, `native_decide`, an axiom declaration, `implemented_by`,
   `extern` and `@[csimp]`.
4. **mathlib.** Up to date (`lake build --no-build +Mathlib:olean` fails if any module of mathlib would have to be
   built).
5. **Build.** `lake build +<module>` for each of the 63 modules in dependency order, then `lake build` for the four
   libraries. Any error, or any declaration that uses `sorry`, fails the step. Other warnings are counted and
   listed in `.lake/verify/warnings.txt` and do not fail it.
6. **Statements elaborated.** `lake env lean` on every statements file but the three of G, G2 and H, which give
   their statements without `:=` (their headers say they are not compiled), and on `statements/limits/Audit.lean`.
   Each must exit 0 with no error; the open statements report `sorry`, as they should, except in `Audit.lean`,
   where none may.
7. **Joint axiom audit** (`scripts/joint_audit.py`). `#print axioms` on 1,632 names, in the nine files
   `audit/Audit_Release_G1.lean` to `G9.lean`, then the checker. The names are every name the source folders' own
   audits covered (`audit/names.tsv`, with the audit each came from): the 421 declarations of the previous
   concordance and the audits of the added modules. Nine files, because M1 to M7b declare the same names (for
   example `AfS.Process.never`) and Lean refuses to import them together; the groups are import sets Lean accepts
   (`audit/groups.tsv`), and every name is printed in a group that imports its module. The checker fails on an
   error, a name reported other than once, a name not asked for, a name of `names.tsv` printed in no group that
   imports its module, a declaration of `concordance.csv` not audited with its module, and any axiom other than
   `propext`, `Classical.choice` and `Quot.sound` (so on `sorryAx` and on `Lean.ofReduceBool`).
8. **Kernel replay.** `lake env leanchecker <module>`, one module per call, for each of the 63 modules: every
   declaration of the module is replayed through Lean's kernel in the environment of its imports.

The run of record, on m41 with a local mathlib, is in `verify_record/`; it is not in `SHA256SUMS`,
since it records a check of that file.

## Axiom policy

A declaration the papers cite may depend on `propext`, `Classical.choice` and `Quot.sound`, Lean's three standard
axioms, and on nothing else: not on `sorryAx` (a proof left open), and not on the axiom that `native_decide` relies
on. No module declares an axiom, and none uses `sorry`, `admit` or `native_decide`. The numerical proofs use
`decide +kernel`, which the kernel checks. Step 7 audits the axioms; step 8 guards against what an axiom audit
cannot see, a declaration that entered the environment without the kernel's check. `Limits/Prop16.lean` names a
set of admitted records `admit`; that is a binder, not the tactic.

## Kernel replay and other checkers

`leanchecker` is lean4checker, shipped with every Lean toolchain since v4.28.0, so the checker is pinned by the
toolchain itself, Lean v4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). It uses Lean's own kernel and is
not an external verifier. Not run by `verify.sh`: `lake env leanchecker --fresh <module>`, which replays mathlib's
constants too, and, on Linux, `lake check` with `--paranoid`, which needs `bwrap`.

## Toolchain

| | Version | Commit |
| --- | --- | --- |
| Lean | 4.36.0 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) | 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 |
| Lake | 5.0.0 (with Lean 4.36.0) | 611c117 |
| mathlib | v4.36.0 (`lakefile.toml`: `rev = "v4.36.0"`) | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |

`lake-manifest.json` is the previous release's, unchanged: the dependencies are the same.

## Layout

```
lean-toolchain            the Lean version
lakefile.toml             the package: mathlib v4.36.0 and four libraries
lake-manifest.json        the dependencies, by commit
StakedResponsibility/     49 modules: M1 to M8b, G, G2, H, I, N1 to N6, Anytime, AnytimeDrift, Prop22Bound, MapA, MapB,
                          MapC, Mix51, Map46, Map52, P50Cap, MapCert, MapCertCommon
  MapCertData/            MapCert's 13 data files, generated (below), one for each map of Table 7 and one for H = 4
Limits/                   8 modules: Defs, Ident, Ident2, Prop16, Prop17, Prop17b, Proofs, Arms
WorkCap/                  2 modules: Model, Proofs
EnforceableCore/          4 modules: Model, Proofs, HoldDefs, Hold
statements/               the statements files (not built): those of M1 to M8 and of the added modules;
  limits/                 the limits' Statements.lean and Audit.lean
  core/                   the core's Statements.lean, HoldStatements.lean and WorkCapStatements.lean
audit/                    the joint axiom audit: Audit_Release_G1..G9.lean, names.tsv, groups.tsv
scripts/verify.sh         the one command
scripts/run_statement_checks.py, check_statements.py, joint_audit.py, local_mathlib.py
scripts/original_checks/  the milestones' own statement checks, unchanged
scripts/provenance/       gen_mapcert_data.py, which generated MapCertData/ (provenance only; verify.sh does not run it)
concordance.csv           claim -> declaration -> module line -> statements line
SHA256SUMS                the hash of every file but itself and verify_record/
verify_record/            the run of record (not in SHA256SUMS)
LICENSE, NOTICE, CITATION.cff
```

**Libraries and imports.** Each library is declared by a glob `<Lib>.+`, which selects every module under
`<Lib>/` and not a root module (Lean 4.36.0, `Lake/Config/Glob.lean`: `.+` is `Glob.submodules`); no file
`<Lib>.lean` exists. The modules of M1 to M8 import only `Mathlib`, and none imports another, because the two files
of one milestone declare the same definitions. The added modules import the ones they build on, unchanged: N1
imports M5a; N2, M6a; N3, M1; N4, N3; N5, N4; N6 and Anytime, N5; MapC, M4a and MapA; MapB, MapA; Map46 and Map52,
MapB; P50Cap and MapCert, Map46; AnytimeDrift, Anytime; Prop22Bound, AnytimeDrift (and through it M1, N3, N4, N5 and
Anytime); Mix51, MapA; MapCertCommon, MapCert; each file of MapCertData,
MapCertCommon; the limits' modules each other, and Arms, Ident2; EnforceableCore.Model, WorkCap.Model; Hold,
Proofs and HoldDefs. Lake notes, for each module, that mathlib "is designed for use with the module system"; that is
a suggestion, and the files are left as they are, so that their hashes stay those of the papers.

## Modules

"Theorems" counts theorem and lemma declarations in the file, comments aside. "Origin" is the folder of the
author's working tree the file was taken from, byte for byte; `new_results_2026-12-03` is the folder of the
results of 3 December, `new_results_2026-12-04` that of 4 December, and `core_2026-12-03/v8_losshold_workcap` that of the core's eighth version.

| Module | Origin (source folder) | sha256 | Theorems | Checks |
| --- | --- | --- | ---: | --- |
| `StakedResponsibility.Anytime` | new_results_2026-12-03/anytime | 4f47b1cd42239a33b070848c667e8aa7047951e7d304ac7c203905794a4621ad | 29 | Paper II §4, proposed Corollary 4.3 (anytime bound), with Corollaries 4.1 and 4.2 |
| `StakedResponsibility.AnytimeDrift` | new_results_2026-12-03/anytime_drift | 9357332bdb1b5b2ffcf607a0aab3a88f9245d346f16ce816b7dab7106da0bd72 | 7 | Paper II §4, Corollary 4.3(iv) (reaching b in any round when s_t ≤ 1, without the premise of (ii)), in the forms of (a) and (b), and that its bound is at most that of (i) |
| `StakedResponsibility.G` | previous release (StakedResponsibility_v2) | ece577ce4f3f5fc1640a76cba8a0876b2190c9fb0dc9e9e1bb86d87679332afc | 15 | Paper II: Proposition 11, Proposition 12, Proposition 13, Proposition 14, Proposition 15 |
| `StakedResponsibility.G2` | previous release (StakedResponsibility_v2) | 3f1536b74650297fc51086e2f9fa35d955e457c99fd2d798655344880ca733b5 | 21 | Paper II: Proposition 18, Proposition 19, Proposition 20, Proposition 21, Proposition 22 |
| `StakedResponsibility.H` | previous release (StakedResponsibility_v2) | 439ac4da0856aa7e3fbc8c988d3a1f4cd67ede57eb710811fc50f79f5f7eacd7 | 28 | Paper II: Proposition 23, Proposition 24, Proposition 25, Proposition 26, Proposition 27, Proposition 28 |
| `StakedResponsibility.I` | new_results_2026-12-03/StakedResponsibility | 6c89de184148ba7b85cfa0ac210a52bf38039fb4c01eeeedebdb376e5198089f | 31 | Paper II Propositions 29-33 (v2 concordance); this version has the Prop 32(a) fix, I5.stake_unbounded with tv <= 1 (chosen by the coordinator, 3 Dec; the fix is in Paper II) |
| `StakedResponsibility.M1` | previous release (StakedResponsibility_v2) | d738a99555742b82de48cb715c2e4ca2a4746ebcfaeb0b59bc92b27fcecb92f1 | 39 | Paper II: Proposition 3, Proposition 4, Proposition 6, §6 |
| `StakedResponsibility.M2` | previous release (StakedResponsibility_v2) | fd84b9d5cc39d327d506c2638d9d0fad0e4b27026963725db0dd53baf7ea3708 | 44 | Paper II: Computational record, Proposition 1, Proposition 3, Proposition 4 |
| `StakedResponsibility.M3a` | previous release (StakedResponsibility_v2) | cba70155f3782adb83b2e5a4861401ee481b9d29e7d0c9b0db10b2949498f9c8 | 114 | Paper I: §2.3, §2.8; Paper II: Computational record |
| `StakedResponsibility.M3b` | previous release (StakedResponsibility_v2) | 7a54665de4e03c4626318e9adfffb2b7c29fa8548b81bb16097ebd7d7a2950d8 | 113 | Paper I: §2.3, §2.6, §2.8; Paper II: Computational record |
| `StakedResponsibility.M4a` | previous release (StakedResponsibility_v2) | 5aa3da033dca01fee747e9cfc386fbbe7c3293ccbc6f5af884b4e64d3b502d0c | 126 | Paper II: Corollary 3.1, Corollary 5.1, Proposition 1, Proposition 2, Proposition 5, Propositions 2, Table 2, §3, §4, §5 |
| `StakedResponsibility.M4b` | previous release (StakedResponsibility_v2) | f615163f98481f8a3d6a6821ba1724a3f2e71bbc17fa8c8f0f0b37cce9931f6f | 79 | Paper II: Corollary 6.1, Proposition 6, Propositions 2, §6 |
| `StakedResponsibility.M5a` | previous release (StakedResponsibility_v2) | 1844efaa25d535bbed3f0e3bff4e59532047cadfae68d450cc07dbef93997234 | 61 | Paper II: Proposition 7, Proposition 8, Propositions 7, Table 5, §8 |
| `StakedResponsibility.M5b` | previous release (StakedResponsibility_v2) | 7249150aaf203b19123ae66c00a8ad2476250f4cefa4039939a7c00f494dabd8 | 58 | Paper I: §2.4; Paper II: Proposition 9, Propositions 7, Table 6, §9 |
| `StakedResponsibility.M6a` | previous release (StakedResponsibility_v2) | a24f3fb0a91ef41288ebf14afbbe2aec9ea324c8f81bfd00b077ebce457c265b | 38 | Paper II: Corollary 10.1, Corollary 10.2, Proposition 10, §9 |
| `StakedResponsibility.M6b` | previous release (StakedResponsibility_v2) | acb2c448e8aebb443e12517244e9eed2225e3d21e943641648f058226d950a92 | 109 | Paper I: §2.8; Paper II: Corollary 10.1, Proposition 10, §9 |
| `StakedResponsibility.M7a` | previous release (StakedResponsibility_v2) | 4525c899c053272bc021a922090552a61569aee0f143f3846d307f583a6c9722 | 245 | Paper II: Computational record, Corollary 6.1, Table 2, Table 3, Table 4, §4, §5, §6; Paper III: §3.4, §5 |
| `StakedResponsibility.M7b` | previous release (StakedResponsibility_v2) | e6506799e919c117548a7da2c1d1824297e7e0cc27a1510433696194a4b6a027 | 78 | Paper I: §2.4; Paper II: Computational record, Corollary 5.1, Table 5, Table 6, §6 |
| `StakedResponsibility.M8` | previous release (StakedResponsibility_v2) | a2ef9647e70c78bf53f939dd0ab490a7c28cfa3d856255af0e10156dccff713f | 55 | Paper I: §2.3; Paper II: Proposition 11, Proposition 12, Proposition 13, Proposition 14, Proposition 15 |
| `StakedResponsibility.M8b` | previous release (StakedResponsibility_v2) | f5ad269be8dde5ce6219c5d12dfb7a84f1966e80cd5e7b00c253def746cd4e2d | 79 | Paper I: §2.2, §2.3; Paper II: Computational record, Proposition 15, §12 |
| `StakedResponsibility.Map46` | new_results_2026-12-03/map46 | cf74d2889722ade2c1208b9b1cb9410c919b950e4a49d928326ea60b627bec19 | 56 | Paper II §10: Propositions 46 and 50; Propositions 47-49, Corollaries 47.1, 49.1, 49.2 without MapB's Facts |
| `StakedResponsibility.Map52` | new_results_2026-12-03/map52 | a0b6d6784eb03b150e1f5df582b7f6e67ba5353d3b4665f03323db90e45a08b5 | 182 | Paper II §10: Proposition 52 (one round) and the certificates of the map |
| `StakedResponsibility.MapA` | new_results_2026-12-03/map | 6aa5df1fb92712c27a4ce92ea29575f8d5a9d4362db5b798c6ddb424e03ab81d | 59 | Paper II §10: Lemma 45, algebra of Corollaries 49.1 and 49.2, Proposition 51 (a)-(d) mean recursion, algebra of Proposition 53 |
| `StakedResponsibility.MapB` | new_results_2026-12-03/map | fea14f26cdacf0885fb1616a70e1063d151209d9e509c93e5cc63f82a8d7b1f2 | 14 | Paper II §10: Propositions 47, 48, 49, Corollary 47.1, step of Corollaries 49.1 and 49.2 |
| `StakedResponsibility.MapC` | new_results_2026-12-03/map | 15737cb2923da08acf0e43712a052bceea239b0821a8a141f7e792fe91b4c27e | 2 | Paper II §10: Proposition 51(a) in the finite model (M4a) |
| `StakedResponsibility.MapCert` | new_results_2026-12-03/mapcert | b6a33cd34f37f183a75e6aef122c915ab857c7241c6c621f0c3b333cafa60a99 | 77 | Paper II §10, the certificates of Table 7 in Lean: the checker's recursion is the least Lagrangian and is attained, its evaluation of a policy gives Map46's A_H and works, passing rational certificates bound V_S and V_R, and the step from a box's corners to the box (rules after Proposition 47) |
| `StakedResponsibility.MapCertCommon` | new_results_2026-12-03/mapcert | 258c98dcb01f3c1c381df7c6a73bbcaf79495352b91e17e37dca6f50f15f96ab | 4 | what the data files share: the points of a line of a plane between a box's corners and in the domain |
| `StakedResponsibility.MapCertData.CertACentral` | new_results_2026-12-03/mapcert | dfcfb31b689729a7661e5d62727a70e26697da0e7f6df6eea44409e580e8d5ea | 113 | Paper II §10, Table 7, plane A (θ_c = 0, 1/4 and 1), central scenario: the lines of its cells and the example at the central point at H = 3, C = 21 (the gain in [0.002025, 0.002026]), 49 boxes, 11 L and 42 U checks (generated) |
| `StakedResponsibility.MapCertData.CertACentralH4` | new_results_2026-12-03/mapcert | b09d1d3a92fb8ecfa09b212dbb20f06302d64af5217374baa12f21552b7b6576 | 9 | Paper II §10, the example at the central point at H = 4, C = 28: both bounds of both classes and the gain in [0.003743, 0.003744] (generated) |
| `StakedResponsibility.MapCertData.CertAFavorable` | new_results_2026-12-03/mapcert | 627b3eb1ab8c1e7aca36476fd90c30400abc406292218d84ba666508125dc158 | 63 | Paper II §10, Table 7, plane A (θ_c = 0, 1/4 and 1), favorable scenario: the lines of its cells, 27 boxes, 19 L and 10 U checks (generated) |
| `StakedResponsibility.MapCertData.CertAPaper2` | new_results_2026-12-03/mapcert | 13f4654aa19dde4eacb5c58e3ee6366fd906ae9bb463037e1660b4fed0ee52e2 | 8 | Paper II §10, Table 7, plane A (θ_c = 0, 1/4 and 1), the rates of §5: the lines of its cells, 1 box, 2 L and 1 U checks (generated) |
| `StakedResponsibility.MapCertData.CertAStressed` | new_results_2026-12-03/mapcert | 4d26127607153f10eeaff4ce18d18e719ed7713d07294092a2ffe4aecb0f5ebf | 107 | Paper II §10, Table 7, plane A (θ_c = 0, 1/4 and 1), stressed scenario: the lines of its cells, 49 boxes, 13 L and 38 U checks (generated) |
| `StakedResponsibility.MapCertData.CertBCentral` | new_results_2026-12-03/mapcert | c010e1cb7bd2a57d3163f571bfac35074e6ac8002089ad3fa42b3396faf9b92b | 23 | Paper II §10, Table 7, plane B (c_s = 0), central scenario: the lines of its cells, 9 boxes, 3 L and 8 U checks (generated) |
| `StakedResponsibility.MapCertData.CertBFavorable` | new_results_2026-12-03/mapcert | c7784bbfcf91c11e0456290176f9f64c2bfeb1d8760057e367ef8d44307c8ebc | 25 | Paper II §10, Table 7, plane B (c_s = 0), favorable scenario: the lines of its cells, 10 boxes, 4 L and 8 U checks (generated) |
| `StakedResponsibility.MapCertData.CertBPaper2` | new_results_2026-12-03/mapcert | 66817c60545e4dc6607d760fec118f99f9bd42e5d8f81a4cfb00f09428c8d8aa | 25 | Paper II §10, Table 7, plane B (c_s = 0), the rates of §5: the lines of its cells, 10 boxes, 3 L and 9 U checks (generated) |
| `StakedResponsibility.MapCertData.CertBStressed` | new_results_2026-12-03/mapcert | 42a69fb1c8170f3861929eab2bb96838ddd40fe13726a1a5617c3f3bdc22bfcc | 21 | Paper II §10, Table 7, plane B (c_s = 0), stressed scenario: the lines of its cells, 8 boxes, 3 L and 7 U checks (generated) |
| `StakedResponsibility.MapCertData.CertFCentral` | new_results_2026-12-03/mapcert | d85f0328a5408ee7ec124a45ec86cb16486dfefc24bd5976272a2aa254474ac9 | 41 | Paper II §10, Table 7, plane F (ω_s = 0.95 and 3/4), central scenario: the lines of its cells, 17 boxes, 12 L and 7 U checks (generated) |
| `StakedResponsibility.MapCertData.CertFFavorable` | new_results_2026-12-03/mapcert | 85c740ef6d9562d34119d62192b45fee20318ffdd56703fef8e3ac04e82f197f | 39 | Paper II §10, Table 7, plane F (ω_s = 0.95 and 3/4), favorable scenario: the lines of its cells, 16 boxes, 14 L and 4 U checks (generated) |
| `StakedResponsibility.MapCertData.CertFPaper2` | new_results_2026-12-03/mapcert | c52dc05517ffa40672334a50694ae4c2924a036bbc4b9a93149f6077926cb986 | 7 | Paper II §10, Table 7, plane F (ω_s = 0.95 and 3/4), the rates of §5: the lines of its cells, 1 box, 2 L and 1 U checks (generated) |
| `StakedResponsibility.MapCertData.CertFStressed` | new_results_2026-12-03/mapcert | d373feb5e1b1ba7f5d1fb8b9b256efe00c2eae4d6b12ce17b89113111242d93f | 57 | Paper II §10, Table 7, plane F (ω_s = 0.95 and 3/4), stressed scenario: the lines of its cells, 25 boxes, 16 L and 11 U checks (generated) |
| `StakedResponsibility.Mix51` | new_results_2026-12-04/mix51 | ae4ba34675d58bac4328b394d36c488c726550b152c3fb0e05c8cce431f2f5ad | 9 | Paper II §10, "Mixing actions" after Proposition 51: a fixed random mixture of actions has Proposition 51's mean recursion with the averaged rates, which are rates and have κ > 0 when the actions used do, and its floor lies between the least and the largest floor of the actions used |
| `StakedResponsibility.N1` | new_results_2026-12-03/StakedResponsibility | bd6c669c58dfa7f1211226bdf3a8a10f0586d90357bee164eaf237f6d263aedc | 15 | Paper II Corollary 8.1, Propositions 34 and 35 |
| `StakedResponsibility.N2` | new_results_2026-12-03/StakedResponsibility | e6a6d0718f4eee0312605de339dae8c63098fad4de6be5b7dfa64d46661933c1 | 21 | Paper II Proposition 36 (keeper of forfeits) |
| `StakedResponsibility.N3` | new_results_2026-12-03/StakedResponsibility | a6405c195543523c9de67ac916d195c3751036bad706b54db32c39599b8f98ae | 7 | Paper II §3, Proposition 3 with rates that change by round |
| `StakedResponsibility.N4` | new_results_2026-12-03/delta | f7ff5b9e4ec2d2e63876dfa1ebbae9f625d21102923b33622ec5c98bb8c9cf0e | 19 | Paper II Proposition 3 rates by round on events failing with chance at most δ; Proposition 4 / Corollary 4.1 (a), (b) |
| `StakedResponsibility.N5` | new_results_2026-12-03/n5_arms | 858442b71887e69f50cfb1cfe577e50a6fa15e271c7ed25e8685241c92f23dea | 5 | Paper II Corollary 4.1(c), tail bound P(B_t ≥ b) ≤ δ + m_t/b |
| `StakedResponsibility.N6` | new_results_2026-12-03/n6 | 8d406d185bdb7fe203a64bfbe23a48aba06c68d166b2c8388b0d8501ae2180e4 | 7 | Paper II §4, Corollary 4.1 (δ over the whole horizon) and Corollary 4.2 (δ cannot be dropped) |
| `StakedResponsibility.P50Cap` | new_results_2026-12-03/p50cap | 5562e6b2ccdb2a6b26463cac488d6231e7fbf98f968cecb07470c61f56775823 | 28 | Paper II §10: Proposition 50 with a cap on the chance of an outbreak, and the counterexample after it |
| `StakedResponsibility.Prop22Bound` | new_results_2026-12-04/prop22_bound | 6bbd05f4f603d3e391e9ef99dfd0c022d0d43a6b68076121500ca9de16a70d74 | 3 | Paper II §9, "Proposition 22 as a bound": the step E[B_{t+1} \| F_t] ≤ (1 − Λ)B_t + b_E under any dependence between roles, the closed form of the bound on the mean, and Corollaries 4.1, 4.2 and 4.3(ii) and (iv) with s_t = 1 − Λ and c_t = b_E |
| `Limits.Arms` | new_results_2026-12-03/n5_arms | 6525bddbdbacc8b086c4090680eba3623ec2f18470d1797b8094ef6fbfc6c9a9 | 1 | Paper II Proposition 54 for two arms (Corollary 54.1) |
| `Limits.Defs` | new_results_2026-12-03/limits | 9f76fce0b6c8334ce5eb05b60987ed6e039ca7099000cdf0e84ef399a6abaef8 | 0 | definitions for Proposition 54, Propositions 16 and 17 |
| `Limits.Ident` | new_results_2026-12-03/limits | aef8abcb71beb3cfc1136fba3ff6f977e219424a8b4ae9f3393b23f6b7622c54 | 16 | Paper II Proposition 54 (identification limit), part 1 |
| `Limits.Ident2` | new_results_2026-12-03/limits | 4b7403c3ed315931f01e6b3c1e2a779b795961773b3afa565b1fbae36faf4285 | 14 | Paper II Proposition 54 (general limit, n = 200 instance, corollaries) |
| `Limits.Proofs` | new_results_2026-12-03/limits | 74da3a0e70425fa0ff05ee5916897067fa978545793e836da671edfcf618fb60 | 0 | collects Ident2, Prop16, Prop17b (no theorems of its own) |
| `Limits.Prop16` | new_results_2026-12-03/limits | daa53d3c83c3585306b120abdd6fcbb655ed3905b92925cdea8649eca4e2c036 | 8 | Paper II Proposition 16 |
| `Limits.Prop17` | new_results_2026-12-03/limits | 10f35af01c80faafeb3499a49e0d727311e1a386c202f212b97d6de48657a561 | 10 | Paper II Proposition 17 |
| `Limits.Prop17b` | new_results_2026-12-03/limits | 14c49a6ccda57f0d0b98899aba37bef080a0d7cc28780ce343cec6d0f93130a4 | 8 | Paper II Proposition 17 (15), bounds |
| `WorkCap.Model` | core_2026-12-03/v8_losshold_workcap | 75331c4112d2eb50c2413b786616b4d35252b8bf848faa78f197a5bb43c92ea2 | 0 | model of the work cap (Paper II Propositions 37-44, core v8) |
| `WorkCap.Proofs` | core_2026-12-03/v8_losshold_workcap | 9332f54d24b4900787c5798220eb86c257513213c154377f302b6049fb3be256 | 59 | the work cap, 27 statements (Paper II Propositions 37-44, core v8) |
| `EnforceableCore.Hold` | core_2026-12-03/v8_losshold_workcap | dda1b35ad41fc597d121e81c93347d59d8e70e1374b649a9fceee5ac91305c7e | 50 | the pending-report hold, 24 statements (Paper II Propositions 37-44) |
| `EnforceableCore.HoldDefs` | core_2026-12-03/v8_losshold_workcap | 4bcf6697d9e9a150723c3697243a712e6a0c4dffdb2cde51bbc45075fb38135a | 0 | definitions of the pending-report hold |
| `EnforceableCore.Model` | core_2026-12-03/v8_losshold_workcap | 817c7266f33e2fded2641a36dfc5e823af1c390eb468d6c1186695bc7c1fde25 | 0 | model of the enforceable core (Paper II Propositions 37-44) |
| `EnforceableCore.Proofs` | core_2026-12-03/v8_losshold_workcap | 8edf9fe2868fb0bbd8543e4318bfc15b51c3ae58ba1f5d71504cfa201ee62c7d | 115 | Paper II Propositions 37-44, 78 statements (C1a ...) |

## Statements files and their checks

Every statements file was written before its proofs, with every proof open, and read against the papers by a
separate AI reader (Paper II's Computational record says which, and when). "Theorems" counts the theorems the file
states.

| Statements file | sha256 | Theorems | Proved in | Checked by (`scripts/original_checks/`, unless named) |
| --- | --- | ---: | --- | --- |
| `statements/Statements.lean` | 5d2dd2972c1e55b67936253ad960f733d826de90c23e8a95a45dbed776fef54a | 7 | M1 | `scripts/check_statements.py` (logic of `check_split.py`) |
| `statements/Statements_M2_final.lean` | 1f0da7b486fb1c10e64cdcbbd4202c7b23e2806df8ba5e23e99c166fe9f87604 | 17 | M2 | `scripts/check_statements.py` (logic of `check_split.py`) |
| `statements/Statements_M3_v2.lean` | 26605b65091aefd1606fc19c570a564105079d55a543f98dc7a61a017f11f5d6 | 40 | M3a, M3b | `check_m3_v2.py` |
| `statements/Statements_M4_v2.lean` | 82b38e161283ef5742da36e40e6f86ae1b2c9cc4c5511902a1e020708edfe3fb | 46 | M4a, M4b | `check_m4_v2.py` |
| `statements/Statements_M5_final.lean` | 0af5278bd6d8dddb80bb22fe8ec3b0df00d713e382f1127fa6060e791fcb33c6 | 32 | M5a, M5b | `check_split.py 5` |
| `statements/Statements_M6_v2.lean` | d582bd7b5e2ea44c7f668089f3f32a16ff729c908e13ad02b5f5254781783070 | 36 | M6a, M6b | `check_m6_v2.py` |
| `statements/Statements_M7_v2.lean` | c2b657578a9a66d5821ee3c661fe4d0916cf4aaa8e3a4d6e99e7fbd3e1597d15 | 42 | M7a, M7b | `check_m7_v2.py` |
| `statements/G_Statements.lean` | 594fa75f830b7cc6c45a33ebd086e4a3af4c7e7b194e30efc630350ed7ff7b8d | 14 | G | logic of `G_check_statements.py` |
| `statements/G2_Statements.lean` | 6f11cd7373e78df75207113dda081239ecba99a26c0d715f62eeac91e4c4d290 | 19 | G2 | logic of `G2_check_statements.py` |
| `statements/H_Statements.lean` | e0a8218eca86fc5fa5541f00a5cebb335b1cde2ea3cea304c7b418d677f85beb | 28 | H | logic of `H_check_statements.py` |
| `statements/I_Statements.lean` | 9a5811c33222f7a1f728149265d506d97b84a996823540f620eef72cd2097e6c | 31 | I | logic of `I_check_statements.py`; and `check_new_statements.py` for `I5.stake_unbounded` |
| `statements/M8_Statements_v2.lean` | 4ade5fd3031570bd822589dfa4656ca736d61af7f04cd86a9db326bd751ac7db | 34 | M8 | `M8_check_statements.py verbatim` |
| `statements/M8b_Statements_v2.lean` | b39862ce81833a67414b6297f200756dad55b4d470b4ff181d0928032d438bec | 31 | M8b | `M8_check_statements.py verbatim` |
| `statements/N1_Statements.lean` | 2b3e4182c251796a1bd9ae4070ca9e4a40a924a0eedfab1e76ac52084d82a095 | 8 | N1 | `check_new_statements.py` |
| `statements/N2_Statements.lean` | e6cb59e14caa52708fe2c5903b2d736df4116f86d90a7a1272c18b27baacdb51 | 5 | N2 | `check_new_statements.py` |
| `statements/N3_Statements.lean` | 74a148dc5644948a0c44fa1395ba44e7d33bb1e787a7a4fb053b3afce9fd99eb | 3 | N3 | `check_new_statements.py` |
| `statements/N4_Statements.lean` | fbe66e7784331dac4464fd7e668b21c7b48c09b208f35b249cad9559edee1ac0 | 7 | N4 | `check_statements_N4.py` |
| `statements/N6_Statements.lean` | 5d9f3d9794f43193e65bf0f8176706b6dfb10817431018f26266512d86a28004 | 3 | N6 | `check_statements_N6.py` |
| `statements/Anytime_Statements.lean` | abc4763037f62cfa19fa8dc5ed961ba40ddf890c1954c4deab383de4f52310c6 | 8 | Anytime | `check_statements_anytime.py` |
| `statements/AnytimeDrift_Statements.lean` | b43a61d272388331db6f83355d45cf68c29d5a6fb2ed3c05c8e19d8a4005bfa3 | 3 | AnytimeDrift | `check_statements_anytime_drift.py` |
| `statements/MapA_Statements.lean` | 57ab22c131f1cc1201aa7b78e8f072ae3343db30c7ac2000b5cc2bae11433501 | 34 | MapA | `check_statements_map.py` |
| `statements/MapB_Statements.lean` | bbe2fd3d47b5f9e126e47140541ce1903448d7460fa31f762fdd92908eb8e7ab | 10 | MapB | `check_statements_map.py` |
| `statements/MapC_Statements.lean` | fe0fae298d71ef8fa14c466e4412d897f02a4b72853e48d682c3d3b3aaeeeb10 | 2 | MapC | `check_statements_map.py` |
| `statements/Map46_Statements.lean` | a2c3ce12f22dc51742df14c3d4a5f9ed154de3ba061c265bb66929c62a446bda | 16 | Map46 | `check_statements_map46.py` |
| `statements/Map52_Statements.lean` | dc4c76fa51e3e61eab338e66e3da20cbec67df979e3191c7b0074bb71cf008b0 | 26 | Map52 | `check_statements_map52.py` |
| `statements/P50Cap_Statements.lean` | 9b445f7a23e0d2137e5c03a4cf1225dccab76b0d964f42f2aa78695f98bd55d2 | 9 | P50Cap | `check_statements_p50cap.py` |
| `statements/MapCert_Statements.lean` | db57322d04c7e3711b590ef46d5ab895cbf90a4c1d556b0b25e13014746d992d | 21 | MapCert | `check_statements_mapcert.py` (every one of its 98 declarations, the 21 theorems with them, word for word in MapCert.lean) |
| `statements/Prop22Bound_Statements.lean` | 1a3c5744099ad11224831813b7dc90423cee4527d929effa3691c56b0aa460e0 | 3 | Prop22Bound | `check_statements_anytime_drift.py` (the folder's `check_statements.py`, the same script byte for byte) |
| `statements/Mix51_Statements.lean` | 9a519065d8e407c093aabc87adff0653b85d67d1933dd20f5dfc9ae15dba6b6a | 6 | Mix51 | `check_statements_anytime_drift.py` (the folder's `check_statements.py`, the same script byte for byte) |
| `statements/limits/Statements.lean` | 3a55367831a9f612f0d1deb2e7f749169c8623d98e89d71ac4122530ad0d4970 | 18 | Limits | text check against `statements/limits/Audit.lean` (`scripts/run_statement_checks.py`), and that file elaborated |
| `statements/limits/Audit.lean` | 03c361b7b85e9bb65d4b206cf54546c35eb77cc8682d47dddd62f4173e16c0ec | 18 | Limits | elaborated in step 6, with no `sorry` |
| `statements/core/Statements.lean` | 186b4c967dfabb9528894a15f6317f16e02f22b94e802eb231a9b6ef5099bcec | 78 | EnforceableCore.Proofs | `extract.py check` |
| `statements/core/HoldStatements.lean` | 26cedfe9c55fc39c79b815a17775e4c1727b974f2e79e3ffdb581a5940185d70 | 24 | EnforceableCore.Hold | `hold_extract.py` |
| `statements/core/WorkCapStatements.lean` | 50a53ad8e5568e7fccd6bfb92503c4c9a425564c78eb56b9f76a3a85b7e98b3b | 27 | WorkCap.Proofs | `workcap_extract.py check` (the work cap's `extract.py`, renamed) |

N5 and Arms have no statements file of their own: N5's statements are those of Corollary 4.2 in its source folder's
audit, and Arms's is Corollary 54.1; both are in the concordance and in the axiom audit. Nor have MapCertCommon and
the thirteen files of `StakedResponsibility/MapCertData/`: they were generated from the decision map's certificate
files by `scripts/provenance/gen_mapcert_data.py` (sha256 bf3ddb9814ab08a046a177332d099e91306831e4474681b1a27ea10f0e61cd7e), which asserts that each certificate's model is the
one its theorem names. That script is here as provenance only: it reads the map's `results/maps/`, which is not in
this package, and `verify.sh` does not run it. The theorems of the data files that Paper II cites, the lines of
Table 7's cells and the example at the central point, are in the concordance; every theorem of the data files is
in the axiom audit, and each check of a certificate is a `decide +kernel` proof that the build and the kernel replay
check.

The scripts of `scripts/original_checks/` are those the milestones were checked with, unchanged. The ten of M1 to
M8 are the previous release's (with the redaction that release describes). The others are the source folders'
scripts, byte for byte, sha256: `check_new_statements.py` d55489467c4f9652…, `check_statements_N4.py`
1d7f17a0a7b546f4…, `check_statements_N6.py` 7d4b8ab88628fac5…, `check_statements_anytime.py` ccd192f22434d91c…,
`check_statements_map.py` cee716a1c9e5d4f6…, `check_statements_map46.py` 199dd63e9b4ea5c5…,
`check_statements_map52.py` 7783d8f6c436322f…, `check_statements_p50cap.py` b9abde71e476e6ed…, the core's
`extract.py` b27ce15dcffc0dfc… and `hold_extract.py` 8b2504f5986c1a00…, and the work cap's `extract.py`, here
`workcap_extract.py`, cd28275aad4dbb59…; AnytimeDrift's `audit/check_statements.py`, here
`check_statements_anytime_drift.py`, 3ac1b6973f66b841…, and MapCert's `tools/check_statements_match.py`, here
`check_statements_mapcert.py`, 5b9cc159c444e612…; the folders of Prop22Bound and Mix51 checked their statements with
a `check_statements.py` byte for byte that of AnytimeDrift, so `check_statements_anytime_drift.py` checks them here
too. Each reads its files under the names it was written for: the
scripts of N1 to P50Cap read `statements/<file>` and `StakedResponsibility/<module>` under the package's root, and
those of N6, AnytimeDrift (with Prop22Bound and Mix51) and MapCert are given the two paths; the three of the core read their files from the
directory they are run in, which `scripts/run_statement_checks.py` makes for each, a temporary directory of links to
this package's files. `check_statements_N6.py` and `check_statements_anytime_drift.py` exit 0 whatever they find,
so their verdicts are read from their last lines, `ALL_SAME` and `statements: 3  sorry in proofs: 0  overall: PASS`
(for Mix51, `statements: 6  sorry in proofs: 0  overall: PASS`);
that of `check_statements_mapcert.py` is its exit status and its last line, `98 declarations, 0 not found`.

## Concordance

`concordance.csv` has the previous release's columns: `paper`, `place` (the section and result, with the sentence
quoted where the previous release quoted one), `declaration`, `module`, `module_line`, `statements_file`,
`statements_line`, `tag`, `claim` and `record` (the paragraph of Paper II's Computational record that names the
check). It has 788 rows:

- the previous release's 421 rows, with six places brought to the papers' current text (four of Paper I, §2.6, and
  two of Paper III, §3.4, whose quoted sentences have changed), and the claim of `I5.stake_unbounded` changed for
  `tv ≤ 1`; every line number was recomputed and is unchanged;
- 283 new rows, one for each theorem of the added statements files (278) and for the theorems of N5 (4) and Arms
  (1), with the place in Paper II: Corollary 8.1 and Propositions 34 to 36 (N1, N2); the bound with rates that
  change by round and Corollaries 4.1 to 4.3 (N3 to N6, Anytime); Lemma 45 and Propositions 46 to 53 and the
  certificates (MapA to Map52, P50Cap); Propositions 16, 17 and 54 and Corollary 54.1 (Limits, Arms); and
  Propositions 37 to 44 (EnforceableCore, WorkCap), each core statement with its label, (C1a) and so on, which the
  draft of the core uses for Propositions 37 to 44. A `claim` is the theorem's docstring, shortened where long.
  N5's docstrings still number Corollary 4.2 as "Corollary 4.1(c)", its number when it was proved; its rows say so;
- 75 rows for the two results added last, with the record's paragraph each is named in: the 3 theorems of
  `statements/AnytimeDrift_Statements.lean` (Corollary 4.3(iv), in the forms of (a) and (b), and its comparison with
  (i)); the 21 theorems of `statements/MapCert_Statements.lean` ("The certificates of Table 7 in Lean": the rates,
  the law of kinds and signals, the evaluation of a policy, the recursion and the least Lagrangian, Map52's three
  lemmas on certificates as MapCert repeats them, the checks that bound V_S and V_R, and the two rules for a box);
  and 51 theorems of the data files, which have no statements file: the 43 lines of Table 7's cells (a gain from
  ρ_c = 0, and no gain beyond m down from ρ_c = 1, for each cell that has them) and the 8 theorems of the example at
  the central point (both bounds of both classes, the gain and its bracket, at H = 3 and at H = 4). The three
  theorems of MapCert without a docstring have a short description as their `claim`. The other theorems of the data
  files (the checks of the certificates and the boxes) are not cited one by one and have no row;
- 9 rows for the two results of 4 December, one for each theorem of their statements files, with the record's
  paragraph each is named in: the 3 theorems of `statements/Prop22Bound_Statements.lean` (§9, "Proposition 22 as a
  bound": the step, the closed form and Corollaries 4.1 to 4.3; record "Propositions 18 to 22") and the 6 of
  `statements/Mix51_Statements.lean` (§10, "Mixing actions" after Proposition 51: the step, the mean, the floor
  between the actions' floors and never below the best, the averaged rates and κ > 0; record "Lemma 45 and
  Propositions 47 to 49, 51 and 53 in Lean"). The `claim` of `removal_entry_bound` is its docstring shortened.

Every declaration of the concordance is audited in step 7 with its module imported. The previous release's
`CONCORDANCE.md`, a reading copy of its 421 rows, is not carried over; the CSV is the concordance of this release.

## What is not in this release

- mathlib itself; `lake-manifest.json` pins its revision.
- The superseded version of `StakedResponsibility.I` and its statements file (above).
- `Probes.lean` of the N5 folder, which imports `SRPopulationTargets`, an outside package that is not part of this
  release, and the outside package itself; the figures the record attributes to it are not checked here.
- The decision map's certificate files (`results/maps/`), from which the data files of MapCert were generated, and
  the map's own checker; `scripts/provenance/gen_mapcert_data.py` is here as provenance only.
- The milestones' reviews, blind reads and logs of record, which Paper II's record names with their hashes.

## What is checked, and what is not

Paper II's Computational record says, for each result, what the Lean statements check and in what sense, and lists
under "Not checked" what they do not: the passage from general records to finite ones, figures not named as
checked, and whether a real system is such a process, among others. This package checks the Lean files; it adds
no claim to the record's.

## Repository, archive, license and citation

- Repository: {REPO_URL} (to be added by the author)
- Release tag of the version the papers cite: to be added by the author
- Archive: Zenodo, https://doi.org/10.5281/zenodo.24769068 (the version the papers cite; this release's record is to
  be added by the author)
- Copyright 2026 Thibault Reichelt. Licensed under the Apache License 2.0: `LICENSE`, the license's text, unchanged
  (SPDX `Apache-2.0`, also in `lakefile.toml`), and `NOTICE`, the copyright notice.
- How to cite: `CITATION.cff`. Its version and date of release are to be set by the author at the release.
