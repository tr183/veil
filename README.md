# veil

Lean 4 proofs for a paper in preparation. No module has been released here yet.

A module is added only after it builds with no `sorry`, after its statements were written first and read by a
separate reviewer, after an axiom audit from a separate file that admits only `propext`, `Classical.choice` and
`Quot.sound`, after a `leanchecker` replay, and with a negative control that must fail. The toolchain is Lean 4.36.0
with mathlib v4.36.0 (fc4f59e).

DOI: [10.5281/zenodo.24815194](https://doi.org/10.5281/zenodo.24815194)

## The archive

Until 4 December 2026 this repository was named `staked`. Everything it held then, the Lean formalization cited by
*Staked Responsibility* I–III (63 modules in four libraries), is kept byte for byte in
[`archive/staked_2026-12-04/`](archive/staked_2026-12-04/), and the tag `staked-release-2026-12-04` marks the commit
at which it stood (`bab05fa`). That package has its own README, `SHA256SUMS` and `scripts/verify.sh`, and its own
DOI, 10.5281/zenodo.24769068. To verify it, check out the tag, or copy the folder and run its script from there.

## License

Apache License 2.0 (see `LICENSE` and `NOTICE`).
