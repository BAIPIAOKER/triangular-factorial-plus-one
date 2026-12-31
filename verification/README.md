# Verification record

This is a local source build on Linux (x86-64), 31 December 2026 UTC.
Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
All nine Lake dependencies matched the revisions in [lake-manifest.json](../lake-manifest.json).
The build used their precompiled artifacts and an empty local output directory.

```bash
JOBS=8 lake env python3 -B scripts/verify.py
```

The command compiled all 817 local modules needed by
[Triangular.lean](../lean/Triangular.lean), including the finite certificate and
the large-index estimate. The final file printed the following dependencies.

```text
'Triangular.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Triangular.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[compiled.json](compiled.json) maps Lean module names to the SHA-256 digests
of the exact source files compiled in this run. To check them after following
the [build instructions](../README.md), run this from the repository root.

```bash
cmp .verify/compiled.json verification/compiled.json
```

A matching file checks source identity. The Lean build itself checks the proofs.
This record does not represent an external review or a contest submission.
