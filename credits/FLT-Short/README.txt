FLT Short  /  The rational jet and dyadic averaging, 18 December 2026

This archive contains two alternative proofs of Mathlib's FermatLastTheorem.
Tuned uses the ordinary prime number theorem for neutral substitution. Its
auxiliary-prime estimate follows from a choice of dyadic scale and elementary
estimates. Slim keeps the previous prime estimates and is shorter. Both use a
single rational jet. The two editions share many sources and make changes to
some of the same namespaces. Compile them separately. Do not import both roots.

In a fresh directory, with elan, git, and Python 3.9+ installed, run

    python3 verify.py --sources
    lake update
    lake exe cache get
    lake env python3 verify.py --root Tuned
    lake env python3 verify.py --root Slim

The first command verifies hashes only. Each final command builds that root's
transitive imports, checks the statement against Mathlib, exports its graph
and replays the reachable declarations in an empty Lean environment. Allow
several hours and ample space for Mathlib. Original local checks reused
compiled unchanged imports. See records/ for those replays.

Start with lean/Tuned.lean, FromOrdinary.lean and TunedRoute.lean.
Ordinary.lean states the sole prime limit required by this reduction. Supply
deduces it from OpenAI's quantitative theorem, via Desmooth.lean. Thus the
complete proof still includes analytic number theory. The change of scale
and its integration with the selection proof are in Dyadic, Factorial,
Average, History, Window and ChoiceSelect.

Attribution
-----------
OpenAI's openai/math supplies the central spectral inequality, tensor prices,
the analytic and geometric estimates, and the original descent of prices. This
project adapts parts of that argument, specializes the comparison, and supplies
the Fermat application and an independent fifth-power descent. The project is
coordinated by Bartosz Naskręcki. See ORIGINS.json for the module-by-module
record, original source hashes and changes. The Apache 2.0 license and source
notices for OpenAI's work are included. See manifest.json for exact dependency
pins, file digests, the proof target and its build order. The upstream trees are

https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474
https://nasqret.github.io/flt-short/seminar.html#p=fermat
