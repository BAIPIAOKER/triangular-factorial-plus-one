# When is a factorial plus one triangular?

A Lean 4 proof of [Santi Spadaro’s question on MathOverflow](https://mathoverflow.net/questions/450771/a-variant-of-brocards-problem).
For natural numbers $n$ and $k$,

$$
n!+1=\frac{k(k+1)}{2} \quad\Longleftrightarrow\quad n=k=2.
$$

Thus the only value is $2!+1=3$. The theorem includes zero among the natural numbers.

**[Read the Lean proof](lean/Triangular.lean)** · [Proof outline](PROOF.md) · [Verification record](verification/README.md)

```lean
theorem classification (n k : ℕ) :
    n.factorial + 1 = k * (k + 1) / 2 ↔ n = 2 ∧ k = 2
```

The entry point proves both `Triangular.classification` and the value statement
`Triangular.solution`. The statements are written directly in Lean. No contest
or problem database is needed to build them.

## Reproduce the proof

Use Linux, Git, Python 3.10 or newer and [elan](https://github.com/leanprover/elan).
The repository pins Lean 4.33.1 and [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
The initial cache download requires several gigabytes.

```bash
git clone https://github.com/BAIPIAOKER/triangular-factorial-plus-one.git
cd triangular-factorial-plus-one
lake exe cache get
lake env python3 scripts/verify.py
```

The [build script](scripts/verify.py) compiles the local modules in dependency order.
It writes build products, logs and source hashes under `.verify/`. Reduce parallelism
with `JOBS=2 lake env python3 scripts/verify.py` on a machine with limited memory.
The final audit should report just `propext`, `Classical.choice` and `Quot.sound`
for each theorem. The ordering of these axioms can vary.

## What is included

| File | Role |
| --- | --- |
| [Triangular.lean](lean/Triangular.lean) | Combines the two ranges and identifies the unique pair. |
| [Finite90000.lean](lean/Triangular/Finite90000.lean) | Proves all cases below 90,000 using modular certificates. |
| [Bridge.lean](lean/Triangular/Bridge.lean) | Converts a putative large solution into a product of consecutive integers. |
| [ChebBounds.lean](lean/Triangular/ChebBounds.lean) | Gives explicit bounds for the logarithm of the least common multiple. |
| [ShortOrientation.lean](lean/Triangular/ShortOrientation.lean) | Derives the spectral height bounds in both directions. |
| [ShortTail.lean](lean/Triangular/ShortTail.lean) and [Infinite90000.lean](lean/Triangular/Infinite90000.lean) | Show that the factorial growth contradicts these bounds for every remaining index. |

## Provenance

This formalization was developed with substantial AI assistance using OpenAI Codex.
It is an independent project. It makes no priority claim and does not claim review
or acceptance by [Left to Solve](https://lefttosolve.com/p/mo-450771).

The large-index argument builds on [OpenAI’s mathematical library](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean)
and [Florent Tariolle’s formalization](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b).
It uses compatibility work from [FLT Short](https://nasqret.github.io/flt-short/sources.html),
coordinated by Bartosz Naskręcki. See [NOTICE](NOTICE) for source versions,
modifications and licenses.
