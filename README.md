# Packing colorings of integer distance graphs

**18 colors for all sufficiently large coprime odd pairs, 26 for opposite parity.** This repository gives explicit upper bounds and a finite construction for infinite graphs. It does not determine the exact packing chromatic number or the best possible thresholds.

[中文说明](CHINESE.md) · [Proof and declaration map](PROOF.md) · [History and priority review](PRIORITY.md) · [Kernel log](verification.log)

Write $D(k,t)$ for the graph on the integers with edges at absolute differences $k$ and $t$. In a packing coloring, distinct vertices assigned color $c$ must be at graph distance strictly greater than $c$. The packing chromatic number $\chi_\rho$ is the least palette size that works.

## Results

Take positive coprime integers $k,t$, conventionally $k<t$. The Lean statements even allow either order. Bounds in overlapping rows may be combined by using the smallest applicable one.

| Conditions | Upper bound on $\chi_\rho(D(k,t))$ | Lean proof |
|---|---:|---|
| Both odd, $t\ge 291$ | 19 | [odd_odd](Results.lean) |
| Both odd, $t\ge 527$ | **18** | [odd18](Main.lean) |
| $t$ odd, $t\ge 284$, $t\equiv\pm 5k\pmod{12}$ | **18** | [congruent18](Congruences.lean) |
| $k$ odd, $t$ even, $t\ge 364$ | **26** | [odd_even](Results.lean) |
| $k$ even, $t$ odd, $t\ge 413$ | **26** | [even_odd](Results.lean) |

The even cutoffs in the Lean hypotheses for odd $t$ and the odd cutoff for even $t$ simply precede the first permitted integer. The proof of [scale](Graph.lean) transports every upper bound to $(dk,dt)$ for positive integer $d$.

For $D(1,t)$ these give 19 for odd $t\ge291$, 18 for odd $t\ge527$, 18 already when $t\ge284$ and $t\bmod 12$ is 5 or 7, and 26 for even $t\ge364$. See `unit_odd`, `unit_odd18`, `unit18`, and `unit_even`.

## What changed

[Togni, 2010, §5](https://arxiv.org/pdf/1011.0971v1#page=13) asked for better bounds or simpler methods for $D(1,t)$. [Ekstein, Holub and Lidický, Theorem 2](https://arxiv.org/pdf/1105.5652#page=3) improved the large-parameter bounds to 35 and 56. For general coprime pairs, [Ekstein, Holub and Togni, Theorems 1, 3 and 4](https://arxiv.org/pdf/1302.0721#page=3) obtained 30 and 56.

We use a shared boundary of 24 columns. A finite strip may change both width and vertical alignment while preserving this boundary. Concatenation adds the two changes. Modular tables and a repeatable strip cover unbounded widths. One exceptional strip suffices to change parity, even though its largest color exceeds the overlap. [The proof](PROOF.md) explains the extra condition that makes this safe. [Coverage.lean](Coverage.lean) gives a necessary and sufficient residue criterion for eventual coverage with a fixed boundary and a repeatable zero-shift strip.

The square grid pattern is due to [Soukal and Holub, Fig. 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1n17/pdf/#page=2). The research note is AI-assisted and has not been peer reviewed. The literature search found no matching general bounds within its scope. It cannot establish global priority.

## Reproduce

Use **Lean 4.36.0** with the bundled `leanchecker` on PATH, and Python 3.10 or later. Only Lean's distribution and the Python standard library are used. The toolchain is pinned in [lean-toolchain](lean-toolchain). Run from a fresh checkout with the toolchain already available.

```sh
python -X utf8 verify.py
```

The script sets `LEAN_PATH` to a new temporary directory, compiles the 31 mathematical modules and [Audit.lean](Audit.lean) with warnings as errors, checks the public theorem inventory and allowed axiom set, then invokes `leanchecker --fresh -v Main` to replay the mathematical dependency closure from an empty kernel environment. This is another execution of Lean's kernel, not an independent proof assistant. No library cache, computer search, SAT solver or native decision oracle is needed.

[verification.log](verification.log) records the compiler build, source hashes with normalized line endings, actual commands, statement types, axiom reports and exit codes. The temporary directory is displayed as `<build>`. All numerical certificates are part of the Lean sources and checked by `decide +kernel`.
