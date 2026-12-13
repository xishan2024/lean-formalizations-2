# Vienna 32.K and 32.M

Yu-Xuan Zhang

Lean 4.35.0. Mathlib and transitive dependencies are pinned in the manifest.
Run `lake build` from the project directory. Run
`lake env lean Axioms.lean` for the theorem dependencies.

| Problem | Challenge | Proof |
| --- | --- | --- |
| 32.K | `Challenge.lean` | `Solution.lean` |
| 32.M | `Challenge32M.lean` | `Solution32M.lean` |

**32.K.** The explicit 93-incidence qutrit game has quantum value one.
The exact winning probability with `k` independent binary PR boxes is
`1 - 1/(93 * 2^k)`. The upper bound includes arbitrary private seed laws.
The projective quantum strategy is also proved.

**32.M.** The explicit nonsignalling behavior has CHSH value strictly
above two. The finite rational certificate gives a matching
nonsignalling extension by Eve's labels. The matrix comparison and its
collision bound hold for any number of independent copies. At any
positive-probability public record of a finite causal local replay, a
deterministic Eve guess has probability at least the square of Alice
and Bob's agreement probability at that record. The model allows
independent finite private seeds, adaptive query order, local stopping
with unused ports padded, and ordered public messages. It does not
model a global scheduler that proves termination or exhaustiveness for
every unrestricted protocol. The final averaging and total-variation
bounds are also available as separate lemmas.

The existing 32.K challenge file has its intentional placeholders; the
joint proof target `Vienna32KM` imports the solutions, not that module.

