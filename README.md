# Vienna 32.K and 32.M

Yu-Xuan Zhang

## 32.K · Exact PR-box cost of a qutrit Bell game

The game samples one of 93 incidences uniformly. The projective strategy
on a maximally entangled pair of qutrits wins with probability one.
For every $k \ge 0$, the optimal score with at most $k$ independent binary
PR boxes is

$$1 - \frac{1}{93\,2^k}.$$

In particular, two boxes give $371/372$. The players can query the boxes
adaptively in different local orders. For shared or private randomness,
the seed-conditioned score must be measurable. Its integrability follows
from the deterministic bounds.

## 32.M · Bell nonlocality does not imply distillable secret key

The behavior has CHSH value $2+1/1500000$. Its fixed nonsignalling
extension assigns Eve one of eight deterministic strategies or a ninth
flag. The certificate is checked in integer arithmetic and lifted to real
positive semidefinite matrices for every finite number of independent copies.

In a finite public conversation each party can use private randomness,
choose fresh ports and settings adaptively, and leave ports unused.
Each public bit selects a subtree. The path to a leaf determines the
transcript. Summing over all leaves preserves Eve's product label law
and gives total probability one.

For every record of positive probability, Eve can guess Alice's key with
probability at least the square of the agreement probability. Conditioning
on any set of successful records of positive total probability gives

$$(1-\varepsilon)^2 \le P_{\mathrm{guess}}(K_A\mid Z^n,T,\mathrm{pass})
\le |K|^{-1}+\delta.$$

Here $\varepsilon$ is the disagreement probability and $\delta$ is the
total variation distance from a uniform key independent of Eve's labels
and the transcript. For $|K|\ge 2$ the two errors cannot both tend to zero.

## Lean formalization

| Problem | Statement | Solution |
| --- | --- | --- |
| 32.K | [Challenge](Challenge.lean) | [Solution](Solution.lean) |
| 32.M | [Challenge32M](Challenge32M.lean) | [Solution32M](Solution32M.lean) |

Lean 4.35.0 and the dependencies in `lake-manifest.json` are pinned.
Run the following commands from the project directory.

```sh
lake build
lake env lean Axioms.lean
```

`Vienna32KM` imports both solutions. `ComparatorChallenge.lean` states
the three Palomar targets independently. The placeholders in the challenge
files are excluded from the proof target.
