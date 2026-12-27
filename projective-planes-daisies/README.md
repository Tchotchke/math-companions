# Projective planes, partite links and generalized daisies — Exact Arithmetic Checks

Standalone exact-arithmetic verification companion for *Projective planes, partite links and generalized daisies* (Matthew Teschke, December 2026).

## Requirements

Python 3.8 or later (standard library only; zero floating-point arithmetic, zero external dependencies).

## Reproduction

```sh
./verify.sh
```

This runs `python3 -I -B -W error verify.py`, which:
1. Audits all divisions in its own AST to ensure exact `Fraction` / integer arithmetic throughout.
2. Verifies the quantitative stability constants, variance cancellation, signed mean, and residuals $R_D, R_p$ for Theorem A ($t \ge 32$).
3. Verifies the pruning/restoration envelopes, survival tests, 7,200 canonical and 131,072 raw six-vertex implication cover assignments, $\mathbb{E}[X]/\mu_A \ge 0.4158157378125$, $0.166419 > 0.089 > 7329/83000$, and prime-power sharpness tail for Theorem B.
4. Verifies the symbolic pairing identity and `(F)`, the four-set identity on all 1,042 labeled 3-graphs ($3 \le n \le 5$), the link identities `(I)` and transfer `(T)` on all 1,099 labeled graphs ($1 \le n \le 5$, $q \in \{2,3,4\}$), a perturbed 21-vertex Fano complement blow-up, 9 cyclic-deletion sharpness examples ($q,b \in \{2,3,5\}$) for Corollary 3, Bruck–Ryser arithmetic at $q = 6, 33$, and explicit $\mathrm{PG}(2,q)$ constructions for $q \in \{2,3,5,7\}$.
5. Verifies the intermediate bounds, universal $r \ge 4$ crossover at $t = 18$, and Table 5 roundings for Theorem D.

These checks verify the exact arithmetic and finite case enumerations in the paper; they do not formally verify the probabilistic or limiting arguments.
