# Lean formalization: involutivity of spin Ruijsenaars–Schneider Hamiltonians

Lean 4 / Mathlib proofs accompanying the thesis. No `sorry`; the main theorems depend only on
the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

- `SpinRS/Involutivity.lean` — rational case (thesis, Chapter 4): the Hamiltonians
  `H[n] = Tr L^n` built from the GKLO representation of the necklace-quiver Coulomb branch
  Poisson commute (`SpinRS.GKLO.H_involutive`). Includes the one-site bracket (`oneSite`) and the
  monodromy bracket (`totalL_bracket`).
- `SpinRS/Elliptic.lean` — elliptic case (Arutyunov–Hardi Letter): the classical `r`-matrices
  derived from the order-`ħ` parts of the `R`-matrices (S6)–(S8), the classical one-site and
  monodromy brackets (`oneSite`, `totalL_bracket`), and `{Tr L(z)^m, Tr L(w)^n} = 0`
  (`SpinRS.EllGKLO.trace_involutive`). Assumes an abstract odd `θ` with logarithmic derivative
  `E1`, the chain rule on linear forms, and the coinciding-argument Fay identity.
- `SpinRS/Trigonometric.lean` — trigonometric / `K`-theoretic case (thesis, Chapter 4): the
  `r`-matrices of eq. `hypMat` and the identity `r + r̄₂₁ - r̄ - r̲ = 0` (`rT_identity`), the
  one-site bracket of eq. `Lops` (`oneSite`), the monodromy bracket (`totalL_bracket`), and
  `{H[m], H[n]} = 0` (`SpinRS.TrigGKLO.H_involutive`), for the GKLO representation of the
  `K`-theoretic Coulomb branch written in the square roots `q_i^α = (Q_i^α)^{1/2}`.

## Building

Toolchain: see `lean-toolchain`; Mathlib is pinned in `lakefile.toml`.

```
lake exe cache get   # download prebuilt Mathlib (recommended)
lake build
```
