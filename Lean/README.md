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

## Building

Toolchain: see `lean-toolchain`; Mathlib is pinned in `lakefile.toml`.

```
lake exe cache get   # download prebuilt Mathlib (recommended)
lake build
```
