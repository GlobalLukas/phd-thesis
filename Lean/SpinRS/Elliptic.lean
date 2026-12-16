/-
Involutivity of the transfer matrices `Tr L(z)^n` of the elliptic spin Ruijsenaars–Schneider
model with dynamical inhomogeneities, obtained from the (classical) elliptic Coulomb branch of the
necklace quiver (Arutyunov–Hardi, "Elliptic spin RS integrable models from 5d N=1 gauge
theories"). Fully proved; no `sorry`. Builds on `SpinRS.Involutivity` (rational case).

Assumptions (structure `EllGKLO`): an abstract odd function `θ` with logarithmic derivative `E1`,
the chain rule `{θ(x), y} = θ(x) E1(x) {x, y}` on linear forms in the `φ`'s, and the
coinciding-argument Fay identity
  `Φ(z,x)Φ(z,y) = Φ(z,x+y)(E1 z + E1 x + E1 y - E1(z+x+y))`,  `Φ(z,u) = θ(z+u)/(θ z θ u)`,
on linear forms with non-vanishing `θ`'s; plus genericity (`θ ≠ 0` on the relevant linear forms).

Structure:
* §1  `{Tr M^m, Tr N^n} = 0` for an `r`-matrix bracket of two matrices (`br_trace_pow_eq_zero₂`),
  and the expansion of the bracket of two ordered products (`brMat2_seg₂`).
* §2  Classical `r`-matrices `r(s,t)`, `r̲(u)`, `ρ̄(s)` (order-`ħ` parts of the Letter's
  (S6)–(S8)), the classical twist identity `r(s,t) - r̲(s-t) + ρ̄₂₁(t) - ρ̄(s) = 0`
  (`rE_identity`), and entry formulas.
* §3  Elliptic GKLO data, the one-site bracket (`oneSite`, classical limit of the Letter's (14)),
  the monodromy bracket (`totalL_bracket`, classical limit of (15)), and the main theorem
  `trace_involutive`.
-/
import SpinRS.Involutivity

open Matrix
open scoped Kronecker

namespace SpinRS

/-! ## §1 Abstract part for two different matrices -/

namespace Biderivation

variable {A : Type*} [CommRing A] (B : Biderivation A) {n : Type*} [Fintype n] [DecidableEq n]

lemma br_trace_pow₂ (M N : Matrix n n A) (m k : ℕ) :
    B.br (trace (M ^ (m + 1))) (trace (N ^ (k + 1))) =
      ((m : A) + 1) * ((k : A) + 1) * trace (((M ^ m) ⊗ₖ (N ^ k)) * B.brMat2 M N) := by
  have h1 := (B.left (trace (N ^ (k + 1)))).trace_pow_succ M m
  change B.br _ _ = _ at h1
  have h2 : ∀ i j, B.br (M i j) (trace (N ^ (k + 1))) =
      ((k : A) + 1) * trace (N ^ k * (B.right (M i j)).mat N) :=
    fun i j => (B.right (M i j)).trace_pow_succ N k
  have htr : ∀ (L : Matrix n n A) (p : ℕ) (X : Matrix n n A),
      trace (L ^ p * X) = ∑ i, ∑ j, (L ^ p) i j * X j i := by
    intro L p X; rfl
  rw [h1, htr]
  simp only [LeibnizMap.mat, map_apply, left]
  simp only [h2, htr, LeibnizMap.mat, map_apply, right]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, brMat2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Abstract involutivity for two matrices.** If
`{M₁,N₂} = a M₁N₂ - M₁N₂ d + M₁ c N₂ - N₂ b M₁` with `a - d + c - b = 0`, then
`{Tr M^(m+1), Tr N^(k+1)} = 0`. -/
theorem br_trace_pow_eq_zero₂ (M N : Matrix n n A) (a d c b : Matrix (n × n) (n × n) A)
    (hL : B.brMat2 M N = a * (M ⊗ₖ N) - (M ⊗ₖ N) * d
      + (M ⊗ₖ (1 : Matrix n n A)) * c * ((1 : Matrix n n A) ⊗ₖ N)
      - ((1 : Matrix n n A) ⊗ₖ N) * b * (M ⊗ₖ (1 : Matrix n n A)))
    (hr : a - d + c - b = 0) (m k : ℕ) :
    B.br (trace (M ^ (m + 1))) (trace (N ^ (k + 1))) = 0 := by
  rw [B.br_trace_pow₂, hL]
  set X := (M ^ m) ⊗ₖ (N ^ k)
  set Y := (M ^ (m + 1)) ⊗ₖ (N ^ (k + 1))
  have e1 : (M ⊗ₖ N) * X = Y := by simp only [X, Y, ← mul_kronecker_mul, ← pow_succ']
  have e1' : X * (M ⊗ₖ N) = Y := by simp only [X, Y, ← mul_kronecker_mul, ← pow_succ]
  have e2 : (1 ⊗ₖ N) * X * (M ⊗ₖ 1) = Y := by
    simp only [X, Y, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← pow_succ, ← pow_succ']
  have e3 : (M ⊗ₖ 1) * X * (1 ⊗ₖ N) = Y := by
    simp only [X, Y, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← pow_succ, ← pow_succ']
  have t1 : trace (X * (a * (M ⊗ₖ N))) = trace (Y * a) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, e1]
  have t2 : trace (X * ((M ⊗ₖ N) * d)) = trace (Y * d) := by rw [← Matrix.mul_assoc, e1']
  have t3 : trace (X * ((M ⊗ₖ 1) * c * (1 ⊗ₖ N))) = trace (Y * c) := by
    rw [show X * ((M ⊗ₖ 1) * c * (1 ⊗ₖ N)) = (X * ((M ⊗ₖ 1) * c)) * (1 ⊗ₖ N) by
      simp only [Matrix.mul_assoc], trace_mul_comm, ← e2]
    simp only [Matrix.mul_assoc]
  have t4 : trace (X * ((1 ⊗ₖ N) * b * (M ⊗ₖ 1))) = trace (Y * b) := by
    rw [show X * ((1 ⊗ₖ N) * b * (M ⊗ₖ 1)) = (X * ((1 ⊗ₖ N) * b)) * (M ⊗ₖ 1) by
      simp only [Matrix.mul_assoc], trace_mul_comm, ← e3]
    simp only [Matrix.mul_assoc]
  have : trace (X * (a * (M ⊗ₖ N) - (M ⊗ₖ N) * d + (M ⊗ₖ 1) * c * (1 ⊗ₖ N)
      - (1 ⊗ₖ N) * b * (M ⊗ₖ 1))) = trace (Y * (a - d + c - b)) := by
    simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, t1, t2, t3, t4]
  rw [this, hr, Matrix.mul_zero, trace_zero, mul_zero]

/-- Expansion of the bracket of two different ordered products. -/
lemma brMat2_seg₂ (f g : ℕ → Matrix n n A) (m : ℕ) :
    B.brMat2 (seg f 0 m) (seg g 0 m) = ∑ α ∈ Finset.range m, ∑ β ∈ Finset.range m,
      (seg f 0 α ⊗ₖ seg g 0 β) * B.brMat2 (f α) (g β) *
        (seg f (α + 1) (m - α - 1) ⊗ₖ seg g (β + 1) (m - β - 1)) := by
  rw [B.brMat2_seg_left]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [B.brMat2_seg_right, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Biderivation

/-! ## §2 Classical elliptic `r`-matrices

Classical limits (order `ħ`) of the `R`-matrices of the Letter, Supplement (S6)–(S8):
`R = 1 + ħ r`, `R̄ = 1 + ħ ρ̄`, `R̲ = 1 + ħ r̲`, written entrywise. Here `θ` is the odd theta
function, `E1 = θ'/θ` and `Φ(z,u) = θ(z+u)/(θ(z)θ(u))`. -/

section EllR

variable {K : Type*} [Field K] {N : ℕ} (θ E1 : K → K)

/-- Kronecker function `Φ(z,u) = θ(z+u)/(θ(z)θ(u))`. -/
def PhiF (z u : K) : K := θ (z + u) / (θ z * θ u)

/-- `r(s,t) = Σ_{i≠j}(E₁(x_ij)-E₁(t-s)) e_ii⊗e_jj + Σ_{i≠j} Φ(t-s,x_ij) e_ij⊗e_ji
  - Σ_{i≠j} Φ(-s,x_ij) e_ij⊗e_jj + Σ_{i≠j} Φ(-t,x_ij) e_jj⊗e_ij + (E₁(s)-E₁(t)) Σ_i e_ii⊗e_ii`. -/
def rE (x : Fin N → K) (s t : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  if p.1 = p.2 then (if q.1 = p.1 then (if q.2 = p.1 then E1 s - E1 t else 0) else 0)
  else (if q.1 = p.1 then (if q.2 = p.2 then E1 (x p.1 - x p.2) - E1 (t - s) else 0) else 0)
    + (if q.1 = p.2 then (if q.2 = p.1 then PhiF θ (t - s) (x p.1 - x p.2) else 0) else 0)
    - (if q.1 = p.2 then (if q.2 = p.2 then PhiF θ (-s) (x p.1 - x p.2) else 0) else 0)
    + (if q.1 = p.1 then (if q.2 = p.1 then PhiF θ (-t) (x p.2 - x p.1) else 0) else 0)

/-- `r̲(u) = Σ_{i≠j}(E₁(y_ji)+E₁(u)) e_ii⊗e_jj - Σ_{i≠j} Φ(u,y_ji) e_ij⊗e_ji`. -/
def rlE (y : Fin N → K) (u : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  if p.1 = p.2 then 0
  else (if q.1 = p.1 then (if q.2 = p.2 then E1 (y p.2 - y p.1) + E1 u else 0) else 0)
    - (if q.1 = p.2 then (if q.2 = p.1 then PhiF θ u (y p.2 - y p.1) else 0) else 0)

/-- `ρ̄(s) = Σ_{i≠j} E₁(x_ij) e_ii⊗e_jj + E₁(s) Σ_i e_ii⊗e_ii - Σ_{i≠j} Φ(-s,x_ij) e_ij⊗e_jj`. -/
def rbE (x : Fin N → K) (s : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  if p.1 = p.2 then (if q.1 = p.1 then (if q.2 = p.1 then E1 s else 0) else 0)
  else (if q.1 = p.1 then (if q.2 = p.2 then E1 (x p.1 - x p.2) else 0) else 0)
    - (if q.1 = p.2 then (if q.2 = p.2 then PhiF θ (-s) (x p.1 - x p.2) else 0) else 0)

variable {θ E1}

lemma PhiF_neg (hθ : ∀ x, θ (-x) = -θ x) (a b : K) : PhiF θ (-a) (-b) = -PhiF θ a b := by
  unfold PhiF; rw [show -a + -b = -(a + b) by ring, hθ, hθ, hθ]; ring

/-- Classical limit of the twist relation: `r(s,t) - r̲(s-t) + ρ̄₂₁(t) - ρ̄(s) = 0`. -/
theorem rE_identity (hθ : ∀ x, θ (-x) = -θ x) (hE : ∀ x, E1 (-x) = -E1 x)
    (x : Fin N → K) (s t : K) :
    rE θ E1 x s t - rlE θ E1 x (s - t) + (rbE θ E1 x t).submatrix Prod.swap Prod.swap
      - rbE θ E1 x s = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.zero_apply, rE, rlE, rbE]
  have h1 : E1 (t - s) = -E1 (s - t) := by rw [← hE, neg_sub]
  have h2 : PhiF θ (t - s) (x i - x k) = -PhiF θ (s - t) (x k - x i) := by
    rw [← PhiF_neg hθ, neg_sub, neg_sub]
  by_cases hik : i = k
  · subst hik; split_ifs <;> first | ring1 | simp_all
  · have hki : ¬ k = i := Ne.symm hik
    simp only [hik, hki, if_false]
    rw [h1, h2]
    split_ifs <;> first | ring1 | (exfalso; subst_vars; contradiction)

section Entries

variable (θ E1) (x : Fin N → K) (A B : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) (s t u : K)

local macro "entry_simp" : tactic => `(tactic|
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, rE, rlE, rbE,
    Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.one_apply, mul_sub, sub_mul, add_mul,
    mul_add, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const_zero, ite_self])

lemma rE_mul_kron_apply : (rE θ E1 x s t * (A ⊗ₖ B)) (i, k) (j, l) =
    if i = k then (E1 s - E1 t) * A i j * B i l
    else (E1 (x i - x k) - E1 (t - s)) * A i j * B k l
      + PhiF θ (t - s) (x i - x k) * A k j * B i l
      - PhiF θ (-s) (x i - x k) * A k j * B k l
      + PhiF θ (-t) (x k - x i) * A i j * B i l := by
  entry_simp
  split_ifs <;> ring

lemma ite_zero_left' (c : Prop) [Decidable c] (a : K) :
    (if c then 0 else a) = a - if c then a else 0 := by split_ifs <;> ring

lemma kron_mul_rlE_apply : ((A ⊗ₖ B) * rlE θ E1 x u) (i, k) (j, l) =
    if j = l then 0
    else (E1 (x l - x j) + E1 u) * A i j * B k l - PhiF θ u (x j - x l) * A i l * B k j := by
  entry_simp
  simp only [ite_zero_left', Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_add_distrib]
  split_ifs <;> (try subst_vars) <;> first | ring1 | (simp_all; done) | (simp_all; ring)

lemma kron_one_mul_apply (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (q : Fin N × Fin N) :
    ((A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) * M) (i, k) q = ∑ p, A i p * M (p, k) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma mul_one_kron_apply (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (p : Fin N × Fin N) :
    (M * ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B)) p (j, l) = ∑ q, M p (j, q) * B q l := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma one_kron_mul_apply (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (q : Fin N × Fin N) :
    (((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B) * M) (i, k) q = ∑ p, B k p * M (i, p) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma mul_kron_one_apply (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (p : Fin N × Fin N) :
    (M * (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K))) p (j, l) = ∑ q, M p (q, l) * A q j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

lemma kron_rbE_kron_apply :
    ((A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) * (rbE θ E1 x t).submatrix Prod.swap Prod.swap *
      ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B)) (i, k) (j, l) =
    if k = j then E1 t * A i j * B j l
    else A i j * (E1 (x k - x j) * B k l - PhiF θ (-t) (x k - x j) * B j l) := by
  rw [mul_one_kron_apply]
  simp only [kron_one_mul_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, rbE, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_sub, sub_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
  split_ifs <;> (try subst_vars) <;> first | ring1 | simp_all

lemma kron_rbE_kron_apply' :
    (((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B) * rbE θ E1 x s * (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)))
      (i, k) (j, l) =
    if i = l then E1 s * B k l * A i j
    else B k l * (E1 (x i - x l) * A i j - PhiF θ (-s) (x i - x l) * A l j) := by
  rw [mul_kron_one_apply]
  simp only [one_kron_mul_apply, rbE, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_sub, sub_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_eq_single l (fun b _ hb => by split_ifs <;> simp_all) (by simp)]
  split_ifs <;> (try subst_vars) <;> first | ring1 | simp_all

end Entries

end EllR

/-! ## §3 The elliptic GKLO Poisson field -/

section EllGKLO

variable {K : Type*} [Field K]

/-- Linear forms: the additive subgroup generated by the `φ`'s and the central elements. -/
def linOf {N : ℕ} (B : Biderivation K) (φ : ℤ → Fin N → K) : AddSubgroup K :=
  AddSubgroup.closure (Set.range (fun p : ℤ × Fin N => φ p.1 p.2) ∪ {c | ∀ y, B.br c y = 0})

/-- Classical limit of the elliptic GKLO representation of the Coulomb branch of the necklace
quiver (Letter, eq. (2) and Supplement S4), in the variables `φ_i^α` and `Q_i^α`
(`u_i^{α-} ∝ Q_i^α`, classical limit of `e^{-ħ∂}`), with `{φ_i^α, Q_j^β} = δ_ij δ^{αβ} Q_j^β`.
`θ` is an odd function with logarithmic derivative `E1` (chain rule on linear forms), and we
assume the (coinciding-argument) Fay identity on linear forms. Genericity: `θ` does not vanish on
the bifundamental weights and on root differences. -/
structure EllGKLO (K : Type*) [Field K] (N ℓ : ℕ) where
  B : Biderivation K
  antisymm : ∀ x y, B.br x y = - B.br y x
  θ : K → K
  E1 : K → K
  θ_neg : ∀ x, θ (-x) = -θ x
  E1_neg : ∀ x, E1 (-x) = -E1 x
  φ : ℤ → Fin N → K
  Q : ℤ → Fin N → K
  m : ℤ → K
  φ_per : ∀ α i, φ (α + ℓ) i = φ α i
  Q_per : ∀ α i, Q (α + ℓ) i = Q α i
  m_per : ∀ α, m (α + ℓ) = m α
  m_central : ∀ α y, B.br (m α) y = 0
  br_φφ : ∀ α β i j, B.br (φ α i) (φ β j) = 0
  br_QQ : ∀ α β i j, B.br (Q α i) (Q β j) = 0
  br_φQ : ∀ α β i j, B.br (φ α i) (Q β j) =
    if i = j ∧ α ≡ β [ZMOD ℓ] then Q β j else 0
  chain : ∀ x ∈ linOf B φ, ∀ y, B.br (θ x) y = θ x * E1 x * B.br x y
  fay : ∀ z ∈ linOf B φ, ∀ x ∈ linOf B φ, ∀ y ∈ linOf B φ,
    θ z ≠ 0 → θ x ≠ 0 → θ y ≠ 0 → θ (x + y) ≠ 0 → θ (z + x + y) ≠ 0 →
    PhiF θ z x * PhiF θ z y = PhiF θ z (x + y) * (E1 z + E1 x + E1 y - E1 (z + x + y))
  θX_ne : ∀ α i j, θ (φ (α + 1) j - φ α i + m α) ≠ 0
  θφ_ne : ∀ α i k, i ≠ k → θ (φ α i - φ α k) ≠ 0

namespace EllGKLO

variable {N ℓ : ℕ} (G : EllGKLO K N ℓ)

/-- The Kronecker function of `G`. -/
abbrev Phi (z u : K) : K := PhiF G.θ z u
/-- Inhomogeneity `Δ^α = Σ_i (φ_i^α - φ_i^{α+1})`. -/
def Δ (α : ℤ) : K := ∑ i, (G.φ α i - G.φ (α + 1) i)
/-- `X^α_ij = φ_j^{α+1} - φ_i^α + m^α`. -/
def X (α : ℤ) (i j : Fin N) : K := G.φ (α + 1) j - G.φ α i + G.m α
/-- `φ`-dependent part of `u_j^{α+1,-}`. -/
def Gc (α : ℤ) (j : Fin N) : K :=
  (∏ k, G.θ (G.X α k j)) / ∏ k ∈ Finset.univ.erase j, G.θ (G.φ (α + 1) j - G.φ (α + 1) k)
/-- `φ`-dependent part of `L^α_ij(z)`. -/
def Fl (z : K) (α : ℤ) (i j : Fin N) : K := G.Phi (z + G.Δ α) (G.X α i j) * G.Gc α j
/-- One-site `L`-operator `L^α_ij(z) = Φ(z+Δ^α, φ_j^{α+1}-φ_i^α+m^α) u_j^{α+1,-}`. -/
def Lsite (z : K) (α : ℤ) : Matrix (Fin N) (Fin N) K := fun i j => G.Q (α + 1) j * G.Fl z α i j
/-- `L^α(z)` for `α : ℕ`. -/
abbrev Lnat (z : K) (α : ℕ) : Matrix (Fin N) (Fin N) K := G.Lsite z α
/-- Monodromy `L(z) = L^0(z) ⋯ L^{ℓ-1}(z)`. -/
def L (z : K) : Matrix (Fin N) (Fin N) K := seg (G.Lnat z) 0 ℓ

/-! ### Linear forms -/

abbrev lin : AddSubgroup K := linOf G.B G.φ

lemma φ_lin (γ : ℤ) (m : Fin N) : G.φ γ m ∈ G.lin :=
  AddSubgroup.subset_closure (Or.inl ⟨(γ, m), rfl⟩)

lemma central_lin {c : K} (hc : ∀ y, G.B.br c y = 0) : c ∈ G.lin :=
  AddSubgroup.subset_closure (Or.inr hc)

lemma m_lin (α : ℤ) : G.m α ∈ G.lin := G.central_lin (G.m_central α)

lemma Δ_lin (α : ℤ) : G.Δ α ∈ G.lin :=
  AddSubgroup.sum_mem _ fun i _ => sub_mem (G.φ_lin _ _) (G.φ_lin _ _)

lemma X_lin (α : ℤ) (i j : Fin N) : G.X α i j ∈ G.lin :=
  add_mem (sub_mem (G.φ_lin _ _) (G.φ_lin _ _)) (G.m_lin α)

lemma br_central_right {c : K} (hc : ∀ y, G.B.br c y = 0) (x : K) : G.B.br x c = 0 := by
  rw [G.antisymm, hc, neg_zero]

lemma lin_comm {x y : K} (hx : x ∈ G.lin) (hy : y ∈ G.lin) : G.B.br x y = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨γ, m⟩, rfl⟩ | hc
    · induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        rcases hy with ⟨⟨δ, n⟩, rfl⟩ | hc
        · exact G.br_φφ _ _ _ _
        · exact G.br_central_right hc _
      | zero => exact (G.B.right _).map_zero
      | add y y' _ _ h h' => rw [G.B.add_right, h, h', add_zero]
      | neg y _ h =>
        have := (G.B.right (G.φ γ m)).map_neg y
        change G.B.br _ (-y) = -G.B.br _ y at this
        rw [this, h, neg_zero]
    · exact hc y
  | zero => exact G.B.br_zero_left _
  | add x x' _ _ h h' => rw [G.B.add_left, h, h', add_zero]
  | neg x _ h =>
    have := (G.B.left y).map_neg x
    change G.B.br (-x) y = -G.B.br x y at this
    rw [this, h, neg_zero]

/-! ### Functions of the linear forms Poisson commute -/

/-- The subfield generated by the linear forms and their `θ`-values. -/
def Θ : Subfield K := Subfield.closure ((G.θ '' (G.lin : Set K)) ∪ (G.lin : Set K))

lemma θ_mem {x : K} (hx : x ∈ G.lin) : G.θ x ∈ G.Θ :=
  Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩)

lemma lin_mem {x : K} (hx : x ∈ G.lin) : x ∈ G.Θ := Subfield.subset_closure (Or.inr hx)

/-- `{x | {x, y} = 0}` is a subfield. -/
def annL (y : K) : Subfield K where
  carrier := {x | G.B.br x y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [G.B.leibniz_left, ha, hb]; ring
  one_mem' := G.B.br_one_left y
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [G.B.add_left, ha, hb, add_zero]
  zero_mem' := G.B.br_zero_left y
  neg_mem' {a} ha := by
    have h := (G.B.left y).map_neg a
    change G.B.br (-a) y = -G.B.br a y at h
    change G.B.br (-a) y = 0
    rw [h, show G.B.br a y = 0 from ha, neg_zero]
  inv_mem' a ha := by
    have h := (G.B.left y).map_inv a
    change G.B.br a⁻¹ y = -(a⁻¹ * a⁻¹) * G.B.br a y at h
    change G.B.br a⁻¹ y = 0
    rw [h, show G.B.br a y = 0 from ha, mul_zero]

/-- `{y | {x, y} = 0}` is a subfield. -/
def annR (x : K) : Subfield K where
  carrier := {y | G.B.br x y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [G.B.leibniz_right, ha, hb]; ring
  one_mem' := (G.B.right x).map_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *; rw [G.B.add_right, ha, hb, add_zero]
  zero_mem' := (G.B.right x).map_zero
  neg_mem' {a} ha := by
    have h := (G.B.right x).map_neg a
    change G.B.br x (-a) = -G.B.br x a at h
    change G.B.br x (-a) = 0
    rw [h, show G.B.br x a = 0 from ha, neg_zero]
  inv_mem' a ha := by
    have h := (G.B.right x).map_inv a
    change G.B.br x a⁻¹ = -(a⁻¹ * a⁻¹) * G.B.br x a at h
    change G.B.br x a⁻¹ = 0
    rw [h, show G.B.br x a = 0 from ha, mul_zero]

lemma br_gen {a b : K} (ha : a ∈ (G.θ '' (G.lin : Set K)) ∪ (G.lin : Set K))
    (hb : b ∈ (G.θ '' (G.lin : Set K)) ∪ (G.lin : Set K)) : G.B.br a b = 0 := by
  have hθl : ∀ x ∈ G.lin, ∀ y ∈ G.lin, G.B.br (G.θ x) y = 0 := fun x hx y hy => by
    rw [G.chain x hx, G.lin_comm hx hy, mul_zero]
  rcases ha with ⟨x, hx, rfl⟩ | hx <;> rcases hb with ⟨y, hy, rfl⟩ | hy
  · rw [G.chain x hx, G.antisymm, hθl y hy x hx, neg_zero, mul_zero]
  · exact hθl x hx b hy
  · rw [G.antisymm, hθl y hy a hx, neg_zero]
  · exact G.lin_comm hx hy

lemma br_Θ {F F' : K} (hF : F ∈ G.Θ) (hF' : F' ∈ G.Θ) : G.B.br F F' = 0 := by
  have h1 : ∀ a ∈ (G.θ '' (G.lin : Set K)) ∪ (G.lin : Set K), G.B.br a F' = 0 := by
    intro a ha
    have : G.Θ ≤ G.annR a := Subfield.closure_le.mpr fun b hb => G.br_gen ha hb
    exact this hF'
  have : G.Θ ≤ G.annL F' := Subfield.closure_le.mpr fun a ha => h1 a ha
  exact this hF

lemma Fl_mem (z : K) (hz : ∀ y, G.B.br z y = 0) (α : ℤ) (i j : Fin N) : G.Fl z α i j ∈ G.Θ := by
  have hs : z + G.Δ α ∈ G.lin := add_mem (G.central_lin hz) (G.Δ_lin α)
  unfold Fl Phi PhiF Gc
  refine mul_mem (div_mem (G.θ_mem (add_mem hs (G.X_lin _ _ _)))
    (mul_mem (G.θ_mem hs) (G.θ_mem (G.X_lin _ _ _))))
    (div_mem (prod_mem fun k _ => G.θ_mem (G.X_lin _ _ _))
      (prod_mem fun k _ => G.θ_mem (sub_mem (G.φ_lin _ _) (G.φ_lin _ _))))

end EllGKLO

end EllGKLO

namespace LeibnizMap

variable {K : Type*} [Field K] (D : LeibnizMap K)

lemma map_div' (N Dn a b : K) (hDn : Dn ≠ 0) (hN : D.toFun N = N * a)
    (hD : D.toFun Dn = Dn * b) : D.toFun (N / Dn) = N / Dn * (a - b) := by
  rw [div_eq_mul_inv, D.leibniz, D.map_inv, hN, hD]
  field_simp
  ring

end LeibnizMap

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : EllGKLO K N ℓ)

/-! ### Logarithmic derivatives -/

/-- `{φ_m^γ, Q_l^{β'}} = Q_l^{β'} e_{β',l}(γ,m)`. -/
def e (_G : EllGKLO K N ℓ) (β' : ℤ) (l : Fin N) (γ : ℤ) (m : Fin N) : K :=
  if m = l ∧ γ ≡ β' [ZMOD ℓ] then 1 else 0

/-- Logarithmic derivative of `Fl z α i j` along `{·, Q_l^{β'}}`. -/
def sF (z : K) (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) : K :=
  G.E1 (z + G.Δ α + G.X α i j) * (∑ i', (G.e β' l α i' - G.e β' l (α + 1) i')
      + (G.e β' l (α + 1) j - G.e β' l α i))
  + ∑ k, G.E1 (G.X α k j) * (G.e β' l (α + 1) j - G.e β' l α k)
  - G.E1 (z + G.Δ α) * ∑ i', (G.e β' l α i' - G.e β' l (α + 1) i')
  - G.E1 (G.X α i j) * (G.e β' l (α + 1) j - G.e β' l α i)
  - ∑ k ∈ Finset.univ.erase j,
      G.E1 (G.φ (α + 1) j - G.φ (α + 1) k) * (G.e β' l (α + 1) j - G.e β' l (α + 1) k)

lemma prod_θ_deriv (D : LeibnizMap K) (c : K) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f d : ι → K) (hf : ∀ k ∈ s, f k ∈ G.lin) (hθ : ∀ k ∈ s, G.θ (f k) ≠ 0)
    (hD : ∀ x ∈ G.lin, D.toFun (G.θ x) = G.θ x * G.E1 x * D.toFun x)
    (hd : ∀ k ∈ s, D.toFun (f k) = c * d k) :
    D.toFun (∏ k ∈ s, G.θ (f k)) = (∏ k ∈ s, G.θ (f k)) * (c * ∑ k ∈ s, G.E1 (f k) * d k) := by
  rw [D.map_prod s (fun k => G.θ (f k)) hθ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hD _ (hf k hk), hd k hk]
  have := hθ k hk
  field_simp

lemma br_Fl_Q (z : K) (hz : ∀ y, G.B.br z y = 0) (hzs : ∀ α, G.θ (z + G.Δ α) ≠ 0)
    (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) :
    G.B.br (G.Fl z α i j) (G.Q β' l) = G.Q β' l * G.Fl z α i j * G.sF z α i j β' l := by
  set D := G.B.left (G.Q β' l) with hDdef
  set q := G.Q β' l
  have hDφ : ∀ γ m, D.toFun (G.φ γ m) = q * G.e β' l γ m := by
    intro γ m; change G.B.br _ _ = _; rw [G.br_φQ]; unfold e; split_ifs <;> simp [q]
  have hDc : ∀ c : K, (∀ y, G.B.br c y = 0) → D.toFun c = 0 := fun c hc => hc _
  have hDθ : ∀ x ∈ G.lin, D.toFun (G.θ x) = G.θ x * G.E1 x * D.toFun x :=
    fun x hx => G.chain x hx _
  have hDΔ : ∀ γ, D.toFun (G.Δ γ) = q * ∑ i', (G.e β' l γ i' - G.e β' l (γ + 1) i') := by
    intro γ; unfold Δ; rw [D.map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by rw [D.map_sub, hDφ, hDφ]; ring
  have hDX : ∀ k, D.toFun (G.X α k j) = q * (G.e β' l (α + 1) j - G.e β' l α k) := by
    intro k; unfold X; rw [D.map_add, D.map_sub, hDφ, hDφ, hDc _ (G.m_central α)]; ring
  have hDs : D.toFun (z + G.Δ α) = q * ∑ i', (G.e β' l α i' - G.e β' l (α + 1) i') := by
    rw [D.map_add, hDc z hz, hDΔ, zero_add]
  have hDsX : D.toFun (z + G.Δ α + G.X α i j) =
      q * (∑ i', (G.e β' l α i' - G.e β' l (α + 1) i') + (G.e β' l (α + 1) j - G.e β' l α i)) := by
    rw [D.map_add, hDs, hDX]; ring
  have hs : z + G.Δ α ∈ G.lin := add_mem (G.central_lin hz) (G.Δ_lin α)
  have hsX : z + G.Δ α + G.X α i j ∈ G.lin := add_mem hs (G.X_lin _ _ _)
  have hθs := hzs α
  have hθX : G.θ (G.X α i j) ≠ 0 := G.θX_ne α i j
  have hR : ∏ k ∈ Finset.univ.erase j, G.θ (G.φ (α + 1) j - G.φ (α + 1) k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk =>
      G.θφ_ne _ _ _ (Finset.ne_of_mem_erase hk).symm
  have hP := G.prod_θ_deriv D q Finset.univ (fun k => G.X α k j)
    (fun k => G.e β' l (α + 1) j - G.e β' l α k) (fun k _ => G.X_lin _ _ _)
    (fun k _ => G.θX_ne _ _ _) hDθ (fun k _ => hDX k)
  have hP' := G.prod_θ_deriv D q (Finset.univ.erase j)
    (fun k => G.φ (α + 1) j - G.φ (α + 1) k)
    (fun k => G.e β' l (α + 1) j - G.e β' l (α + 1) k)
    (fun k _ => sub_mem (G.φ_lin _ _) (G.φ_lin _ _))
    (fun k hk => G.θφ_ne _ _ _ (Finset.ne_of_mem_erase hk).symm) hDθ
    (fun k _ => by rw [D.map_sub, hDφ, hDφ]; ring)
  change D.toFun (G.Fl z α i j) = _
  have hFl : G.Fl z α i j = (G.θ (z + G.Δ α + G.X α i j) * ∏ k, G.θ (G.X α k j)) /
      (G.θ (z + G.Δ α) * G.θ (G.X α i j) *
        ∏ k ∈ Finset.univ.erase j, G.θ (G.φ (α + 1) j - G.φ (α + 1) k)) := by
    unfold Fl Phi PhiF Gc; rw [div_mul_div_comm]
  rw [hFl, D.map_div' _ _
    (q * (G.E1 (z + G.Δ α + G.X α i j) * (∑ i', (G.e β' l α i' - G.e β' l (α + 1) i')
      + (G.e β' l (α + 1) j - G.e β' l α i))
      + ∑ k, G.E1 (G.X α k j) * (G.e β' l (α + 1) j - G.e β' l α k)))
    (q * (G.E1 (z + G.Δ α) * ∑ i', (G.e β' l α i' - G.e β' l (α + 1) i')
      + G.E1 (G.X α i j) * (G.e β' l (α + 1) j - G.e β' l α i)
      + ∑ k ∈ Finset.univ.erase j,
          G.E1 (G.φ (α + 1) j - G.φ (α + 1) k) * (G.e β' l (α + 1) j - G.e β' l (α + 1) k)))
    (mul_ne_zero (mul_ne_zero hθs hθX) hR) ?_ ?_]
  · rw [← hFl]; unfold sF; ring
  · rw [D.leibniz, hP, hDθ _ hsX, hDsX]; ring
  · rw [D.leibniz, D.leibniz, hP', hDθ _ hs, hDθ _ (G.X_lin _ _ _), hDs, hDX]; ring

/-- **Bracket of one-site entries.** -/
lemma br_Lsite (z w : K) (hz : ∀ y, G.B.br z y = 0) (hw : ∀ y, G.B.br w y = 0)
    (hzs : ∀ α, G.θ (z + G.Δ α) ≠ 0) (hws : ∀ α, G.θ (w + G.Δ α) ≠ 0)
    (α β : ℤ) (i j k l : Fin N) :
    G.B.br (G.Lsite z α i j) (G.Lsite w β k l) =
      G.Lsite z α i j * G.Lsite w β k l *
        (G.sF z α i j (β + 1) l - G.sF w β k l (α + 1) j) := by
  simp only [Lsite]
  rw [G.B.leibniz_left, G.B.leibniz_right, G.B.leibniz_right,
    G.br_Θ (G.Fl_mem z hz α i j) (G.Fl_mem w hw β k l), G.br_QQ,
    G.antisymm (G.Q (α + 1) j) (G.Fl w β k l), G.br_Fl_Q z hz hzs, G.br_Fl_Q w hw hws]
  ring

end EllGKLO

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : EllGKLO K N ℓ)

/-! ### Reduction of the logarithmic derivatives -/

lemma sum_e (β' γ : ℤ) (l : Fin N) :
    ∑ i, G.e β' l γ i = if γ ≡ β' [ZMOD ℓ] then 1 else 0 := by
  unfold e; by_cases h : γ ≡ β' [ZMOD ℓ] <;> simp [h]

lemma sum_mul_e (E : K) (β' γ : ℤ) (l : Fin N) (f : Fin N → K) :
    ∑ k, f k * (E - G.e β' l γ k) = E * ∑ k, f k - if γ ≡ β' [ZMOD ℓ] then f l else 0 := by
  have h0 : ∀ k, f k * (E - G.e β' l γ k) = E * f k - f k * G.e β' l γ k := fun k => by ring
  simp only [h0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e; by_cases h : γ ≡ β' [ZMOD ℓ] <;> simp [h]

lemma sum_mul_e_erase (E : K) (β' γ : ℤ) (l j : Fin N) (f : Fin N → K) :
    ∑ k ∈ Finset.univ.erase j, f k * (E - G.e β' l γ k) =
      E * ∑ k ∈ Finset.univ.erase j, f k - if l ≠ j ∧ γ ≡ β' [ZMOD ℓ] then f l else 0 := by
  have h0 : ∀ k, f k * (E - G.e β' l γ k) = E * f k - f k * G.e β' l γ k := fun k => by ring
  simp only [h0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e
  by_cases h : γ ≡ β' [ZMOD ℓ] <;> by_cases hl : l = j <;> simp [h, hl, Finset.mem_erase]

/-- The three contributions to `sF - sF` (same node, `β = α + 1`, `α = β + 1`). -/
def part1 (z w : K) (α β : ℤ) (i j k l : Fin N) : K :=
  if j = l then G.E1 (z + G.Δ α) - G.E1 (G.X α i j) - G.E1 (w + G.Δ β) + G.E1 (G.X β k l)
  else -G.E1 (z + G.Δ α + G.X α i j) + G.E1 (z + G.Δ α)
    + G.E1 (G.φ (α + 1) j - G.φ (α + 1) l) + G.E1 (w + G.Δ β + G.X β k l)
    - G.E1 (w + G.Δ β) - G.E1 (G.φ (β + 1) l - G.φ (β + 1) j)

def part2 (w : K) (β : ℤ) (j k l : Fin N) : K :=
  (if k = j then -G.E1 (G.X β k l) else -G.E1 (w + G.Δ β + G.X β k l))
    + G.E1 (w + G.Δ β) + G.E1 (G.X β j l)

def part3 (z : K) (α : ℤ) (i j l : Fin N) : K :=
  (if i = l then G.E1 (G.X α i j) else G.E1 (z + G.Δ α + G.X α i j))
    - G.E1 (z + G.Δ α) - G.E1 (G.X α l j)

lemma sF_sub_sF {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) (z w : K) (i j k l : Fin N) :
    G.sF z α i j ((β : ℤ) + 1) l - G.sF w β k l ((α : ℤ) + 1) j =
      (if α = β then G.part1 z w α β i j k l else 0)
      + (if β = (α + 1) % ℓ then G.part2 w β j k l else 0)
      + (if α = (β + 1) % ℓ then G.part3 z α i j l else 0) := by
  unfold sF
  simp only [Finset.sum_sub_distrib, G.sum_e, G.sum_mul_e, G.sum_mul_e_erase]
  unfold e
  have c1 := GKLO.modEq_succ_iff (ℓ := ℓ) hα hβ
  have c1' : ((β : ℤ) + 1 ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ α = β :=
    (GKLO.modEq_succ_iff (ℓ := ℓ) hβ hα).trans eq_comm
  have c2' : ((β : ℤ) ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ β = (α + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (GKLO.modEq_iff_mod hα hβ)
  have c3 : ((α : ℤ) ≡ (β : ℤ) + 1 [ZMOD ℓ]) ↔ α = (β + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (GKLO.modEq_iff_mod hβ hα)
  simp only [c1, c1', c2', c3]
  unfold part1 part2 part3
  rcases eq_or_ne α β with rfl | hab
  · by_cases hjl : j = l
    · subst hjl
      simp only [and_self, and_true, true_and, ite_true, ne_eq, not_true_eq_false, and_false,
        ite_false, ite_and]
      split_ifs <;> ring1
    · have hlj : l ≠ j := Ne.symm hjl
      simp only [hjl, hlj, and_true, true_and, ite_true, ite_false, false_and, ne_eq,
        not_false_eq_true, ite_and]
      split_ifs <;> ring1
  · simp only [ite_and, if_neg hab, ite_self]
    split_ifs <;> ring1

end EllGKLO

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : EllGKLO K N ℓ)

/-! ### Consequences of the Fay identity -/

lemma Phi_comm (a b : K) : G.Phi a b = G.Phi b a := by
  unfold Phi PhiF; rw [add_comm, mul_comm]

lemma Phi_neg' (a b : K) : G.Phi (-a) b = -G.Phi a (-b) := by
  have := PhiF_neg G.θ_neg a (-b); rw [neg_neg] at this; exact this

lemma θ_neg_ne {x : K} (h : G.θ x ≠ 0) : G.θ (-x) ≠ 0 := by
  rw [G.θ_neg]; exact neg_ne_zero.mpr h

/-- Degenerate Fay identity: `Φ(-s,c)Φ(s,a+c) = Φ(s,a)(E₁(s+a)-E₁(s)+E₁(c)-E₁(a+c))`. -/
lemma DF1 {s a c : K} (hs : s ∈ G.lin) (ha : a ∈ G.lin) (hc : c ∈ G.lin)
    (h1 : G.θ s ≠ 0) (h2 : G.θ a ≠ 0) (h3 : G.θ c ≠ 0) (h4 : G.θ (a + c) ≠ 0)
    (h5 : G.θ (s + a) ≠ 0) :
    G.Phi (-s) c * G.Phi s (a + c) =
      G.Phi s a * (G.E1 (s + a) - G.E1 s + G.E1 c - G.E1 (a + c)) := by
  have hf := G.fay s hs (a + c) (add_mem ha hc) (-c) (neg_mem hc) h1 h4 (G.θ_neg_ne h3)
    (by rw [show a + c + -c = a by ring]; exact h2)
    (by rw [show s + (a + c) + -c = s + a by ring]; exact h5)
  rw [show a + c + -c = a by ring, show s + (a + c) + -c = s + a by ring, G.E1_neg] at hf
  rw [G.Phi_neg']
  linear_combination -hf

/-- Three-term identity (one Fay identity):
`Φ(u,c)Φ(s,a+c)Φ(t,a) = Φ(s,a)Φ(t,a+c)(E₁(u)+E₁(s+a)-E₁(t+a+c)+E₁(c))`, `u = t-s`. -/
lemma L3 {s t a c : K} (hs : s ∈ G.lin) (ht : t ∈ G.lin) (ha : a ∈ G.lin) (hc : c ∈ G.lin)
    (h1 : G.θ s ≠ 0) (h2 : G.θ t ≠ 0) (h3 : G.θ a ≠ 0) (h4 : G.θ c ≠ 0) (h5 : G.θ (a + c) ≠ 0)
    (h6 : G.θ (t - s) ≠ 0) (h7 : G.θ (s + a) ≠ 0) (h8 : G.θ (t + a) ≠ 0)
    (h9 : G.θ (t + a + c) ≠ 0) :
    G.Phi (t - s) c * G.Phi s (a + c) * G.Phi t a =
      G.Phi s a * G.Phi t (a + c) * (G.E1 (t - s) + G.E1 (s + a) - G.E1 (t + a + c) + G.E1 c) := by
  have hf := G.fay c hc (t - s) (sub_mem ht hs) (s + a) (add_mem hs ha) h4 h6 h7
    (by rw [show t - s + (s + a) = t + a by ring]; exact h8)
    (by rw [show c + (t - s) + (s + a) = t + a + c by ring]; exact h9)
  rw [show t - s + (s + a) = t + a by ring, show c + (t - s) + (s + a) = t + a + c by ring] at hf
  have hstar : G.Phi s (a + c) * G.Phi t a * G.Phi c (t + a) =
      G.Phi c (s + a) * G.Phi s a * G.Phi t (a + c) := by
    unfold Phi PhiF
    rw [show s + (a + c) = s + a + c by ring, show c + (t + a) = t + a + c by ring,
      show c + (s + a) = s + a + c by ring, show t + (a + c) = t + a + c by ring]
    field_simp
  have hP : G.Phi c (t + a) ≠ 0 := by
    unfold Phi PhiF; rw [show c + (t + a) = t + a + c by ring]
    exact div_ne_zero h9 (mul_ne_zero h4 h8)
  apply mul_right_cancel₀ hP
  rw [G.Phi_comm (t - s) c]
  linear_combination G.Phi c (t - s) * hstar + G.Phi s a * G.Phi t (a + c) * hf

/-- Four-index identity (four Fay identities):
`Φ(u,c)Φ(s,a+c)Φ(t,a+d) - Φ(u,d)Φ(s,a+d)Φ(t,a+c) = Φ(s,a)Φ(t,a+c+d)(E₁c-E₁d-E₁(a+c)+E₁(a+d))`. -/
lemma L2 {s t a c d : K} (hs : s ∈ G.lin) (ht : t ∈ G.lin) (ha : a ∈ G.lin) (hc : c ∈ G.lin)
    (hd : d ∈ G.lin)
    (h1 : G.θ s ≠ 0) (h2 : G.θ t ≠ 0) (h3 : G.θ a ≠ 0) (h4 : G.θ c ≠ 0) (h4' : G.θ d ≠ 0)
    (h5 : G.θ (a + c) ≠ 0) (h5' : G.θ (a + d) ≠ 0) (h5'' : G.θ (a + c + d) ≠ 0)
    (h6 : G.θ (t - s) ≠ 0) (h7 : G.θ (s + a) ≠ 0) (h8 : G.θ (t + a) ≠ 0)
    (h9 : G.θ (t + a + c) ≠ 0) (h9' : G.θ (t + a + d) ≠ 0) (h10 : G.θ (t + a + c + d) ≠ 0) :
    G.Phi (t - s) c * G.Phi s (a + c) * G.Phi t (a + d)
      - G.Phi (t - s) d * G.Phi s (a + d) * G.Phi t (a + c) =
      G.Phi s a * G.Phi t (a + c + d) * (G.E1 c - G.E1 d - G.E1 (a + c) + G.E1 (a + d)) := by
  have hc' := G.fay c hc (t - s) (sub_mem ht hs) (s + a) (add_mem hs ha) h4 h6 h7
    (by rw [show t - s + (s + a) = t + a by ring]; exact h8)
    (by rw [show c + (t - s) + (s + a) = t + a + c by ring]; exact h9)
  rw [show t - s + (s + a) = t + a by ring, show c + (t - s) + (s + a) = t + a + c by ring] at hc'
  have hd' := G.fay d hd (t - s) (sub_mem ht hs) (s + a) (add_mem hs ha) h4' h6 h7
    (by rw [show t - s + (s + a) = t + a by ring]; exact h8)
    (by rw [show d + (t - s) + (s + a) = t + a + d by ring]; exact h9')
  rw [show t - s + (s + a) = t + a by ring, show d + (t - s) + (s + a) = t + a + d by ring] at hd'
  have hγ := G.fay c hc (t + a + d) (add_mem (add_mem ht ha) hd) (-d) (neg_mem hd) h4 h9'
    (G.θ_neg_ne h4') (by rw [show t + a + d + -d = t + a by ring]; exact h8)
    (by rw [show c + (t + a + d) + -d = t + a + c by ring]; exact h9)
  rw [show t + a + d + -d = t + a by ring, show c + (t + a + d) + -d = t + a + c by ring,
    G.E1_neg] at hγ
  have hδ := G.fay c hc (a + d) (add_mem ha hd) (-d) (neg_mem hd) h4 h5' (G.θ_neg_ne h4')
    (by rw [show a + d + -d = a by ring]; exact h3)
    (by rw [show c + (a + d) + -d = a + c by ring]; exact h5)
  rw [show a + d + -d = a by ring, show c + (a + d) + -d = a + c by ring, G.E1_neg] at hδ
  have hA1 : G.Phi s (a + c) * G.Phi t (a + d) * G.Phi c a * G.Phi c (t + a + d) =
      G.Phi s a * G.Phi t (a + c + d) * G.Phi c (s + a) * G.Phi c (a + d) := by
    unfold Phi PhiF
    rw [show s + (a + c) = s + a + c by ring, show c + (t + a + d) = t + a + c + d by ring,
      show c + (s + a) = s + a + c by ring, show t + (a + d) = t + a + d by ring,
      show t + (a + c + d) = t + a + c + d by ring, show c + (a + d) = a + c + d by ring,
      show c + a = a + c by ring]
    field_simp
  have hA2 : G.Phi s (a + d) * G.Phi t (a + c) * G.Phi d a * G.Phi d (t + a + c) =
      G.Phi s a * G.Phi t (a + c + d) * G.Phi d (s + a) * G.Phi d (a + c) := by
    unfold Phi PhiF
    rw [show s + (a + d) = s + a + d by ring, show d + (t + a + c) = t + a + c + d by ring,
      show d + (s + a) = s + a + d by ring, show t + (a + c) = t + a + c by ring,
      show t + (a + c + d) = t + a + c + d by ring, show d + (a + c) = a + c + d by ring,
      show d + a = a + d by ring]
    field_simp
  have hA3 : G.Phi c (t + a) * G.Phi c (a + d) * G.Phi d a * G.Phi d (t + a + c) =
      G.Phi d (t + a) * G.Phi d (a + c) * G.Phi c a * G.Phi c (t + a + d) := by
    unfold Phi PhiF
    rw [show c + (t + a) = t + a + c by ring, show c + (a + d) = a + c + d by ring,
      show d + a = a + d by ring, show d + (t + a + c) = t + a + c + d by ring,
      show d + (t + a) = t + a + d by ring, show d + (a + c) = a + c + d by ring,
      show c + a = a + c by ring, show c + (t + a + d) = t + a + c + d by ring]
    field_simp
  have hW : G.Phi c a * G.Phi c (t + a + d) * G.Phi d a * G.Phi d (t + a + c) ≠ 0 := by
    unfold Phi PhiF
    rw [show c + a = a + c by ring, show c + (t + a + d) = t + a + c + d by ring,
      show d + a = a + d by ring, show d + (t + a + c) = t + a + c + d by ring]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact div_ne_zero (by assumption) (mul_ne_zero (by assumption) (by assumption))
  apply mul_right_cancel₀ hW
  rw [G.Phi_comm (t - s) c, G.Phi_comm (t - s) d]
  linear_combination
    (G.Phi c (t - s) * G.Phi d a * G.Phi d (t + a + c)) * hA1
    - (G.Phi d (t - s) * G.Phi c a * G.Phi c (t + a + d)) * hA2
    + (G.Phi s a * G.Phi t (a + c + d) * G.Phi c (a + d) * G.Phi d a * G.Phi d (t + a + c)) * hc'
    - (G.Phi s a * G.Phi t (a + c + d) * G.Phi d (a + c) * G.Phi c a * G.Phi c (t + a + d)) * hd'
    + (G.Phi s a * G.Phi t (a + c + d) * (G.E1 d + G.E1 (t - s) + G.E1 (s + a)
        - G.E1 (t + a + d))) * hA3
    - (G.Phi s a * G.Phi t (a + c + d) * G.Phi c (a + d) * G.Phi d a * G.Phi d (t + a + c)) * hγ
    + (G.Phi s a * G.Phi t (a + c + d) * G.Phi c (t + a + d) * G.Phi d a * G.Phi d (t + a + c)) * hδ

end EllGKLO

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : EllGKLO K N ℓ)

/-- Genericity of the spectral parameters `z, w`. -/
structure Gen (z w : K) : Prop where
  hz : ∀ y, G.B.br z y = 0
  hw : ∀ y, G.B.br w y = 0
  zs : ∀ α, G.θ (z + G.Δ α) ≠ 0
  ws : ∀ α, G.θ (w + G.Δ α) ≠ 0
  zX : ∀ α i j, G.θ (z + G.Δ α + G.X α i j) ≠ 0
  wX : ∀ α i j, G.θ (w + G.Δ α + G.X α i j) ≠ 0
  zw : G.θ (w - z) ≠ 0

variable {G}

lemma Lsite_eq (z : K) (α : ℤ) (p q : Fin N) :
    G.Lsite z α p q = G.Q (α + 1) q * G.Gc α q * G.Phi (z + G.Δ α) (G.X α p q) := by
  simp only [Lsite, Fl]; ring

/-! ### The three entry identities -/

lemma I1 {z w : K} (H : G.Gen z w) (α : ℤ) (i j k l : Fin N) :
    G.Lsite z α i j * G.Lsite w α k l * G.part1 z w α α i j k l =
      (if i = k then (G.E1 (z + G.Δ α) - G.E1 (w + G.Δ α)) * G.Lsite z α i j * G.Lsite w α i l
      else (G.E1 (G.φ α i - G.φ α k) - G.E1 ((w + G.Δ α) - (z + G.Δ α)))
          * G.Lsite z α i j * G.Lsite w α k l
        + PhiF G.θ ((w + G.Δ α) - (z + G.Δ α)) (G.φ α i - G.φ α k)
          * G.Lsite z α k j * G.Lsite w α i l
        - PhiF G.θ (-(z + G.Δ α)) (G.φ α i - G.φ α k) * G.Lsite z α k j * G.Lsite w α k l
        + PhiF G.θ (-(w + G.Δ α)) (G.φ α k - G.φ α i) * G.Lsite z α i j * G.Lsite w α i l)
      - (if j = l then 0
        else (G.E1 (G.φ (α + 1) l - G.φ (α + 1) j) + G.E1 (z - w))
            * G.Lsite z α i j * G.Lsite w α k l
          - PhiF G.θ (z - w) (G.φ (α + 1) j - G.φ (α + 1) l) * G.Lsite z α i l
            * G.Lsite w α k j) := by
  have hs : z + G.Δ α ∈ G.lin := add_mem (G.central_lin H.hz) (G.Δ_lin α)
  have ht : w + G.Δ α ∈ G.lin := add_mem (G.central_lin H.hw) (G.Δ_lin α)
  have ha : G.X α i j ∈ G.lin := G.X_lin _ _ _
  have hc : G.φ α i - G.φ α k ∈ G.lin := sub_mem (G.φ_lin _ _) (G.φ_lin _ _)
  have hd : G.φ (α + 1) l - G.φ (α + 1) j ∈ G.lin := sub_mem (G.φ_lin _ _) (G.φ_lin _ _)
  have hXkj : G.X α k j = G.X α i j + (G.φ α i - G.φ α k) := by unfold X; ring
  have hXil : G.X α i l = G.X α i j + (G.φ (α + 1) l - G.φ (α + 1) j) := by unfold X; ring
  have hXkl : G.X α k l = G.X α i j + (G.φ α i - G.φ α k) + (G.φ (α + 1) l - G.φ (α + 1) j) := by
    unfold X; ring
  have θts : G.θ ((w + G.Δ α) - (z + G.Δ α)) ≠ 0 := by
    rw [show (w + G.Δ α) - (z + G.Δ α) = w - z by ring]; exact H.zw
  have θs := H.zs α
  have θt := H.ws α
  have θa := G.θX_ne α i j
  have θsa := H.zX α i j
  have θta := H.wX α i j
  have θac : G.θ (G.X α i j + (G.φ α i - G.φ α k)) ≠ 0 := by rw [← hXkj]; exact G.θX_ne α k j
  have θad : G.θ (G.X α i j + (G.φ (α + 1) l - G.φ (α + 1) j)) ≠ 0 := by
    rw [← hXil]; exact G.θX_ne α i l
  have θacd : G.θ (G.X α i j + (G.φ α i - G.φ α k) + (G.φ (α + 1) l - G.φ (α + 1) j)) ≠ 0 := by
    rw [← hXkl]; exact G.θX_ne α k l
  have θtac : G.θ (w + G.Δ α + G.X α i j + (G.φ α i - G.φ α k)) ≠ 0 := by
    rw [add_assoc (w + G.Δ α), ← hXkj]; exact H.wX α k j
  have θtad : G.θ (w + G.Δ α + G.X α i j + (G.φ (α + 1) l - G.φ (α + 1) j)) ≠ 0 := by
    rw [add_assoc (w + G.Δ α), ← hXil]; exact H.wX α i l
  have θtacd : G.θ (w + G.Δ α + G.X α i j + (G.φ α i - G.φ α k)
      + (G.φ (α + 1) l - G.φ (α + 1) j)) ≠ 0 := by
    rw [add_assoc (w + G.Δ α + G.X α i j), add_assoc (w + G.Δ α), ← add_assoc (G.X α i j),
      ← hXkl]; exact H.wX α k l
  have hzw : z - w = -((w + G.Δ α) - (z + G.Δ α)) := by ring
  rcases eq_or_ne i k with hik | hik <;> rcases eq_or_ne j l with hjl | hjl
  · -- i = k, j = l
    subst hik hjl; simp only [ite_true, part1]; ring
  · -- i = k, j ≠ l
    subst hik
    have θd : G.θ (G.φ (α + 1) l - G.φ (α + 1) j) ≠ 0 := G.θφ_ne _ _ _ (Ne.symm hjl)
    have hL3 := G.L3 hs ht ha hd θs θt θa θd θad θts θsa θta θtad
    simp only [ite_true, hjl, ite_false, part1]
    simp only [Lsite_eq, hXil]
    rw [show G.φ (α + 1) j - G.φ (α + 1) l = -(G.φ (α + 1) l - G.φ (α + 1) j) by ring, hzw,
      show ∀ a b : K, PhiF G.θ (-a) b = -PhiF G.θ a (-b) from G.Phi_neg', neg_neg, G.E1_neg,
      G.E1_neg]
    simp only [← add_assoc] at hL3 ⊢
    linear_combination (G.Q (α + 1) j * G.Gc α j * G.Q (α + 1) l * G.Gc α l) * hL3
  · -- i ≠ k, j = l
    subst hjl
    have θc : G.θ (G.φ α i - G.φ α k) ≠ 0 := G.θφ_ne _ _ _ hik
    have hL3 := G.L3 hs ht ha hc θs θt θa θc θac θts θsa θta θtac
    have hD1 := G.DF1 hs ha hc θs θa θc θac θsa
    have hD2 := G.DF1 ht (add_mem ha hc) (neg_mem hc) θt θac (G.θ_neg_ne θc)
      (by rw [show G.X α i j + (G.φ α i - G.φ α k) + -(G.φ α i - G.φ α k) = G.X α i j by ring]
          exact θa)
      (by rw [← add_assoc]; exact θtac)
    rw [show G.X α i j + (G.φ α i - G.φ α k) + -(G.φ α i - G.φ α k) = G.X α i j by ring,
      G.E1_neg] at hD2
    simp only [hik, ite_false, ite_true, part1]
    simp only [Lsite_eq, hXkj]
    rw [show G.φ α k - G.φ α i = -(G.φ α i - G.φ α k) by ring, add_assoc (w + G.Δ α)] at *
    linear_combination (-(G.Q (α + 1) j * G.Gc α j * G.Q (α + 1) j * G.Gc α j)) *
      (hL3 - G.Phi (w + G.Δ α) (G.X α i j + (G.φ α i - G.φ α k)) * hD1
        + G.Phi (z + G.Δ α) (G.X α i j) * hD2)
  · -- i ≠ k, j ≠ l
    have θc : G.θ (G.φ α i - G.φ α k) ≠ 0 := G.θφ_ne _ _ _ hik
    have θd : G.θ (G.φ (α + 1) l - G.φ (α + 1) j) ≠ 0 := G.θφ_ne _ _ _ (Ne.symm hjl)
    have hL2 := G.L2 hs ht ha hc hd θs θt θa θc θd θac θad θacd θts θsa θta θtac θtad θtacd
    have hD1 := G.DF1 hs ha hc θs θa θc θac θsa
    have hD2 := G.DF1 ht (add_mem (add_mem ha hc) hd) (neg_mem hc) θt θacd (G.θ_neg_ne θc)
      (by rw [show G.X α i j + (G.φ α i - G.φ α k) + (G.φ (α + 1) l - G.φ (α + 1) j)
            + -(G.φ α i - G.φ α k) = G.X α i j + (G.φ (α + 1) l - G.φ (α + 1) j) by ring]
          exact θad)
      (by rw [← add_assoc, ← add_assoc]; exact θtacd)
    rw [show G.X α i j + (G.φ α i - G.φ α k) + (G.φ (α + 1) l - G.φ (α + 1) j)
        + -(G.φ α i - G.φ α k) = G.X α i j + (G.φ (α + 1) l - G.φ (α + 1) j) by ring,
      G.E1_neg] at hD2
    simp only [hik, hjl, ite_false, part1]
    simp only [Lsite_eq, hXkj, hXil, hXkl]
    rw [show G.φ α k - G.φ α i = -(G.φ α i - G.φ α k) by ring,
      show G.φ (α + 1) j - G.φ (α + 1) l = -(G.φ (α + 1) l - G.φ (α + 1) j) by ring, hzw,
      show PhiF G.θ (-((w + G.Δ α) - (z + G.Δ α))) (-(G.φ (α + 1) l - G.φ (α + 1) j))
        = -PhiF G.θ ((w + G.Δ α) - (z + G.Δ α)) (G.φ (α + 1) l - G.φ (α + 1) j) by
        have := G.Phi_neg' ((w + G.Δ α) - (z + G.Δ α)) (-(G.φ (α + 1) l - G.φ (α + 1) j))
        rw [neg_neg] at this; exact this, G.E1_neg, G.E1_neg]
    simp only [← add_assoc] at hL2 hD1 hD2 ⊢
    linear_combination (G.Q (α + 1) j * G.Gc α j * G.Q (α + 1) l * G.Gc α l) *
      (-hL2 + G.Phi (w + G.Δ α) (G.X α i j + (G.φ α i - G.φ α k) + (G.φ (α + 1) l - G.φ (α + 1) j))
          * hD1 - G.Phi (z + G.Δ α) (G.X α i j) * hD2)

lemma I2 {z w : K} (H : G.Gen z w) (α β : ℤ) (i j k l : Fin N) :
    G.Lsite z α i j * G.Lsite w β k l * G.part2 w β j k l =
      if k = j then G.E1 (w + G.Δ β) * G.Lsite z α i j * G.Lsite w β j l
      else G.Lsite z α i j * (G.E1 (G.φ β k - G.φ β j) * G.Lsite w β k l
        - PhiF G.θ (-(w + G.Δ β)) (G.φ β k - G.φ β j) * G.Lsite w β j l) := by
  unfold part2
  rcases eq_or_ne k j with hkj | hkj
  · subst hkj; simp only [ite_true]; ring
  · simp only [hkj, ite_false]
    have hXjl : G.X β j l = G.X β k l + (G.φ β k - G.φ β j) := by unfold X; ring
    have ht : w + G.Δ β ∈ G.lin := add_mem (G.central_lin H.hw) (G.Δ_lin β)
    have hD1 := G.DF1 ht (G.X_lin β k l) (sub_mem (G.φ_lin _ _) (G.φ_lin _ _)) (H.ws β)
      (G.θX_ne β k l) (G.θφ_ne _ _ _ hkj) (by rw [← hXjl]; exact G.θX_ne β j l) (H.wX β k l)
    simp only [Lsite_eq, hXjl]
    linear_combination (G.Q (α + 1) j * G.Gc α j * G.Phi (z + G.Δ α) (G.X α i j)
      * G.Q (β + 1) l * G.Gc β l) * hD1

lemma I3 {z w : K} (H : G.Gen z w) (α β : ℤ) (i j k l : Fin N) :
    G.Lsite z α i j * G.Lsite w β k l * G.part3 z α i j l =
      -(if i = l then G.E1 (z + G.Δ α) * G.Lsite w β k l * G.Lsite z α i j
        else G.Lsite w β k l * (G.E1 (G.φ α i - G.φ α l) * G.Lsite z α i j
          - PhiF G.θ (-(z + G.Δ α)) (G.φ α i - G.φ α l) * G.Lsite z α l j)) := by
  unfold part3
  rcases eq_or_ne i l with hil | hil
  · subst hil; simp only [ite_true]; ring
  · simp only [hil, ite_false]
    have hXlj : G.X α l j = G.X α i j + (G.φ α i - G.φ α l) := by unfold X; ring
    have hs : z + G.Δ α ∈ G.lin := add_mem (G.central_lin H.hz) (G.Δ_lin α)
    have hD1 := G.DF1 hs (G.X_lin α i j) (sub_mem (G.φ_lin _ _) (G.φ_lin _ _)) (H.zs α)
      (G.θX_ne α i j) (G.θφ_ne _ _ _ hil) (by rw [← hXlj]; exact G.θX_ne α l j) (H.zX α i j)
    simp only [Lsite_eq, hXlj]
    linear_combination (-(G.Q (β + 1) l * G.Gc β l * G.Phi (w + G.Δ β) (G.X β k l)
      * G.Q (α + 1) j * G.Gc α j)) * hD1

end EllGKLO

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} {G : EllGKLO K N ℓ}

local notation "𝟙" => (1 : Matrix (Fin N) (Fin N) K)

/-- **One-site bracket** (classical limit of the Letter's `RLL` relation (14)), for sites
`0 ≤ α, β < ℓ`. -/
lemma oneSite {z w : K} (H : G.Gen z w) {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    G.B.brMat2 (G.Lnat z α) (G.Lnat w β) =
      (if α = β then
          rE G.θ G.E1 (G.φ α) (z + G.Δ α) (w + G.Δ α) * (G.Lnat z α ⊗ₖ G.Lnat w α)
          - (G.Lnat z α ⊗ₖ G.Lnat w α) * rlE G.θ G.E1 (G.φ ((α : ℤ) + 1)) (z - w) else 0)
      + (if β = (α + 1) % ℓ then
          (G.Lnat z α ⊗ₖ 𝟙) * (rbE G.θ G.E1 (G.φ β) (w + G.Δ β)).submatrix Prod.swap Prod.swap
            * (𝟙 ⊗ₖ G.Lnat w β) else 0)
      - (if α = (β + 1) % ℓ then
          (𝟙 ⊗ₖ G.Lnat w β) * rbE G.θ G.E1 (G.φ α) (z + G.Δ α) * (G.Lnat z α ⊗ₖ 𝟙) else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change G.B.br (G.Lsite z α i j) (G.Lsite w β k l) = _
  rw [G.br_Lsite z w H.hz H.hw H.zs H.ws, G.sF_sub_sF hα hβ]
  simp only [Matrix.add_apply, Matrix.sub_apply, GKLO.ite_entry, Lnat,
    rE_mul_kron_apply, kron_mul_rlE_apply, kron_rbE_kron_apply, kron_rbE_kron_apply']
  rw [mul_add, mul_add]
  have t1 : G.Lsite z α i j * G.Lsite w β k l *
      (if α = β then G.part1 z w α β i j k l else 0) =
      if α = β then
        (if i = k then (G.E1 (z + G.Δ α) - G.E1 (w + G.Δ α)) * G.Lsite z α i j * G.Lsite w α i l
        else (G.E1 (G.φ α i - G.φ α k) - G.E1 ((w + G.Δ α) - (z + G.Δ α)))
            * G.Lsite z α i j * G.Lsite w α k l
          + PhiF G.θ ((w + G.Δ α) - (z + G.Δ α)) (G.φ α i - G.φ α k)
            * G.Lsite z α k j * G.Lsite w α i l
          - PhiF G.θ (-(z + G.Δ α)) (G.φ α i - G.φ α k) * G.Lsite z α k j * G.Lsite w α k l
          + PhiF G.θ (-(w + G.Δ α)) (G.φ α k - G.φ α i) * G.Lsite z α i j * G.Lsite w α i l)
        - (if j = l then 0
          else (G.E1 (G.φ ((α : ℤ) + 1) l - G.φ ((α : ℤ) + 1) j) + G.E1 (z - w))
              * G.Lsite z α i j * G.Lsite w α k l
            - PhiF G.θ (z - w) (G.φ ((α : ℤ) + 1) j - G.φ ((α : ℤ) + 1) l) * G.Lsite z α i l
              * G.Lsite w α k j)
      else 0 := by
    by_cases hab : α = β
    · rw [if_pos hab, if_pos hab]; subst hab; exact G.I1 H α i j k l
    · rw [if_neg hab, if_neg hab, mul_zero]
  have t2 : G.Lsite z α i j * G.Lsite w β k l *
      (if β = (α + 1) % ℓ then G.part2 w β j k l else 0) =
      if β = (α + 1) % ℓ then
        (if k = j then G.E1 (w + G.Δ β) * G.Lsite z α i j * G.Lsite w β j l
        else G.Lsite z α i j * (G.E1 (G.φ β k - G.φ β j) * G.Lsite w β k l
          - PhiF G.θ (-(w + G.Δ β)) (G.φ β k - G.φ β j) * G.Lsite w β j l)) else 0 := by
    by_cases h : β = (α + 1) % ℓ
    · rw [if_pos h, if_pos h]; exact G.I2 H α β i j k l
    · rw [if_neg h, if_neg h, mul_zero]
  have t3 : G.Lsite z α i j * G.Lsite w β k l *
      (if α = (β + 1) % ℓ then G.part3 z α i j l else 0) =
      -(if α = (β + 1) % ℓ then
        (if i = l then G.E1 (z + G.Δ α) * G.Lsite w β k l * G.Lsite z α i j
        else G.Lsite w β k l * (G.E1 (G.φ α i - G.φ α l) * G.Lsite z α i j
          - PhiF G.θ (-(z + G.Δ α)) (G.φ α i - G.φ α l) * G.Lsite z α l j)) else 0) := by
    by_cases h : α = (β + 1) % ℓ
    · rw [if_pos h, if_pos h]; exact G.I3 H α β i j k l
    · rw [if_neg h, if_neg h, mul_zero, neg_zero]
  rw [t1, t2, t3]
  split_ifs <;> first | ring1 | (subst_vars; ring1) | (exfalso; subst_vars; contradiction)

/-! ### Composition over the sites -/

variable (G)

/-- Prefix products `L^0(z) ⋯ L^{γ-1}(z)`. -/
def Apre (z : K) (γ : ℕ) : Matrix (Fin N) (Fin N) K := seg (G.Lnat z) 0 γ
/-- Suffix products `L^γ(z) ⋯ L^{ℓ-1}(z)`. -/
def Ssuf (z : K) (γ : ℕ) : Matrix (Fin N) (Fin N) K := seg (G.Lnat z) γ (ℓ - γ)
/-- Dressing by prefix and suffix products. -/
def Qd (z w : K) (γ : ℕ) (Xm : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  (G.Apre z γ ⊗ₖ G.Apre w γ) * Xm * (G.Ssuf z γ ⊗ₖ G.Ssuf w γ)

variable {G}

lemma Apre_zero (z : K) : G.Apre z 0 = 1 := rfl
lemma Apre_succ (z : K) (γ : ℕ) : G.Apre z (γ + 1) = G.Apre z γ * G.Lnat z γ := by
  unfold Apre; rw [seg_succ', zero_add]
lemma Ssuf_eq (z : K) {γ : ℕ} (h : γ < ℓ) : G.Ssuf z γ = G.Lnat z γ * G.Ssuf z (γ + 1) := by
  unfold Ssuf; rw [show ℓ - γ = (ℓ - (γ + 1)) + 1 by omega, seg_succ]
lemma Ssuf_self (z : K) : G.Ssuf z ℓ = 1 := by simp [Ssuf]
lemma Ssuf_zero (z : K) : G.Ssuf z 0 = G.L z := by simp [Ssuf, L]
lemma Apre_self (z : K) : G.Apre z ℓ = G.L z := rfl

lemma Qd_comb (z w : K) (γ : ℕ) (W X Y Z : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    G.Qd z w γ W - G.Qd z w γ X + G.Qd z w γ Y - G.Qd z w γ Z = G.Qd z w γ (W - X + Y - Z) := by
  simp only [Qd, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

lemma term {z w : K} (H : G.Gen z w) {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    (seg (G.Lnat z) 0 α ⊗ₖ seg (G.Lnat w) 0 β) * G.B.brMat2 (G.Lnat z α) (G.Lnat w β) *
      (seg (G.Lnat z) (α + 1) (ℓ - α - 1) ⊗ₖ seg (G.Lnat w) (β + 1) (ℓ - β - 1)) =
    (if α = β then G.Qd z w α (rE G.θ G.E1 (G.φ α) (z + G.Δ α) (w + G.Δ α))
        - G.Qd z w (α + 1) (rlE G.θ G.E1 (G.φ ((α : ℤ) + 1)) (z - w)) else 0)
    + (if β = (α + 1) % ℓ then (G.Apre z α ⊗ₖ G.Apre w β) *
        ((G.Lnat z α ⊗ₖ 𝟙) * (rbE G.θ G.E1 (G.φ β) (w + G.Δ β)).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat w β)) * (G.Ssuf z (α + 1) ⊗ₖ G.Ssuf w (β + 1)) else 0)
    - (if α = (β + 1) % ℓ then (G.Apre z α ⊗ₖ G.Apre w β) *
        ((𝟙 ⊗ₖ G.Lnat w β) * rbE G.θ G.E1 (G.φ α) (z + G.Δ α) * (G.Lnat z α ⊗ₖ 𝟙))
          * (G.Ssuf z (α + 1) ⊗ₖ G.Ssuf w (β + 1)) else 0) := by
  rw [oneSite H hα hβ, Nat.sub_sub, Nat.sub_sub]
  change (G.Apre z α ⊗ₖ G.Apre w β) * _ * (G.Ssuf z (α + 1) ⊗ₖ G.Ssuf w (β + 1)) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_ite, ite_mul,
    Matrix.mul_zero, Matrix.zero_mul]
  congr 2
  split_ifs with hab
  · subst hab
    simp only [Qd, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Ssuf_eq z hα, Ssuf_eq w hα, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    · rw [Apre_succ, Apre_succ, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
  · rfl

lemma T3_inner {z w : K} {α : ℕ} (h : α + 1 < ℓ) (Xm : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre z α ⊗ₖ G.Apre w (α + 1)) * ((G.Lnat z α ⊗ₖ 𝟙) * Xm * (𝟙 ⊗ₖ G.Lnat w (α + 1)))
      * (G.Ssuf z (α + 1) ⊗ₖ G.Ssuf w (α + 1 + 1)) = G.Qd z w (α + 1) Xm := by
  unfold Qd
  rw [Ssuf_eq w h, Apre_succ z]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma T4_inner {z w : K} {β : ℕ} (h : β + 1 < ℓ) (Xm : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre z (β + 1) ⊗ₖ G.Apre w β) * ((𝟙 ⊗ₖ G.Lnat w β) * Xm * (G.Lnat z (β + 1) ⊗ₖ 𝟙))
      * (G.Ssuf z (β + 1 + 1) ⊗ₖ G.Ssuf w (β + 1)) = G.Qd z w (β + 1) Xm := by
  unfold Qd
  rw [Ssuf_eq z h, Apre_succ w β]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma T3_wrap {z w : K} {m : ℕ} (hm : ℓ = m + 1) (Xm : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre z m ⊗ₖ G.Apre w 0) * ((G.Lnat z m ⊗ₖ 𝟙) * Xm * (𝟙 ⊗ₖ G.Lnat w 0))
      * (G.Ssuf z (m + 1) ⊗ₖ G.Ssuf w (0 + 1)) = (G.L z ⊗ₖ 𝟙) * Xm * (𝟙 ⊗ₖ G.L w) := by
  have h1 : G.Apre z m * G.Lnat z m = G.L z := by rw [← Apre_succ, ← hm, Apre_self]
  have h2 : G.Lnat w 0 * G.Ssuf w (0 + 1) = G.L w := by rw [← Ssuf_eq w (by omega), Ssuf_zero]
  rw [← hm, Ssuf_self, Apre_zero]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one, h1]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, h2]

lemma T4_wrap {z w : K} {m : ℕ} (hm : ℓ = m + 1) (Xm : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre z 0 ⊗ₖ G.Apre w m) * ((𝟙 ⊗ₖ G.Lnat w m) * Xm * (G.Lnat z 0 ⊗ₖ 𝟙))
      * (G.Ssuf z (0 + 1) ⊗ₖ G.Ssuf w (m + 1)) = (𝟙 ⊗ₖ G.L w) * Xm * (G.L z ⊗ₖ 𝟙) := by
  have h1 : G.Apre w m * G.Lnat w m = G.L w := by rw [← Apre_succ, ← hm, Apre_self]
  have h2 : G.Lnat z 0 * G.Ssuf z (0 + 1) = G.L z := by rw [← Ssuf_eq z (by omega), Ssuf_zero]
  rw [← hm, Ssuf_self, Apre_zero]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one, h1]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, h2]

end EllGKLO

namespace EllGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} {G : EllGKLO K N ℓ}

local notation "𝟙" => (1 : Matrix (Fin N) (Fin N) K)

lemma twist_identity (x : Fin N → K) (z w Δ : K) :
    rE G.θ G.E1 x (z + Δ) (w + Δ) - rlE G.θ G.E1 x (z - w)
      + (rbE G.θ G.E1 x (w + Δ)).submatrix Prod.swap Prod.swap - rbE G.θ G.E1 x (z + Δ) = 0 := by
  have := rE_identity G.θ_neg G.E1_neg x (z + Δ) (w + Δ)
  rwa [show z + Δ - (w + Δ) = z - w by ring] at this

/-- **Bracket of the monodromy** (classical limit of the Letter's eq. (15)):
`{L₁(z), L₂(w)} = r(z+Δ⁰,w+Δ⁰) L₁L₂ - L₁L₂ r̲(z-w) + L₁ ρ̄₂₁(w+Δ⁰) L₂ - L₂ ρ̄(z+Δ⁰) L₁`. -/
theorem totalL_bracket {z w : K} (H : G.Gen z w) :
    G.B.brMat2 (G.L z) (G.L w) =
      rE G.θ G.E1 (G.φ 0) (z + G.Δ 0) (w + G.Δ 0) * (G.L z ⊗ₖ G.L w)
      - (G.L z ⊗ₖ G.L w) * rlE G.θ G.E1 (G.φ 0) (z - w)
      + (G.L z ⊗ₖ 𝟙) * (rbE G.θ G.E1 (G.φ 0) (w + G.Δ 0)).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.L w)
      - (𝟙 ⊗ₖ G.L w) * rbE G.θ G.E1 (G.φ 0) (z + G.Δ 0) * (G.L z ⊗ₖ 𝟙) := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    have hLz : G.L z = 1 := rfl
    have hLw : G.L w = 1 := rfl
    rw [hLz, hLw, G.B.brMat2_one_left]
    simp only [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    exact (twist_identity (G.φ 0) z w (G.Δ 0)).symm
  obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [show G.L z = seg (G.Lnat z) 0 ℓ from rfl, show G.L w = seg (G.Lnat w) 0 ℓ from rfl,
    G.B.brMat2_seg₂, show seg (G.Lnat z) 0 ℓ = G.L z from rfl,
    show seg (G.Lnat w) 0 ℓ = G.L w from rfl]
  rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ =>
    term H (Finset.mem_range.mp hα) (Finset.mem_range.mp hβ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun α hα => Finset.sum_ite_eq (Finset.range ℓ) α _,
    Finset.sum_congr rfl fun α hα => Finset.sum_ite_eq' (Finset.range ℓ) ((α + 1) % ℓ) _,
    Finset.sum_comm (s := Finset.range ℓ) (t := Finset.range ℓ)
      (f := fun α β => if α = (β + 1) % ℓ then _ else 0),
    Finset.sum_congr rfl fun β hβ => Finset.sum_ite_eq' (Finset.range ℓ) ((β + 1) % ℓ) _]
  have hmem : ∀ a, (a + 1) % ℓ ∈ Finset.range ℓ := fun a =>
    Finset.mem_range.mpr (Nat.mod_lt _ hℓ)
  simp only [Finset.mem_range, hmem, ite_true]
  subst hm
  have e1 : (∑ x ∈ Finset.range (m + 1), if x < m + 1 then
        G.Qd z w x (rE G.θ G.E1 (G.φ x) (z + G.Δ x) (w + G.Δ x))
        - G.Qd z w (x + 1) (rlE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z - w)) else 0) =
      G.Qd z w 0 (rE G.θ G.E1 (G.φ 0) (z + G.Δ 0) (w + G.Δ 0))
        + ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
            (rE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1)))
        - (∑ x ∈ Finset.range m, G.Qd z w (x + 1) (rlE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z - w))
          + G.Qd z w (m + 1) (rlE G.θ G.E1 (G.φ ((m : ℤ) + 1)) (z - w))) := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.sum_sub_distrib,
      Finset.sum_range_succ', Finset.sum_range_succ (fun x => G.Qd z w (x + 1) _)]
    push_cast
    abel
  have e2 : (∑ x ∈ Finset.range (m + 1), (G.Apre z x ⊗ₖ G.Apre w ((x + 1) % (m + 1))) *
        ((G.Lnat z x ⊗ₖ 𝟙) * (rbE G.θ G.E1 (G.φ ((x + 1) % (m + 1) : ℕ))
            (w + G.Δ ((x + 1) % (m + 1) : ℕ))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat w ((x + 1) % (m + 1)))) *
        (G.Ssuf z (x + 1) ⊗ₖ G.Ssuf w ((x + 1) % (m + 1) + 1))) =
      ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
        ((rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      + (G.L z ⊗ₖ 𝟙) * (rbE G.θ G.E1 (G.φ 0) (w + G.Δ 0)).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.L w) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (show x + 1 < m + 1 by omega), T3_inner (by omega)]
      push_cast; rfl
    · rw [Nat.mod_self]
      have := T3_wrap (G := G) (z := z) (w := w) (m := m) rfl
        ((rbE G.θ G.E1 (G.φ 0) (w + G.Δ 0)).submatrix Prod.swap Prod.swap)
      simpa using this
  have e3 : (∑ x ∈ Finset.range (m + 1), (G.Apre z ((x + 1) % (m + 1)) ⊗ₖ G.Apre w x) *
        ((𝟙 ⊗ₖ G.Lnat w x) * rbE G.θ G.E1 (G.φ ((x + 1) % (m + 1) : ℕ))
            (z + G.Δ ((x + 1) % (m + 1) : ℕ))
          * (G.Lnat z ((x + 1) % (m + 1)) ⊗ₖ 𝟙)) *
        (G.Ssuf z ((x + 1) % (m + 1) + 1) ⊗ₖ G.Ssuf w (x + 1))) =
      ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
        (rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1)))
      + (𝟙 ⊗ₖ G.L w) * rbE G.θ G.E1 (G.φ 0) (z + G.Δ 0) * (G.L z ⊗ₖ 𝟙) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (show x + 1 < m + 1 by omega), T4_inner (by omega)]
      push_cast; rfl
    · rw [Nat.mod_self]
      have := T4_wrap (G := G) (z := z) (w := w) (m := m) rfl
        (rbE G.θ G.E1 (G.φ 0) (z + G.Δ 0))
      simpa using this
  rw [e1, e2, e3]
  have hQ0 : ∀ Xm, G.Qd z w 0 Xm = Xm * (G.L z ⊗ₖ G.L w) := by
    intro Xm; simp [Qd, Apre_zero, Ssuf_zero]
  have hQℓ : ∀ Xm, G.Qd z w (m + 1) Xm = (G.L z ⊗ₖ G.L w) * Xm := by
    intro Xm; simp [Qd, Apre_self, Ssuf_self]
  have hper : G.φ ((m : ℤ) + 1) = G.φ 0 := by
    funext i; have := G.φ_per 0 i; push_cast at this; simpa using this
  rw [hQ0, hQℓ, hper]
  have hmid : ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
        (rE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1)))
      - ∑ x ∈ Finset.range m, G.Qd z w (x + 1) (rlE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z - w))
      + ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
          ((rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1))).submatrix Prod.swap
            Prod.swap)
      - ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
          (rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1))) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Qd_comb, twist_identity]
    simp [Qd]
  have key : ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
        (rE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1))) =
      ∑ x ∈ Finset.range m, G.Qd z w (x + 1) (rlE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z - w))
      - ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
          ((rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (w + G.Δ ((x : ℤ) + 1))).submatrix Prod.swap
            Prod.swap)
      + ∑ x ∈ Finset.range m, G.Qd z w (x + 1)
          (rbE G.θ G.E1 (G.φ ((x : ℤ) + 1)) (z + G.Δ ((x : ℤ) + 1))) := by
    rw [← sub_eq_zero, ← hmid]; abel
  rw [key]
  abel

/-- **Main theorem (elliptic).** The transfer matrices `Tr L(z)^n` of the elliptic spin
Ruijsenaars–Schneider model obtained from the elliptic Coulomb branch of the necklace quiver
Poisson commute for generic spectral parameters `z, w`. -/
theorem trace_involutive {z w : K} (H : G.Gen z w) (m k : ℕ) :
    G.B.br (trace (G.L z ^ (m + 1))) (trace (G.L w ^ (k + 1))) = 0 :=
  G.B.br_trace_pow_eq_zero₂ (G.L z) (G.L w) _ _ _ _ (totalL_bracket H)
    (twist_identity (G.φ 0) z w (G.Δ 0)) m k

end EllGKLO

end SpinRS
