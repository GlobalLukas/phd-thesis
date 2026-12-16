/-
Involutivity of the Hamiltonians `H[n] = Tr L^n` of the trigonometric spin
Ruijsenaars–Schneider model obtained from the (classical) GKLO representation of the
`K`-theoretic Coulomb branch of the necklace quiver (thesis, Chapter 4, section
"Trigonometric spin Ruijsenaars–Schneider model from 4d N=2 gauge theory").
Fully proved; no `sorry`. Builds on `SpinRS.Involutivity` (rational case).

Notation (as in the thesis, with `q_i^α = (Q_i^α)^{1/2}` the square roots used there):
* `q_i^α, P_i^α` (`α ∈ ℤ`, `i = 1..N`) with cyclic relations `q_i^{α+ℓ} = s q_i^α`
  (`s = t^{1/2}`, so `Q_i^{α+ℓ} = t Q_i^α`) and `P_i^{α+ℓ} = P_i^α`;
* the doubly log-canonical bracket `{Q_i^α, P_j^β} = δ_ij δ^{αβ} Q_i^α P_j^β`, i.e.
  `{q_i^α, P_j^β} = ½ δ_ij δ^{αβ} q_i^α P_j^β` (indices `α, β` modulo `ℓ`);
* `S(a,b) = a/b - b/a`, so `S(q_i^α, q_j^β) = (Q_i^α/Q_j^β)^{1/2} - (Q_j^β/Q_i^α)^{1/2}`;
* `χ^β(Q_i^α) = ∏_m S(q_i^α, q_m^β)`,
  `u_i^{α+} = P_i^α χ^{α+1}(Q_i^α) / ∏_{m≠i} S(q_i^α, q_m^α)`;
* one-site `L`-operators `L^α_ij = u_j^{α+1,+} / (1 - Q_j^{α+1}/Q_i^α)`,
  total `L = L^0 ⋯ L^{ℓ-1}`, Hamiltonians `H[n] = Tr L^n`;
* `r`-matrices (thesis eq. `hypMat`), for `x = (x_1..x_N)`:
    r(x)  = ∑_{i≠j} ( x_j/(x_i-x_j) e_ii - x_i/(x_i-x_j) e_ij ) ⊗ (e_jj - e_ji),
    r̄(x)  = ∑_{i≠j} x_i/(x_i-x_j) (e_ii - e_ij) ⊗ e_jj - ½,
    r̲(x)  = ∑_{i≠j} x_i/(x_i-x_j) (e_ij ⊗ e_ji - e_ii ⊗ e_jj).
  (`x_j/(x_i-x_j) = 1/(x_i/x_j-1)` and `x_i/(x_i-x_j) = 1/(1-x_j/x_i)`.)

Results:
* `rT_identity`   : `r - r̲ + r̄₂₁ - r̄ = 0` (thesis: identity in the proof of the Corollary);
* `oneSite`       : `{L₁^α, L₂^β} = δ^{αβ}(r^α L₁L₂ - L₁L₂ r̲^{α+1}) + δ^{α+1,β} L₁ r̄₂₁^{α+1} L₂
                      - δ^{α,β+1} L₂ r̄^α L₁`, with `r^α = r(Q^α)` etc. (thesis eq. `Lops`);
* `totalL_bracket`: `{L₁,L₂} = r⁰L₁L₂ - L₁L₂r̲⁰ + L₁r̄⁰₂₁L₂ - L₂r̄⁰L₁`;
* `H_involutive`  : `{H[m], H[n]} = 0`.

Hypotheses beyond the thesis' definition: we work in a field `K` (e.g. the field of
fractions of the Poisson algebra), with `2 ≠ 0`, `q_i^α ≠ 0`, and genericity
`Q_i^α ≠ Q_j^β` for `(i,α) ≠ (j,β)` (as integers).  For `ℓ = 1` this includes
`Q_i^1 = t Q_i^0 ≠ Q_i^0`, i.e. `t ≠ 1`, which is needed for `L^0_ii = u_i^{1+}/(1-t)` to make
sense.  Remark: the multiplicative `χ` used here (the symmetric square-root convention) is the
one for which the one-site bracket holds; we checked numerically that the variant
`χ^β(z) = ∏_m (1 - Q_m^β/z)` violates it for `ℓ = 3`.
-/
import SpinRS.Involutivity

open Matrix
open scoped Kronecker

namespace SpinRS

/-! ## §1 The trigonometric `r`-matrices -/

section TrigRMatrices

variable {K : Type*} [Field K] {N : ℕ}

/-- `r(x)`, entrywise: `r_{(i,k),(j,l)} = (x_k/(x_i-x_k) [j=i] - x_i/(x_i-x_k) [j=k]) ([l=k]-[l=i])`.
(`i ≠ k` is automatic as `0⁻¹ = 0`.) -/
def rT (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  (x p.2 * (x p.1 - x p.2)⁻¹ * (if q.1 = p.1 then 1 else 0)
    - x p.1 * (x p.1 - x p.2)⁻¹ * (if q.1 = p.2 then 1 else 0)) *
  ((if q.2 = p.2 then 1 else 0) - (if q.2 = p.1 then 1 else 0))

/-- `r̄(x) = ∑_{i≠j} x_i/(x_i-x_j) (e_ii - e_ij) ⊗ e_jj - ½`. -/
def rbT (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  x p.1 * (x p.1 - x p.2)⁻¹ * ((if q.1 = p.1 then 1 else 0) - (if q.1 = p.2 then 1 else 0)) *
    (if q.2 = p.2 then 1 else 0)
  - (if q.1 = p.1 then 1 else 0) * (if q.2 = p.2 then 1 else 0) / 2

/-- `r̲(x) = ∑_{i≠j} x_i/(x_i-x_j) (e_ij ⊗ e_ji - e_ii ⊗ e_jj)`. -/
def rlT (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  x p.1 * (x p.1 - x p.2)⁻¹ * ((if q.1 = p.2 then 1 else 0) * (if q.2 = p.1 then 1 else 0)
    - (if q.1 = p.1 then 1 else 0) * (if q.2 = p.2 then 1 else 0))

/-- `r + r̄₂₁ - r̄ - r̲ = 0` for pairwise distinct `x_i`. -/
theorem rT_identity (x : Fin N → K) (hx : ∀ a b, a ≠ b → x a ≠ x b) :
    rT x - rlT x + (rbT x).submatrix Prod.swap Prod.swap - rbT x = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.zero_apply, rT, rlT, rbT]
  rcases eq_or_ne i k with rfl | hik
  · simp only [sub_self, inv_zero, mul_zero, zero_mul]
    split_ifs <;> ring
  · have h1 : x i - x k ≠ 0 := sub_ne_zero.mpr (hx _ _ hik)
    have h2 : x k - x i ≠ 0 := sub_ne_zero.mpr (hx _ _ hik.symm)
    have hki : k ≠ i := hik.symm
    have e1 : x k * (x k - x i)⁻¹ = - (x k * (x i - x k)⁻¹) := by
      rw [show x k - x i = -(x i - x k) by ring, inv_neg]; ring
    have e2 : x i * (x i - x k)⁻¹ = 1 + x k * (x i - x k)⁻¹ := by field_simp; ring
    simp only [e1, e2]
    split_ifs <;> subst_vars <;> ring

variable (c : K)

lemma inv_scale (hc : c ≠ 0) (a b d : K) : c * a * (c * b - c * d)⁻¹ = a * (b - d)⁻¹ := by
  rw [← mul_sub, mul_inv, show c * a * (c⁻¹ * (b - d)⁻¹) = (c * c⁻¹) * (a * (b - d)⁻¹) by ring,
    mul_inv_cancel₀ hc, one_mul]

lemma rT_scale (hc : c ≠ 0) (x : Fin N → K) : rT (fun m => c * x m) = rT x := by
  ext p q; simp only [rT, inv_scale c hc]
lemma rbT_scale (hc : c ≠ 0) (x : Fin N → K) : rbT (fun m => c * x m) = rbT x := by
  ext p q; simp only [rbT, inv_scale c hc]
lemma rlT_scale (hc : c ≠ 0) (x : Fin N → K) : rlT (fun m => c * x m) = rlT x := by
  ext p q; simp only [rlT, inv_scale c hc]

section REntries

variable (x : Fin N → K) (A B : Matrix (Fin N) (Fin N) K) (i k j l : Fin N)

local macro "entry_simp" : tactic => `(tactic|
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, rT, rbT, rlT,
    Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.one_apply, mul_sub, sub_mul, ite_mul,
    mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    ite_self])

lemma rT_mul_kron_apply : (rT x * (A ⊗ₖ B)) (i, k) (j, l) =
    (x k * (x i - x k)⁻¹ * A i j - x i * (x i - x k)⁻¹ * A k j) * (B k l - B i l) := by
  entry_simp; ring

lemma kron_mul_rlT_apply : ((A ⊗ₖ B) * rlT x) (i, k) (j, l) =
    x l * (x l - x j)⁻¹ * A i l * B k j - x j * (x j - x l)⁻¹ * A i j * B k l := by
  entry_simp; ring

lemma kron_rbT_kron_apply :
    ((A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) * (rbT x).submatrix Prod.swap Prod.swap *
      ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B)) (i, k) (j, l) =
    A i j * (x k * (x k - x j)⁻¹ * (B k l - B j l) - B k l / 2) := by
  entry_simp
  simp only [div_eq_mul_inv, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul]
  ring

lemma kron_rbT_kron_apply' :
    (((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B) * rbT x * (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)))
      (i, k) (j, l) =
    B k l * (x i * (x i - x l)⁻¹ * (A i j - A l j) - A i j / 2) := by
  entry_simp
  simp only [div_eq_mul_inv, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul]
  ring

end REntries

end TrigRMatrices

/-! ## §2 Logarithmic derivatives -/

/-- `S(a,b) = a/b - b/a`. -/
def trigS {K : Type*} [Field K] (a b : K) : K := a / b - b / a
/-- `W(A,B) = (A+B)/(A-B)` (`= coth` of half the log-difference). -/
def trigW {K : Type*} [Field K] (A B : K) : K := (A + B) / (A - B)
/-- `Z(A,B) = B/(A-B)`. -/
def trigZ {K : Type*} [Field K] (A B : K) : K := B / (A - B)

section LogDeriv

variable {K : Type*} [Field K] (D : LeibnizMap K)

lemma trigW_scale {t : K} (ht : t ≠ 0) (a b : K) : trigW (t * a) (t * b) = trigW a b := by
  unfold trigW; rw [← mul_add, ← mul_sub, mul_div_mul_left _ _ ht]
lemma trigZ_scale {t : K} (ht : t ≠ 0) (a b : K) : trigZ (t * a) (t * b) = trigZ a b := by
  unfold trigZ; rw [← mul_sub, mul_div_mul_left _ _ ht]

lemma trigS_ne {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0) : trigS a b ≠ 0 := by
  unfold trigS
  rw [div_sub_div _ _ hb ha]
  refine div_ne_zero ?_ (mul_ne_zero hb ha)
  intro h; apply hab; linear_combination h

namespace LeibnizMap

lemma log_mul {x y a b : K} (hx : D.toFun x = x * a) (hy : D.toFun y = y * b) :
    D.toFun (x * y) = x * y * (a + b) := by rw [D.leibniz, hx, hy]; ring

lemma log_div {x y a b : K} (hy0 : y ≠ 0) (hx : D.toFun x = x * a) (hy : D.toFun y = y * b) :
    D.toFun (x / y) = x / y * (a - b) := by
  rw [div_eq_mul_inv, D.leibniz, D.map_inv, hx, hy]; field_simp; ring

lemma log_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g a : ι → K)
    (h : ∀ m ∈ s, D.toFun (g m) = g m * a m) :
    D.toFun (∏ m ∈ s, g m) = (∏ m ∈ s, g m) * ∑ m ∈ s, a m := by
  induction s using Finset.induction_on with
  | empty => simp [D.map_one]
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc,
      D.log_mul (h c (Finset.mem_insert_self c s))
        (ih fun m hm => h m (Finset.mem_insert_of_mem hm))]

lemma log_S {a b pa pb : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0)
    (hDa : D.toFun a = a * pa) (hDb : D.toFun b = b * pb) :
    D.toFun (trigS a b) = trigS a b * ((pa - pb) * trigW (a ^ 2) (b ^ 2)) := by
  unfold trigS trigW
  rw [D.map_sub, D.log_div hb hDa hDb, D.log_div ha hDb hDa]
  field_simp
  ring

lemma log_frac {A B pa pb : K} (hAB : A - B ≠ 0)
    (hA : D.toFun A = A * pa) (hB : D.toFun B = B * pb) :
    D.toFun (A / (A - B)) = A / (A - B) * ((pb - pa) * trigZ A B) := by
  have hsub : D.toFun (A - B) = (A - B) * ((A * pa - B * pb) / (A - B)) := by
    rw [D.map_sub, hA, hB]; field_simp
  rw [D.log_div hAB hA hsub]
  unfold trigZ
  field_simp
  ring

end LeibnizMap

end LogDeriv

/-! ## §3 The trigonometric GKLO Poisson field -/

section TrigGKLOSection

/-- Data of the classical GKLO representation of the `K`-theoretic Coulomb branch of the
necklace quiver (thesis, Definition `def:hypDiffOps`, in terms of `q_i^α = (Q_i^α)^{1/2}`). -/
structure TrigGKLO (K : Type*) [Field K] (N ℓ : ℕ) where
  B : Biderivation K
  antisymm : ∀ x y, B.br x y = - B.br y x
  /-- `s = t^{1/2}` -/
  s : K
  q : ℤ → Fin N → K
  P : ℤ → Fin N → K
  q_cyc : ∀ α i, q (α + ℓ) i = s * q α i
  P_cyc : ∀ α i, P (α + ℓ) i = P α i
  br_qq : ∀ α β i j, B.br (q α i) (q β j) = 0
  br_PP : ∀ α β i j, B.br (P α i) (P β j) = 0
  br_qP : ∀ α β i j, B.br (q α i) (P β j) =
    if i = j ∧ α ≡ β [ZMOD ℓ] then q α i * P β j / 2 else 0
  two_ne : (2 : K) ≠ 0
  s_ne : s ≠ 0
  q_ne : ∀ α i, q α i ≠ 0
  X_ne : ∀ α β i j, (i ≠ j ∨ α ≠ β) → q α i ^ 2 - q β j ^ 2 ≠ 0

namespace TrigGKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : TrigGKLO K N ℓ)

/-- `Q_i^α = (q_i^α)²`. -/
def X (α : ℤ) (i : Fin N) : K := G.q α i ^ 2

/-- `χ^β(Q_i^α) = ∏_m ((Q_i^α/Q_m^β)^{1/2} - (Q_m^β/Q_i^α)^{1/2})`. -/
def χ (β α : ℤ) (i : Fin N) : K := ∏ m, trigS (G.q α i) (G.q β m)

/-- `u_i^{α+} = P_i^α χ^{α+1}(Q_i^α) / ∏_{m≠i} ((Q_i^α/Q_m^α)^{1/2} - (Q_m^α/Q_i^α)^{1/2})`. -/
def u (α : ℤ) (i : Fin N) : K :=
  G.P α i * G.χ (α + 1) α i / ∏ m ∈ Finset.univ.erase i, trigS (G.q α i) (G.q α m)

/-- One-site `L`-operator `L^α_{ij} = u_j^{α+1,+} / (1 - Q_j^{α+1}/Q_i^α)`. -/
def Lsite (α : ℤ) : Matrix (Fin N) (Fin N) K := fun i j =>
  G.u (α + 1) j / (1 - G.X (α + 1) j / G.X α i)

abbrev Lnat (α : ℕ) : Matrix (Fin N) (Fin N) K := G.Lsite α

/-- Total `L`-operator `L = L^0 L^1 ⋯ L^{ℓ-1}`. -/
def L : Matrix (Fin N) (Fin N) K := seg G.Lnat 0 ℓ

/-- The Hamiltonians `H[n] = Tr L^n`. -/
def H (n : ℕ) : K := trace (G.L ^ n)

lemma X_ne0 (α : ℤ) (i : Fin N) : G.X α i ≠ 0 := pow_ne_zero 2 (G.q_ne α i)

lemma X_sub_ne {α β : ℤ} {i j : Fin N} (h : i ≠ j ∨ α ≠ β) : G.X α i - G.X β j ≠ 0 :=
  G.X_ne α β i j h

lemma X_inj (γ : ℤ) : ∀ a b, a ≠ b → G.X γ a ≠ G.X γ b :=
  fun a b h => sub_ne_zero.mp (G.X_sub_ne (Or.inl h))

/-! ### Factorization of the entries -/

def Fc (α : ℤ) (j : Fin N) : K :=
  G.χ (α + 2) (α + 1) j / ∏ m ∈ Finset.univ.erase j, trigS (G.q (α + 1) j) (G.q (α + 1) m)

def Fl (α : ℤ) (i j : Fin N) : K := G.Fc α j * (G.X α i / (G.X α i - G.X (α + 1) j))

lemma Lsite_eq (α : ℤ) (i j : Fin N) : G.Lsite α i j = G.P (α + 1) j * G.Fl α i j := by
  simp only [Lsite, u, Fl, Fc, show α + 1 + 1 = α + 2 by ring]
  rw [one_sub_div (G.X_ne0 α i), div_div_eq_mul_div]
  ring

lemma Lsite_eq' (α : ℤ) (i j : Fin N) :
    G.Lsite α i j = G.P (α + 1) j * G.Fc α j * G.X α i / (G.X α i - G.X (α + 1) j) := by
  rw [Lsite_eq, Fl]; ring

/-! ### Functions of the `q`'s Poisson commute -/

def Θ : Subfield K := Subfield.closure (Set.range fun p : ℤ × Fin N => G.q p.1 p.2)

lemma q_mem (γ : ℤ) (m : Fin N) : G.q γ m ∈ G.Θ := Subfield.subset_closure ⟨(γ, m), rfl⟩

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

lemma br_Θ {F F' : K} (hF : F ∈ G.Θ) (hF' : F' ∈ G.Θ) : G.B.br F F' = 0 := by
  have h1 : ∀ γ m, G.B.br (G.q γ m) F' = 0 := by
    intro γ m
    have : G.Θ ≤ G.annR (G.q γ m) :=
      Subfield.closure_le.mpr (by rintro _ ⟨⟨δ, n⟩, rfl⟩; exact G.br_qq γ δ m n)
    exact this hF'
  have : G.Θ ≤ G.annL F' := Subfield.closure_le.mpr (by rintro _ ⟨⟨γ, m⟩, rfl⟩; exact h1 γ m)
  exact this hF

lemma S_mem (γ δ : ℤ) (m n : Fin N) : trigS (G.q γ m) (G.q δ n) ∈ G.Θ :=
  sub_mem (div_mem (G.q_mem _ _) (G.q_mem _ _)) (div_mem (G.q_mem _ _) (G.q_mem _ _))

lemma X_mem (γ : ℤ) (m : Fin N) : G.X γ m ∈ G.Θ := pow_mem (G.q_mem _ _) 2

lemma Fl_mem (α : ℤ) (i j : Fin N) : G.Fl α i j ∈ G.Θ := by
  unfold Fl Fc χ
  exact mul_mem (div_mem (prod_mem fun k _ => G.S_mem _ _ _ _) (prod_mem fun k _ => G.S_mem _ _ _ _))
    (div_mem (G.X_mem _ _) (sub_mem (G.X_mem _ _) (G.X_mem _ _)))

/-! ### Bracket of one-site entries -/

def e (_G : TrigGKLO K N ℓ) (β' : ℤ) (l : Fin N) (γ : ℤ) (m : Fin N) : K :=
  if m = l ∧ γ ≡ β' [ZMOD ℓ] then 1 else 0

lemma br_q_P (γ β' : ℤ) (m l : Fin N) :
    G.B.br (G.q γ m) (G.P β' l) = G.q γ m * (G.P β' l * G.e β' l γ m / 2) := by
  rw [G.br_qP]; unfold e; split_ifs <;> ring

/-- Logarithmic derivative of `Fl α i j` in the direction `{·, P_l^{β'}}`, divided by
`P_l^{β'}`. -/
def sF (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) : K :=
  (∑ m, (G.e β' l (α + 1) j - G.e β' l (α + 2) m) * trigW (G.X (α + 1) j) (G.X (α + 2) m)) / 2
  - (∑ m ∈ Finset.univ.erase j,
      (G.e β' l (α + 1) j - G.e β' l (α + 1) m) * trigW (G.X (α + 1) j) (G.X (α + 1) m)) / 2
  + (G.e β' l (α + 1) j - G.e β' l α i) * trigZ (G.X α i) (G.X (α + 1) j)

lemma br_Fl_P (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) :
    G.B.br (G.Fl α i j) (G.P β' l) = G.P β' l * G.Fl α i j * G.sF α i j β' l := by
  set D := G.B.left (G.P β' l) with hDdef
  set p := G.P β' l with hp
  have hD : ∀ γ m, D.toFun (G.q γ m) = G.q γ m * (p * G.e β' l γ m / 2) :=
    fun γ m => G.br_q_P γ β' m l
  have hDX : ∀ γ m, D.toFun (G.X γ m) = G.X γ m * (p * G.e β' l γ m) := by
    intro γ m
    rw [X, pow_two, D.log_mul (hD γ m) (hD γ m)]; have := G.two_ne; field_simp; ring
  have hDS : ∀ γ m δ n, (m ≠ n ∨ γ ≠ δ) → D.toFun (trigS (G.q γ m) (G.q δ n)) =
      trigS (G.q γ m) (G.q δ n) *
        ((p * G.e β' l γ m / 2 - p * G.e β' l δ n / 2) * trigW (G.X γ m) (G.X δ n)) :=
    fun γ m δ n h => D.log_S (G.q_ne _ _) (G.q_ne _ _) (G.X_ne _ _ _ _ h) (hD _ _) (hD _ _)
  have hR : ∏ m ∈ Finset.univ.erase j, trigS (G.q (α + 1) j) (G.q (α + 1) m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm => trigS_ne (G.q_ne _ _) (G.q_ne _ _)
      (G.X_ne _ _ _ _ (Or.inl (Finset.ne_of_mem_erase hm).symm))
  change D.toFun (G.Fl α i j) = _
  unfold Fl Fc χ
  rw [D.log_mul (D.log_div hR
      (D.log_prod _ _ _ fun m _ => hDS _ _ _ _ (Or.inr (by omega)))
      (D.log_prod _ _ _ fun m hm => hDS _ _ _ _ (Or.inl (Finset.ne_of_mem_erase hm).symm)))
    (D.log_frac (G.X_sub_ne (Or.inr (by omega))) (hDX _ _) (hDX _ _))]
  have hs : ∀ a b w : K, (p * a / 2 - p * b / 2) * w = p / 2 * ((a - b) * w) := by
    intro _ _ _; ring
  simp only [hs, ← Finset.mul_sum, sF, X]
  ring

/-- **Bracket of one-site entries.** -/
lemma br_Lsite (α β : ℤ) (i j k l : Fin N) :
    G.B.br (G.Lsite α i j) (G.Lsite β k l) =
      G.Lsite α i j * G.Lsite β k l * (G.sF α i j (β + 1) l - G.sF β k l (α + 1) j) := by
  rw [G.Lsite_eq, G.Lsite_eq, G.B.leibniz_left, G.B.leibniz_right, G.B.leibniz_right,
    G.br_Θ (G.Fl_mem α i j) (G.Fl_mem β k l), G.br_PP,
    G.antisymm (G.P (α + 1) j) (G.Fl β k l), G.br_Fl_P, G.br_Fl_P]
  ring

/-! ### Reduction of the logarithmic derivatives -/

lemma sum_e (E : K) (β' γ : ℤ) (l : Fin N) (d : Fin N → K) :
    ∑ m, (E - G.e β' l γ m) * d m = E * ∑ m, d m - if γ ≡ β' [ZMOD ℓ] then d l else 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e
  by_cases h : γ ≡ β' [ZMOD ℓ] <;> simp [h, ite_mul]

lemma sum_e_erase (E : K) (β' γ : ℤ) (l j : Fin N) (d : Fin N → K) :
    ∑ m ∈ Finset.univ.erase j, (E - G.e β' l γ m) * d m =
      E * ∑ m ∈ Finset.univ.erase j, d m - if l ≠ j ∧ γ ≡ β' [ZMOD ℓ] then d l else 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e
  by_cases h : γ ≡ β' [ZMOD ℓ] <;> by_cases hl : l = j <;>
    simp [h, hl, ite_mul, Finset.mem_erase]

/-- The three contributions to `sF - sF`. -/
def part1 (α β : ℤ) (i j k l : Fin N) : K :=
  (if j = l then trigZ (G.X α i) (G.X (α + 1) j) - trigZ (G.X β k) (G.X (β + 1) l) else 0)
  + (if l ≠ j then (trigW (G.X (α + 1) j) (G.X (α + 1) l)
      - trigW (G.X (β + 1) l) (G.X (β + 1) j)) / 2 else 0)

def part2 (α β : ℤ) (j k l : Fin N) : K :=
  -(trigW (G.X (α + 1) j) (G.X (α + 2) l) / 2)
  + (if k = j then trigZ (G.X β k) (G.X (β + 1) l) else 0)

def part3 (α β : ℤ) (i j l : Fin N) : K :=
  -(if i = l then trigZ (G.X α i) (G.X (α + 1) j) else 0)
  + trigW (G.X (β + 1) l) (G.X (β + 2) j) / 2

lemma sF_sub_sF {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) (i j k l : Fin N) :
    G.sF α i j ((β : ℤ) + 1) l - G.sF β k l ((α : ℤ) + 1) j =
      (if α = β then G.part1 α β i j k l else 0)
      + (if β = (α + 1) % ℓ then G.part2 α β j k l else 0)
      + (if α = (β + 1) % ℓ then G.part3 α β i j l else 0) := by
  simp only [sF, G.sum_e, G.sum_e_erase]
  unfold e
  have c1 := GKLO.modEq_succ_iff (ℓ := ℓ) hα hβ
  have c1' : ((β : ℤ) + 1 ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ α = β :=
    (GKLO.modEq_succ_iff (ℓ := ℓ) hβ hα).trans eq_comm
  have c2 : ((α : ℤ) + 2 ≡ (β : ℤ) + 1 [ZMOD ℓ]) ↔ β = (α + 1) % ℓ := by
    rw [show (α : ℤ) + 2 = ((α : ℤ) + 1) + 1 by ring]
    exact (GKLO.modEq_add_one_iff _ _).trans (GKLO.modEq_iff_mod hα hβ)
  have c2' : ((β : ℤ) ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ β = (α + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (GKLO.modEq_iff_mod hα hβ)
  have c3 : ((α : ℤ) ≡ (β : ℤ) + 1 [ZMOD ℓ]) ↔ α = (β + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (GKLO.modEq_iff_mod hβ hα)
  have c3' : ((β : ℤ) + 2 ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ α = (β + 1) % ℓ := by
    rw [show (β : ℤ) + 2 = ((β : ℤ) + 1) + 1 by ring]
    exact (GKLO.modEq_add_one_iff _ _).trans (GKLO.modEq_iff_mod hβ hα)
  simp only [c1, c1', c2, c2', c3, c3']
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

/-! ### The three scalar identities -/

lemma I1 (α : ℤ) (i j k l : Fin N) :
    G.Lsite α i j * G.Lsite α k l * G.part1 α α i j k l =
      (G.X α k * (G.X α i - G.X α k)⁻¹ * G.Lsite α i j
        - G.X α i * (G.X α i - G.X α k)⁻¹ * G.Lsite α k j) * (G.Lsite α k l - G.Lsite α i l)
      - (G.X (α + 1) l * (G.X (α + 1) l - G.X (α + 1) j)⁻¹ * G.Lsite α i l * G.Lsite α k j
        - G.X (α + 1) j * (G.X (α + 1) j - G.X (α + 1) l)⁻¹ * G.Lsite α i j * G.Lsite α k l) := by
  simp only [G.Lsite_eq', part1, trigW, trigZ]
  have hxa : ∀ p q, G.X α p - G.X (α + 1) q ≠ 0 := fun p q => G.X_sub_ne (Or.inr (by omega))
  have h1 := hxa i j; have h2 := hxa k j; have h3 := hxa k l; have h4 := hxa i l
  have h0 := G.two_ne
  rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne j l with rfl | hjl
  · simp only [sub_self, inv_zero, if_true, ne_eq, not_true_eq_false, if_false]
    ring
  · have hx : G.X (α + 1) j - G.X (α + 1) l ≠ 0 := G.X_sub_ne (Or.inl hjl)
    have hx' : G.X (α + 1) l - G.X (α + 1) j ≠ 0 := G.X_sub_ne (Or.inl (Ne.symm hjl))
    simp only [sub_self, inv_zero, hjl, Ne.symm hjl, if_false, ne_eq, not_false_eq_true,
      if_true]
    field_simp
    ring
  · have ha : G.X α i - G.X α k ≠ 0 := G.X_sub_ne (Or.inl hik)
    simp only [sub_self, inv_zero, if_true, ne_eq, not_true_eq_false, if_false]
    field_simp
    ring
  · have ha : G.X α i - G.X α k ≠ 0 := G.X_sub_ne (Or.inl hik)
    have hx : G.X (α + 1) j - G.X (α + 1) l ≠ 0 := G.X_sub_ne (Or.inl hjl)
    have hx' : G.X (α + 1) l - G.X (α + 1) j ≠ 0 := G.X_sub_ne (Or.inl (Ne.symm hjl))
    simp only [hjl, Ne.symm hjl, if_false, ne_eq, not_false_eq_true, if_true]
    field_simp
    ring

/-- Shift relations between neighbouring nodes (`Q^{α+ℓ} = t Q^α`). -/
lemma shift_of_mod {α β : ℕ} (hα : α < ℓ) (h : β = (α + 1) % ℓ) :
    ∃ t : K, t ≠ 0 ∧ ∀ m, G.X ((α : ℤ) + 1) m = t * G.X β m ∧
      G.X ((α : ℤ) + 2) m = t * G.X ((β : ℤ) + 1) m := by
  by_cases hlt : α + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at h
    subst h
    refine ⟨1, one_ne_zero, fun m => ⟨?_, ?_⟩⟩
    · push_cast; rw [one_mul]
    · push_cast; rw [one_mul, show (α : ℤ) + 2 = (α : ℤ) + 1 + 1 by ring]
  · have hαℓ : α + 1 = ℓ := by omega
    rw [hαℓ, Nat.mod_self] at h
    subst h
    have hαℓ' : (α : ℤ) + 1 = 0 + ℓ := by push_cast; omega
    refine ⟨G.s ^ 2, pow_ne_zero 2 G.s_ne, fun m => ⟨?_, ?_⟩⟩
    · rw [hαℓ']; simp only [X, G.q_cyc, mul_pow]; simp
    · rw [show (α : ℤ) + 2 = 1 + ℓ by omega]; simp only [X, G.q_cyc, mul_pow]; simp

lemma I2 {α β : ℕ} (hα : α < ℓ) (h : β = (α + 1) % ℓ) (i j k l : Fin N) :
    G.Lsite α i j * G.Lsite β k l * G.part2 α β j k l =
      G.Lsite α i j * (G.X ((α : ℤ) + 1) k * (G.X ((α : ℤ) + 1) k - G.X ((α : ℤ) + 1) j)⁻¹ *
        (G.Lsite β k l - G.Lsite β j l) - G.Lsite β k l / 2) := by
  obtain ⟨t, ht0, ht⟩ := G.shift_of_mod hα h
  unfold part2
  generalize G.Lsite (α : ℤ) i j = La
  simp only [(ht _).1, (ht _).2, trigW_scale ht0, inv_scale t ht0]
  simp only [G.Lsite_eq', trigW, trigZ]
  have hy : ∀ p, G.X (β : ℤ) p - G.X ((β : ℤ) + 1) l ≠ 0 :=
    fun p => G.X_sub_ne (Or.inr (by omega))
  have hy' : ∀ p, G.X ((β : ℤ) + 1) l - G.X (β : ℤ) p ≠ 0 :=
    fun p => G.X_sub_ne (Or.inr (by omega))
  have h1 := hy k; have h2 := hy j; have h3 := hy' j
  have h0 := G.two_ne
  rcases eq_or_ne k j with rfl | hkj
  · simp only [sub_self, inv_zero, if_true]
    field_simp
    ring
  · have hb : G.X (β : ℤ) k - G.X (β : ℤ) j ≠ 0 := G.X_sub_ne (Or.inl hkj)
    simp only [hkj, if_false]
    field_simp
    ring

lemma I3 {α β : ℕ} (hβ : β < ℓ) (h : α = (β + 1) % ℓ) (i j k l : Fin N) :
    G.Lsite α i j * G.Lsite β k l * G.part3 α β i j l =
      -(G.Lsite β k l * (G.X α i * (G.X α i - G.X α l)⁻¹ * (G.Lsite α i j - G.Lsite α l j)
        - G.Lsite α i j / 2)) := by
  obtain ⟨t, ht0, ht⟩ := G.shift_of_mod hβ h
  unfold part3
  generalize G.Lsite (β : ℤ) k l = Lb
  simp only [(ht _).1, (ht _).2, trigW_scale ht0]
  simp only [G.Lsite_eq', trigW, trigZ]
  have hx : ∀ p, G.X (α : ℤ) p - G.X ((α : ℤ) + 1) j ≠ 0 :=
    fun p => G.X_sub_ne (Or.inr (by omega))
  have hx' : ∀ p, G.X ((α : ℤ) + 1) j - G.X (α : ℤ) p ≠ 0 :=
    fun p => G.X_sub_ne (Or.inr (by omega))
  have h1 := hx i; have h2 := hx l; have h3 := hx' l
  have h0 := G.two_ne
  rcases eq_or_ne i l with rfl | hil
  · simp only [sub_self, inv_zero, if_true]
    field_simp
    ring
  · have ha : G.X (α : ℤ) i - G.X (α : ℤ) l ≠ 0 := G.X_sub_ne (Or.inl hil)
    simp only [hil, if_false]
    field_simp
    ring

/-- **One-site bracket** (thesis eq. `Lops`), for sites `0 ≤ α, β < ℓ`. -/
lemma oneSite {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    G.B.brMat2 (G.Lnat α) (G.Lnat β) =
      (if α = β then rT (G.X α) * (G.Lnat α ⊗ₖ G.Lnat α)
          - (G.Lnat α ⊗ₖ G.Lnat α) * rlT (G.X ((α : ℤ) + 1)) else 0)
      + (if β = (α + 1) % ℓ then
          (G.Lnat α ⊗ₖ (1 : Matrix (Fin N) (Fin N) K))
            * (rbT (G.X ((α : ℤ) + 1))).submatrix Prod.swap Prod.swap
            * ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ G.Lnat β) else 0)
      - (if α = (β + 1) % ℓ then
          ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ G.Lnat β) * rbT (G.X α)
            * (G.Lnat α ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change G.B.br (G.Lsite α i j) (G.Lsite β k l) = _
  rw [G.br_Lsite, G.sF_sub_sF hα hβ]
  simp only [Matrix.add_apply, Matrix.sub_apply, GKLO.ite_entry, Lnat,
    rT_mul_kron_apply, kron_mul_rlT_apply, kron_rbT_kron_apply, kron_rbT_kron_apply']
  rw [mul_add, mul_add]
  have t1 : G.Lsite α i j * G.Lsite β k l * (if α = β then G.part1 α β i j k l else 0) =
      if α = β then
        (G.X α k * (G.X α i - G.X α k)⁻¹ * G.Lsite α i j
          - G.X α i * (G.X α i - G.X α k)⁻¹ * G.Lsite α k j) * (G.Lsite α k l - G.Lsite α i l)
        - (G.X ((α : ℤ) + 1) l * (G.X ((α : ℤ) + 1) l - G.X ((α : ℤ) + 1) j)⁻¹
            * G.Lsite α i l * G.Lsite α k j
          - G.X ((α : ℤ) + 1) j * (G.X ((α : ℤ) + 1) j - G.X ((α : ℤ) + 1) l)⁻¹
            * G.Lsite α i j * G.Lsite α k l)
      else 0 := by
    split_ifs with hab
    · subst hab; exact G.I1 α i j k l
    · simp
  have t2 : G.Lsite α i j * G.Lsite β k l *
      (if β = (α + 1) % ℓ then G.part2 α β j k l else 0) =
      if β = (α + 1) % ℓ then G.Lsite α i j * (G.X ((α : ℤ) + 1) k
        * (G.X ((α : ℤ) + 1) k - G.X ((α : ℤ) + 1) j)⁻¹
        * (G.Lsite β k l - G.Lsite β j l) - G.Lsite β k l / 2) else 0 := by
    split_ifs with h
    · exact G.I2 hα h i j k l
    · simp
  have t3 : G.Lsite α i j * G.Lsite β k l *
      (if α = (β + 1) % ℓ then G.part3 α β i j l else 0) =
      -(if α = (β + 1) % ℓ then G.Lsite β k l * (G.X α i * (G.X α i - G.X α l)⁻¹
        * (G.Lsite α i j - G.Lsite α l j) - G.Lsite α i j / 2) else 0) := by
    split_ifs with h
    · exact G.I3 hβ h i j k l
    · simp
  rw [t1, t2, t3]
  split_ifs <;> ring

/-! ### Composition over the sites -/

/-- Prefix products `L^{0+} ⋯ L^{γ-1,+}`. -/
def Apre (γ : ℕ) : Matrix (Fin N) (Fin N) K := seg G.Lnat 0 γ
/-- Suffix products `L^{γ+} ⋯ L^{ℓ-1,+}`. -/
def Ssuf (γ : ℕ) : Matrix (Fin N) (Fin N) K := seg G.Lnat γ (ℓ - γ)
/-- Dressing of a matrix on `ℂ^N ⊗ ℂ^N` by prefix and suffix products. -/
def Dr (γ : ℕ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  (G.Apre γ ⊗ₖ G.Apre γ) * X * (G.Ssuf γ ⊗ₖ G.Ssuf γ)

local notation "𝟙" => (1 : Matrix (Fin N) (Fin N) K)

lemma Apre_zero : G.Apre 0 = 1 := rfl
lemma Apre_succ (γ : ℕ) : G.Apre (γ + 1) = G.Apre γ * G.Lnat γ := by
  unfold Apre; rw [seg_succ', zero_add]
lemma Ssuf_eq {γ : ℕ} (h : γ < ℓ) : G.Ssuf γ = G.Lnat γ * G.Ssuf (γ + 1) := by
  unfold Ssuf; rw [show ℓ - γ = (ℓ - (γ + 1)) + 1 by omega, seg_succ]
lemma Ssuf_self : G.Ssuf ℓ = 1 := by simp [Ssuf]
lemma Ssuf_zero : G.Ssuf 0 = G.L := by simp [Ssuf, L]
lemma Apre_self : G.Apre ℓ = G.L := rfl

lemma Dr_comb (γ : ℕ) (W X Y Z : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    G.Dr γ W - G.Dr γ X + G.Dr γ Y - G.Dr γ Z = G.Dr γ (W - X + Y - Z) := by
  simp only [Dr, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

lemma s2_ne : G.s ^ 2 ≠ 0 := pow_ne_zero 2 G.s_ne

/-- `Q^ℓ = t Q^0`, so the `r`-matrices at node `ℓ` agree with those at node `0`. -/
lemma X_ℓ : G.X (ℓ : ℤ) = fun i => G.s ^ 2 * G.X 0 i := by
  funext i; simp only [X, ← mul_pow]; simpa using congrArg (· ^ 2) (G.q_cyc 0 i)

/-- The summand of the double sum, rewritten through the one-site bracket. -/
lemma term {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    (seg G.Lnat 0 α ⊗ₖ seg G.Lnat 0 β) * G.B.brMat2 (G.Lnat α) (G.Lnat β) *
      (seg G.Lnat (α + 1) (ℓ - α - 1) ⊗ₖ seg G.Lnat (β + 1) (ℓ - β - 1)) =
    (if α = β then G.Dr α (rT (G.X α)) - G.Dr (α + 1) (rlT (G.X ((α : ℤ) + 1))) else 0)
    + (if β = (α + 1) % ℓ then (G.Apre α ⊗ₖ G.Apre β) *
        ((G.Lnat α ⊗ₖ 𝟙) * (rbT (G.X ((α : ℤ) + 1))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat β)) * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) else 0)
    - (if α = (β + 1) % ℓ then (G.Apre α ⊗ₖ G.Apre β) *
        ((𝟙 ⊗ₖ G.Lnat β) * rbT (G.X α) * (G.Lnat α ⊗ₖ 𝟙))
          * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) else 0) := by
  rw [G.oneSite hα hβ, Nat.sub_sub, Nat.sub_sub]
  change (G.Apre α ⊗ₖ G.Apre β) * _ * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_ite, ite_mul,
    Matrix.mul_zero, Matrix.zero_mul]
  congr 2
  split_ifs with hab
  · subst hab
    simp only [Dr, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [G.Ssuf_eq hα, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    · rw [G.Apre_succ, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
  · rfl

lemma T3_inner {α : ℕ} (h : α + 1 < ℓ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre α ⊗ₖ G.Apre (α + 1)) * ((G.Lnat α ⊗ₖ 𝟙) * X * (𝟙 ⊗ₖ G.Lnat (α + 1)))
      * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (α + 1 + 1)) = G.Dr (α + 1) X := by
  unfold Dr
  rw [G.Ssuf_eq h, G.Apre_succ]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma T4_inner {β : ℕ} (h : β + 1 < ℓ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre (β + 1) ⊗ₖ G.Apre β) * ((𝟙 ⊗ₖ G.Lnat β) * X * (G.Lnat (β + 1) ⊗ₖ 𝟙))
      * (G.Ssuf (β + 1 + 1) ⊗ₖ G.Ssuf (β + 1)) = G.Dr (β + 1) X := by
  unfold Dr
  rw [G.Ssuf_eq h, G.Apre_succ β]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma T3_wrap {m : ℕ} (hm : ℓ = m + 1) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre m ⊗ₖ G.Apre 0) * ((G.Lnat m ⊗ₖ 𝟙) * X * (𝟙 ⊗ₖ G.Lnat 0))
      * (G.Ssuf (m + 1) ⊗ₖ G.Ssuf (0 + 1)) = (G.L ⊗ₖ 𝟙) * X * (𝟙 ⊗ₖ G.L) := by
  have h1 : G.Apre m * G.Lnat m = G.L := by rw [← G.Apre_succ, ← hm, G.Apre_self]
  have h2 : G.Lnat 0 * G.Ssuf (0 + 1) = G.L := by
    rw [← G.Ssuf_eq (by omega), G.Ssuf_zero]
  rw [← hm, G.Ssuf_self, G.Apre_zero]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one, h1]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, h2]

lemma T4_wrap {m : ℕ} (hm : ℓ = m + 1) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre 0 ⊗ₖ G.Apre m) * ((𝟙 ⊗ₖ G.Lnat m) * X * (G.Lnat 0 ⊗ₖ 𝟙))
      * (G.Ssuf (0 + 1) ⊗ₖ G.Ssuf (m + 1)) = (𝟙 ⊗ₖ G.L) * X * (G.L ⊗ₖ 𝟙) := by
  have h1 : G.Apre m * G.Lnat m = G.L := by rw [← G.Apre_succ, ← hm, G.Apre_self]
  have h2 : G.Lnat 0 * G.Ssuf (0 + 1) = G.L := by
    rw [← G.Ssuf_eq (by omega), G.Ssuf_zero]
  rw [← hm, G.Ssuf_self, G.Apre_zero]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one, h1]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, h2]

/-- Bracket of the total `L`-operator (thesis, Corollary after the Proposition on the
one-site `L`-operators):
`{L₁,L₂} = r⁰ L₁L₂ - L₁L₂ r̲⁰ + L₁ r̄⁰₂₁ L₂ - L₂ r̄⁰ L₁`. -/
theorem totalL_bracket :
    G.B.brMat G.L =
      rT (G.X 0) * (G.L ⊗ₖ G.L) - (G.L ⊗ₖ G.L) * rlT (G.X 0)
      + (G.L ⊗ₖ 𝟙) * (rbT (G.X 0)).submatrix Prod.swap Prod.swap * (𝟙 ⊗ₖ G.L)
      - (𝟙 ⊗ₖ G.L) * rbT (G.X 0) * (G.L ⊗ₖ 𝟙) := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    have hL : G.L = 1 := rfl
    rw [hL, Biderivation.brMat_eq, G.B.brMat2_one_left]
    simp only [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    exact (rT_identity (G.X 0) (G.X_inj 0)).symm
  obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Biderivation.brMat_eq, show G.L = seg G.Lnat 0 ℓ from rfl, G.B.brMat2_seg,
    show seg G.Lnat 0 ℓ = G.L from rfl]
  rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ =>
    G.term (Finset.mem_range.mp hα) (Finset.mem_range.mp hβ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- evaluate the Kronecker deltas
  rw [Finset.sum_congr rfl fun α hα => Finset.sum_ite_eq (Finset.range ℓ) α _,
    Finset.sum_congr rfl fun α hα => Finset.sum_ite_eq' (Finset.range ℓ) ((α + 1) % ℓ) _,
    Finset.sum_comm (s := Finset.range ℓ) (t := Finset.range ℓ)
      (f := fun α β => if α = (β + 1) % ℓ then _ else 0),
    Finset.sum_congr rfl fun β hβ => Finset.sum_ite_eq' (Finset.range ℓ) ((β + 1) % ℓ) _]
  have hmem : ∀ a, (a + 1) % ℓ ∈ Finset.range ℓ := fun a => Finset.mem_range.mpr (Nat.mod_lt _ hℓ)
  simp only [Finset.mem_range, hmem, ite_true]
  subst hm
  -- the three sums
  have e1 : (∑ x ∈ Finset.range (m + 1), if x < m + 1 then G.Dr x (rT (G.X x))
        - G.Dr (x + 1) (rlT (G.X ((x : ℤ) + 1))) else 0) =
      G.Dr 0 (rT (G.X 0)) + ∑ x ∈ Finset.range m, G.Dr (x + 1) (rT (G.X ((x : ℤ) + 1)))
        - (∑ x ∈ Finset.range m, G.Dr (x + 1) (rlT (G.X ((x : ℤ) + 1)))
          + G.Dr (m + 1) (rlT (G.X ((m : ℤ) + 1)))) := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.sum_sub_distrib,
      Finset.sum_range_succ', Finset.sum_range_succ (fun x => G.Dr (x + 1) _)]
    push_cast
    abel
  have e2 : (∑ x ∈ Finset.range (m + 1), (G.Apre x ⊗ₖ G.Apre ((x + 1) % (m + 1))) *
        ((G.Lnat x ⊗ₖ 𝟙) * (rbT (G.X ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat ((x + 1) % (m + 1)))) *
        (G.Ssuf (x + 1) ⊗ₖ G.Ssuf ((x + 1) % (m + 1) + 1))) =
      ∑ x ∈ Finset.range m,
        G.Dr (x + 1) ((rbT (G.X ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      + (G.L ⊗ₖ 𝟙) * (rbT (G.X ((m : ℤ) + 1))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.L) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (show x + 1 < m + 1 by omega)]
      exact G.T3_inner (by omega) _
    · rw [Nat.mod_self]
      exact G.T3_wrap rfl _
  have e3 : (∑ x ∈ Finset.range (m + 1), (G.Apre ((x + 1) % (m + 1)) ⊗ₖ G.Apre x) *
        ((𝟙 ⊗ₖ G.Lnat x) * rbT (G.X ((x + 1) % (m + 1) : ℕ))
          * (G.Lnat ((x + 1) % (m + 1)) ⊗ₖ 𝟙)) *
        (G.Ssuf ((x + 1) % (m + 1) + 1) ⊗ₖ G.Ssuf (x + 1))) =
      ∑ x ∈ Finset.range m, G.Dr (x + 1) (rbT (G.X ((x : ℤ) + 1)))
      + (𝟙 ⊗ₖ G.L) * rbT (G.X 0) * (G.L ⊗ₖ 𝟙) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (show x + 1 < m + 1 by omega), G.T4_inner (by omega)]
      push_cast; rfl
    · rw [Nat.mod_self]
      have := G.T4_wrap (m := m) rfl (rbT (G.X 0))
      simpa using this
  rw [e1, e2, e3]
  -- the boundary terms
  have hQ0 : ∀ X, G.Dr 0 X = X * (G.L ⊗ₖ G.L) := by
    intro X; simp [Dr, G.Apre_zero, G.Ssuf_zero]
  have hQℓ : ∀ X, G.Dr (m + 1) X = (G.L ⊗ₖ G.L) * X := by
    intro X; simp [Dr, G.Apre_self, G.Ssuf_self]
  have hcyc : G.X ((m : ℤ) + 1) = fun i => G.s ^ 2 * G.X 0 i := by
    have := G.X_ℓ; push_cast at this; exact this
  rw [hQ0, hQℓ, hcyc, rlT_scale _ G.s2_ne, rbT_scale _ G.s2_ne]
  -- the bulk terms cancel by the classical Yang–Baxter-type identity
  have hmid : ∑ x ∈ Finset.range m, G.Dr (x + 1) (rT (G.X ((x : ℤ) + 1)))
      - ∑ x ∈ Finset.range m, G.Dr (x + 1) (rlT (G.X ((x : ℤ) + 1)))
      + ∑ x ∈ Finset.range m,
          G.Dr (x + 1) ((rbT (G.X ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      - ∑ x ∈ Finset.range m, G.Dr (x + 1) (rbT (G.X ((x : ℤ) + 1))) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [G.Dr_comb, rT_identity _ (G.X_inj _)]
    simp [Dr]
  have key : ∑ x ∈ Finset.range m, G.Dr (x + 1) (rT (G.X ((x : ℤ) + 1))) =
      ∑ x ∈ Finset.range m, G.Dr (x + 1) (rlT (G.X ((x : ℤ) + 1)))
      - ∑ x ∈ Finset.range m,
          G.Dr (x + 1) ((rbT (G.X ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      + ∑ x ∈ Finset.range m, G.Dr (x + 1) (rbT (G.X ((x : ℤ) + 1))) := by
    rw [← sub_eq_zero, ← hmid]; abel
  rw [key]
  abel

/-- **Main theorem.** The Hamiltonians `H[n] = Tr L^n` of the trigonometric spin RS model are
mutually Poisson commuting. (`H[0] = N` is a constant and trivially central.) -/
theorem H_involutive (m k : ℕ) : G.B.br (G.H (m + 1)) (G.H (k + 1)) = 0 :=
  G.B.br_trace_pow_eq_zero G.L _ _ _ G.totalL_bracket (rT_identity (G.X 0) (G.X_inj 0)) m k

end TrigGKLO

end TrigGKLOSection

end SpinRS
