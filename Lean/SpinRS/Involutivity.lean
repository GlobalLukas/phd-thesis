/-
Involutivity of the Hamiltonians `H[n] = Tr L^n` of the rational spin
Ruijsenaars–Schneider model obtained from the GKLO representation of the
Coulomb branch of the necklace quiver (thesis, Chapter 4).  Fully proved; no `sorry`.

Structure of this file:

* §1  Abstract part.
  For a matrix `L` with entries in a commutative ring `A` carrying a bracket that is a
  derivation in each argument, a quadratic `r`-matrix bracket
      {L₁, L₂} = a L₁ L₂ - L₁ L₂ d + L₁ b₂₁ L₂ - L₂ b L₁
  with `a - d + b₂₁ - b = 0` implies `{Tr L^m, Tr L^n} = 0` (`br_trace_pow_eq_zero`).
  Also: Leibniz rules for `{X₁, Y₂}` of matrix products and the expansion of the bracket of
  an ordered product `L^{0}⋯L^{ℓ-1}` (`brMat2_seg`).

* §2  The rational `r`-matrices `r, r̄, r̲` of the thesis (eq. `ratMat`), the identity
      r + r̄₂₁ - r̄ - r̲ = 0                                   (`rMat_identity`)
  and closed formulas for the entries of `r L₁L₂`, `L₁L₂ r̲`, `L₁ r̄₂₁ L₂`, `L₂ r̄ L₁`.

* §3  The GKLO Poisson field (`GKLO`), the one-site and total `L`-operators,
  - the bracket of one-site entries via logarithmic derivatives (`br_Lsite`),
  - the one-site bracket (`oneSite`, thesis: Proposition on the one-site `L`-operators),
  - the bracket of the total `L`-operator (`totalL_bracket`, thesis: the Corollary after it),
  - the main theorem `H_involutive`.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Subfield.Basic

open Matrix
open scoped Kronecker

namespace SpinRS

/-! ## §1 Abstract part -/

section Abstract

variable {A : Type*} [CommRing A]

/-- An additive map `D : A → A` satisfying the Leibniz rule. -/
structure LeibnizMap (A : Type*) [CommRing A] where
  toFun : A → A
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  leibniz : ∀ x y, toFun (x * y) = x * toFun y + y * toFun x

namespace LeibnizMap

variable (D : LeibnizMap A)

/-- The underlying additive monoid homomorphism. -/
def toAddMonoidHom : A →+ A where
  toFun := D.toFun
  map_zero' := by
    have h := D.map_add 0 0
    simp only [add_zero] at h
    exact (add_eq_left.mp h.symm)
  map_add' := D.map_add

lemma map_zero : D.toFun 0 = 0 := D.toAddMonoidHom.map_zero

lemma map_one : D.toFun 1 = 0 := by
  have h := D.leibniz 1 1
  simp only [one_mul, mul_one] at h
  -- h : D 1 = D 1 + D 1
  have : D.toFun 1 + D.toFun 1 = D.toFun 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    D.toFun (∑ i ∈ s, f i) = ∑ i ∈ s, D.toFun (f i) :=
  _root_.map_sum D.toAddMonoidHom f s

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise application of `D` to a matrix. -/
def mat (M : Matrix n n A) : Matrix n n A := M.map D.toFun

lemma mat_mul (M N : Matrix n n A) : D.mat (M * N) = M * D.mat N + D.mat M * N := by
  ext i j
  change D.toFun ((M * N) i j) = _
  rw [Matrix.add_apply]
  simp only [Matrix.mul_apply]
  rw [D.map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.leibniz]
  simp only [mat, map_apply]
  ring

lemma mat_one : D.mat (1 : Matrix n n A) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [mat, D.map_one]
  · simp [mat, one_apply_ne h, D.map_zero]

lemma trace_mat (M : Matrix n n A) : D.toFun (trace M) = trace (D.mat M) := by
  simp [trace, D.map_sum, mat]

/-- Key lemma: `D (Tr (L^m L^k)) ` expressed through `D L`. -/
lemma trace_mat_pow_mul (L : Matrix n n A) :
    ∀ m k : ℕ, trace (D.mat (L ^ m) * L ^ k) = (m : A) * trace (L ^ (m + k - 1) * D.mat L)
  | 0, k => by simp [D.mat_one]
  | m + 1, k => by
    have hA : D.mat (L ^ m) * L * L ^ k = D.mat (L ^ m) * L ^ (k + 1) := by
      rw [Matrix.mul_assoc, ← pow_succ']
    rw [pow_succ, D.mat_mul, add_mul, trace_add, hA, trace_mat_pow_mul L m (k + 1)]
    have h1 : trace (L ^ m * D.mat L * L ^ k) = trace (L ^ (m + 1 + k - 1) * D.mat L) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
      congr 3; omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; rw [h1]; push_cast; ring
    · have h2 : m + (k + 1) - 1 = m + 1 + k - 1 := by omega
      rw [h1, h2]; push_cast; ring

/-- `D (Tr L^(m+1)) = (m+1) Tr (L^m D L)`. -/
lemma trace_pow_succ (L : Matrix n n A) (m : ℕ) :
    D.toFun (trace (L ^ (m + 1))) = ((m : A) + 1) * trace (L ^ m * D.mat L) := by
  have := D.trace_mat_pow_mul L (m + 1) 0
  rw [pow_zero, Matrix.mul_one] at this
  rw [D.trace_mat, this]; push_cast; ring_nf

end LeibnizMap

/-- A bracket on `A` which is a derivation in each argument (no antisymmetry or Jacobi
identity is needed for the argument below). -/
structure Biderivation (A : Type*) [CommRing A] where
  br : A → A → A
  add_left : ∀ x y z, br (x + y) z = br x z + br y z
  add_right : ∀ x y z, br x (y + z) = br x y + br x z
  leibniz_left : ∀ x y z, br (x * y) z = x * br y z + y * br x z
  leibniz_right : ∀ x y z, br x (y * z) = y * br x z + z * br x y

namespace Biderivation

variable (B : Biderivation A)

/-- `{·, y}` as a Leibniz map. -/
def left (y : A) : LeibnizMap A :=
  ⟨fun x => B.br x y, fun x x' => B.add_left x x' y, fun x x' => B.leibniz_left x x' y⟩

/-- `{x, ·}` as a Leibniz map. -/
def right (x : A) : LeibnizMap A :=
  ⟨fun y => B.br x y, B.add_right x, B.leibniz_right x⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix `{L₁, L₂}` on `n × n`, with entries `{L₁,L₂}_{(i,k),(j,l)} = {L_ij, L_kl}`. -/
def brMat (L : Matrix n n A) : Matrix (n × n) (n × n) A :=
  fun p q => B.br (L p.1 q.1) (L p.2 q.2)

/-- `{Tr L^(m+1), Tr L^(n+1)} = (m+1)(n+1) Tr₁₂ ((L^m ⊗ L^n) {L₁, L₂})`. -/
lemma br_trace_pow (L : Matrix n n A) (m k : ℕ) :
    B.br (trace (L ^ (m + 1))) (trace (L ^ (k + 1))) =
      ((m : A) + 1) * ((k : A) + 1) * trace (((L ^ m) ⊗ₖ (L ^ k)) * B.brMat L) := by
  have h1 := (B.left (trace (L ^ (k + 1)))).trace_pow_succ L m
  change B.br _ _ = _ at h1
  have h2 : ∀ i j, B.br (L i j) (trace (L ^ (k + 1))) =
      ((k : A) + 1) * trace (L ^ k * (B.right (L i j)).mat L) :=
    fun i j => (B.right (L i j)).trace_pow_succ L k
  have htr : ∀ (p : ℕ) (M : Matrix n n A), trace (L ^ p * M) = ∑ i, ∑ j, (L ^ p) i j * M j i := by
    intro p M; rfl
  rw [h1, htr]
  simp only [LeibnizMap.mat, map_apply, left]
  simp only [h2, htr, LeibnizMap.mat, map_apply, right]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, brMat,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Abstract involutivity.** If `{L₁,L₂} = a L₁L₂ - L₁L₂ d + L₁ b₂₁ L₂ - L₂ b L₁` with
`a - d + b₂₁ - b = 0`, then `{Tr L^(m+1), Tr L^(k+1)} = 0` for all `m k`. -/
theorem br_trace_pow_eq_zero (L : Matrix n n A) (a d b : Matrix (n × n) (n × n) A)
    (hL : B.brMat L = a * (L ⊗ₖ L) - (L ⊗ₖ L) * d
      + (L ⊗ₖ (1 : Matrix n n A)) * b.submatrix Prod.swap Prod.swap * ((1 : Matrix n n A) ⊗ₖ L)
      - ((1 : Matrix n n A) ⊗ₖ L) * b * (L ⊗ₖ (1 : Matrix n n A)))
    (hr : a - d + b.submatrix Prod.swap Prod.swap - b = 0) (m k : ℕ) :
    B.br (trace (L ^ (m + 1))) (trace (L ^ (k + 1))) = 0 := by
  rw [B.br_trace_pow, hL]
  set X := (L ^ m) ⊗ₖ (L ^ k)
  set Y := (L ^ (m + 1)) ⊗ₖ (L ^ (k + 1))
  set b₂₁ := b.submatrix Prod.swap Prod.swap
  have e1 : (L ⊗ₖ L) * X = Y := by
    simp only [X, Y, ← mul_kronecker_mul, ← pow_succ']
  have e2 : (1 ⊗ₖ L) * X * (L ⊗ₖ 1) = Y := by
    simp only [X, Y, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← pow_succ, ← pow_succ']
  have e3 : (L ⊗ₖ 1) * X * (1 ⊗ₖ L) = Y := by
    simp only [X, Y, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← pow_succ, ← pow_succ']
  have t1 : trace (X * (a * (L ⊗ₖ L))) = trace (Y * a) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, e1]
  have e1' : X * (L ⊗ₖ L) = Y := by
    simp only [X, Y, ← mul_kronecker_mul, ← pow_succ]
  have t2 : trace (X * ((L ⊗ₖ L) * d)) = trace (Y * d) := by
    rw [← Matrix.mul_assoc, e1']
  have t3 : trace (X * ((L ⊗ₖ 1) * b₂₁ * (1 ⊗ₖ L))) = trace (Y * b₂₁) := by
    rw [show X * ((L ⊗ₖ 1) * b₂₁ * (1 ⊗ₖ L)) = (X * ((L ⊗ₖ 1) * b₂₁)) * (1 ⊗ₖ L) by
      simp only [Matrix.mul_assoc], trace_mul_comm, ← e2]
    simp only [Matrix.mul_assoc]
  have t4 : trace (X * ((1 ⊗ₖ L) * b * (L ⊗ₖ 1))) = trace (Y * b) := by
    rw [show X * ((1 ⊗ₖ L) * b * (L ⊗ₖ 1)) = (X * ((1 ⊗ₖ L) * b)) * (L ⊗ₖ 1) by
      simp only [Matrix.mul_assoc], trace_mul_comm, ← e3]
    simp only [Matrix.mul_assoc]
  have : trace (X * (a * (L ⊗ₖ L) - (L ⊗ₖ L) * d + (L ⊗ₖ 1) * b₂₁ * (1 ⊗ₖ L)
      - (1 ⊗ₖ L) * b * (L ⊗ₖ 1))) = trace (Y * (a - d + b₂₁ - b)) := by
    simp only [Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, t1, t2, t3, t4]
  rw [this, hr, Matrix.mul_zero, trace_zero, mul_zero]

/-! ### Brackets of matrix products -/

/-- `{X₁, Y₂}` for two matrices: `{X₁,Y₂}_{(i,k),(j,l)} = {X_ij, Y_kl}`. -/
def brMat2 (X Y : Matrix n n A) : Matrix (n × n) (n × n) A :=
  fun p q => B.br (X p.1 q.1) (Y p.2 q.2)

lemma brMat_eq (L : Matrix n n A) : B.brMat L = B.brMat2 L L := rfl

lemma br_one_left (y : A) : B.br 1 y = 0 := (B.left y).map_one
lemma br_zero_left (y : A) : B.br 0 y = 0 := (B.left y).map_zero

lemma brMat2_one_left (Y : Matrix n n A) : B.brMat2 1 Y = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [brMat2, Matrix.zero_apply, Matrix.one_apply]
  split_ifs
  · exact B.br_one_left _
  · exact B.br_zero_left _

lemma brMat2_one_right (X : Matrix n n A) : B.brMat2 X 1 = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [brMat2, Matrix.zero_apply, Matrix.one_apply]
  split_ifs
  · exact (B.right _).map_one
  · exact (B.right _).map_zero

lemma brMat2_mul_left (X X' Y : Matrix n n A) :
    B.brMat2 (X * X') Y = (X ⊗ₖ 1) * B.brMat2 X' Y + B.brMat2 X Y * (X' ⊗ₖ 1) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h : B.br ((X * X') i j) (Y k l) =
      ∑ p, (X i p * B.br (X' p j) (Y k l) + X' p j * B.br (X i p) (Y k l)) := by
    rw [Matrix.mul_apply]
    exact ((B.left (Y k l)).map_sum _ _).trans
      (Finset.sum_congr rfl fun p _ => B.leibniz_left _ _ _)
  change B.br ((X * X') i j) (Y k l) = _
  rw [h, Matrix.add_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    brMat2, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

lemma sum_sum_ite_left (g : n → n → A) (i : n) :
    (∑ x, ∑ y, if i = x then g x y else 0) = ∑ y, g i y := by
  rw [Finset.sum_comm]; simp

lemma sum_sum_ite_right (g : n → n → A) (j : n) :
    (∑ x, ∑ y, if x = j then g x y else 0) = ∑ y, g j y := by
  rw [Finset.sum_comm]; simp

lemma brMat2_mul_right (X Y Y' : Matrix n n A) :
    B.brMat2 X (Y * Y') = (1 ⊗ₖ Y) * B.brMat2 X Y' + B.brMat2 X Y * (1 ⊗ₖ Y') := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h : B.br (X i j) ((Y * Y') k l) =
      ∑ q, (Y k q * B.br (X i j) (Y' q l) + Y' q l * B.br (X i j) (Y k q)) := by
    rw [Matrix.mul_apply]
    exact ((B.right (X i j)).map_sum _ _).trans
      (Finset.sum_congr rfl fun q _ => B.leibniz_right _ _ _)
  change B.br (X i j) ((Y * Y') k l) = _
  rw [h, Matrix.add_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    brMat2, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib]
  simp only [sum_sum_ite_left, sum_sum_ite_right]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

end Biderivation

/-! ### Ordered products of matrices -/

/-- `seg f a m = f a * f (a+1) * ⋯ * f (a+m-1)`. -/
def seg {n : Type*} [Fintype n] [DecidableEq n] (f : ℕ → Matrix n n A) : ℕ → ℕ → Matrix n n A
  | _, 0 => 1
  | a, m + 1 => f a * seg f (a + 1) m

section Seg

variable {n : Type*} [Fintype n] [DecidableEq n] (f : ℕ → Matrix n n A)

@[simp] lemma seg_zero (a : ℕ) : seg f a 0 = 1 := rfl

lemma seg_succ (a m : ℕ) : seg f a (m + 1) = f a * seg f (a + 1) m := rfl

lemma seg_succ' : ∀ a m : ℕ, seg f a (m + 1) = seg f a m * f (a + m)
  | a, 0 => by simp [seg]
  | a, m + 1 => by
    rw [seg_succ, seg_succ' (a + 1) m, seg_succ, Matrix.mul_assoc]
    congr 3; omega

end Seg

namespace Biderivation

variable (B : Biderivation A) {n : Type*} [Fintype n] [DecidableEq n]

lemma brMat2_seg_left (f : ℕ → Matrix n n A) (Y : Matrix n n A) : ∀ m : ℕ,
    B.brMat2 (seg f 0 m) Y = ∑ α ∈ Finset.range m,
      (seg f 0 α ⊗ₖ (1 : Matrix n n A)) * B.brMat2 (f α) Y *
        (seg f (α + 1) (m - α - 1) ⊗ₖ (1 : Matrix n n A))
  | 0 => by simp [B.brMat2_one_left]
  | m + 1 => by
    rw [seg_succ' f 0 m, B.brMat2_mul_left, brMat2_seg_left f Y m, Finset.sum_range_succ,
      Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun α hα => ?_
      have hα' : α < m := Finset.mem_range.mp hα
      rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
        show m + 1 - α - 1 = (m - α - 1) + 1 by omega, seg_succ' f (α + 1) (m - α - 1),
        show α + 1 + (m - α - 1) = 0 + m by omega]
    · simp [show m + 1 - m - 1 = 0 by omega, Matrix.mul_assoc]

lemma brMat2_seg_right (f : ℕ → Matrix n n A) (X : Matrix n n A) : ∀ m : ℕ,
    B.brMat2 X (seg f 0 m) = ∑ β ∈ Finset.range m,
      ((1 : Matrix n n A) ⊗ₖ seg f 0 β) * B.brMat2 X (f β) *
        ((1 : Matrix n n A) ⊗ₖ seg f (β + 1) (m - β - 1))
  | 0 => by simp [B.brMat2_one_right]
  | m + 1 => by
    rw [seg_succ' f 0 m, B.brMat2_mul_right, brMat2_seg_right f X m, Finset.sum_range_succ,
      Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun β hβ => ?_
      have hβ' : β < m := Finset.mem_range.mp hβ
      rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
        show m + 1 - β - 1 = (m - β - 1) + 1 by omega, seg_succ' f (β + 1) (m - β - 1),
        show β + 1 + (m - β - 1) = 0 + m by omega]
    · simp [show m + 1 - m - 1 = 0 by omega, Matrix.mul_assoc]

/-- Expansion of the bracket of two ordered products. -/
lemma brMat2_seg (f : ℕ → Matrix n n A) (m : ℕ) :
    B.brMat2 (seg f 0 m) (seg f 0 m) = ∑ α ∈ Finset.range m, ∑ β ∈ Finset.range m,
      (seg f 0 α ⊗ₖ seg f 0 β) * B.brMat2 (f α) (f β) *
        (seg f (α + 1) (m - α - 1) ⊗ₖ seg f (β + 1) (m - β - 1)) := by
  rw [B.brMat2_seg_left]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [B.brMat2_seg_right, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Biderivation

end Abstract

/-! ## §2 Rational `r`-matrices -/

section RMatrices

variable {K : Type*} [Field K] {N : ℕ}

/-- `r = ∑_{i≠j} (x_i - x_j)⁻¹ (e_ii - e_ij) ⊗ (e_jj - e_ji)`, written entrywise:
`r_{(i,k),(j,l)} = (x_i-x_k)⁻¹ ([j=i]-[j=k]) ([l=k]-[l=i])`. (The restriction `i ≠ k` is
automatic since `0⁻¹ = 0` in Lean.) -/
def rMat (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  (x p.1 - x p.2)⁻¹ * ((if q.1 = p.1 then 1 else 0) - (if q.1 = p.2 then 1 else 0)) *
    ((if q.2 = p.2 then 1 else 0) - (if q.2 = p.1 then 1 else 0))

/-- `r̄ = ∑_{i≠j} (x_i - x_j)⁻¹ (e_ii - e_ij) ⊗ e_jj`. -/
def rbarMat (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  (x p.1 - x p.2)⁻¹ * ((if q.1 = p.1 then 1 else 0) - (if q.1 = p.2 then 1 else 0)) *
    (if q.2 = p.2 then 1 else 0)

/-- `r̲ = ∑_{i≠j} (x_i - x_j)⁻¹ (e_ij ⊗ e_ji - e_ii ⊗ e_jj)`. -/
def rlowMat (x : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K := fun p q =>
  (x p.1 - x p.2)⁻¹ * ((if q.1 = p.2 then 1 else 0) * (if q.2 = p.1 then 1 else 0)
    - (if q.1 = p.1 then 1 else 0) * (if q.2 = p.2 then 1 else 0))

/-- The identity `r + r̄₂₁ - r̄ - r̲ = 0`, in the form `r - r̲ + r̄₂₁ - r̄ = 0` used in §1. -/
theorem rMat_identity (x : Fin N → K) :
    rMat x - rlowMat x + (rbarMat x).submatrix Prod.swap Prod.swap - rbarMat x = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply, Prod.swap_prod_mk,
    Matrix.zero_apply]
  simp only [rMat, rlowMat, rbarMat]
  have hx : (x k - x i)⁻¹ = -(x i - x k)⁻¹ := by rw [← neg_sub, inv_neg]
  rw [hx]
  split_ifs <;> ring

/-- The `r`-matrices only depend on differences of the `x_i`. -/
lemma rMat_add_const (x : Fin N → K) (c : K) : rMat (fun m => x m + c) = rMat x := by
  ext p q; simp [rMat]
lemma rbarMat_add_const (x : Fin N → K) (c : K) : rbarMat (fun m => x m + c) = rbarMat x := by
  ext p q; simp [rbarMat]
lemma rlowMat_add_const (x : Fin N → K) (c : K) : rlowMat (fun m => x m + c) = rlowMat x := by
  ext p q; simp [rlowMat]

section REntries

variable (x : Fin N → K) (A B : Matrix (Fin N) (Fin N) K) (i k j l : Fin N)

local macro "entry_simp" : tactic => `(tactic|
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, rMat, rbarMat, rlowMat,
    Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.one_apply, mul_sub, sub_mul, ite_mul,
    mul_ite, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    ite_self])

lemma rMat_mul_kron_apply : (rMat x * (A ⊗ₖ B)) (i, k) (j, l) =
    (x i - x k)⁻¹ * (A i j - A k j) * (B k l - B i l) := by
  entry_simp; ring

lemma kron_mul_rlowMat_apply : ((A ⊗ₖ B) * rlowMat x) (i, k) (j, l) =
    (x l - x j)⁻¹ * A i l * B k j - (x j - x l)⁻¹ * A i j * B k l := by
  entry_simp; ring

lemma kron_rbar_kron_apply :
    ((A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) * (rbarMat x).submatrix Prod.swap Prod.swap *
      ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B)) (i, k) (j, l) =
    (x k - x j)⁻¹ * A i j * (B k l - B j l) := by
  entry_simp; ring

lemma kron_rbar_kron_apply' :
    (((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B) * rbarMat x * (A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)))
      (i, k) (j, l) =
    (x i - x l)⁻¹ * B k l * (A i j - A l j) := by
  entry_simp; ring

end REntries

end RMatrices

/-! ## Leibniz maps on fields -/

section FieldLeibniz

variable {K : Type*} [Field K] (D : LeibnizMap K)

namespace LeibnizMap

lemma map_sub (x y : K) : D.toFun (x - y) = D.toFun x - D.toFun y :=
  D.toAddMonoidHom.map_sub x y

lemma map_neg (x : K) : D.toFun (-x) = - D.toFun x := D.toAddMonoidHom.map_neg x

lemma map_inv (x : K) : D.toFun x⁻¹ = -(x⁻¹ * x⁻¹) * D.toFun x := by
  by_cases hx : x = 0
  · subst hx; simp [D.map_zero]
  · have h := D.leibniz x x⁻¹
    rw [mul_inv_cancel₀ hx, D.map_one] at h
    have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    apply mul_left_cancel₀ hx
    linear_combination (-1 : K) * h + (x⁻¹ * D.toFun x) * e

lemma map_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → K)
    (hg : ∀ m ∈ s, g m ≠ 0) :
    D.toFun (∏ m ∈ s, g m) = (∏ m ∈ s, g m) * ∑ m ∈ s, D.toFun (g m) / g m := by
  induction s using Finset.induction_on with
  | empty => simp [D.map_one]
  | insert a s ha ih =>
    have ha0 : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, D.leibniz,
      ih (fun m hm => hg m (Finset.mem_insert_of_mem hm))]
    field_simp
    ring

/-- Logarithmic derivative of `Q / R / S`. -/
lemma map_div_div (Q R S a b c : K) (hR : R ≠ 0) (hS : S ≠ 0)
    (hQ : D.toFun Q = Q * a) (hR' : D.toFun R = R * b) (hS' : D.toFun S = S * c) :
    D.toFun (Q / R / S) = Q / R / S * (a - b - c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, D.leibniz, D.leibniz, D.map_inv, D.map_inv, hQ, hR', hS']
  field_simp
  ring

end LeibnizMap

end FieldLeibniz

/-! ## §3 The GKLO Poisson field and the spin RS Hamiltonians -/

section GKLO

/-- Data of the (η-deformed) GKLO representation of the necklace quiver with `ℓ` nodes of
rank `N` (thesis, Definition `def:ratDiffOps`): a field `K` with an antisymmetric bracket
that is a derivation in each argument, elements `φ_i^α, P_i^α` (`α ∈ ℤ`) satisfying the
cyclic relations and the log-canonical brackets, and the genericity assumption that
`φ_i^α ≠ φ_j^β` unless `(i,α) = (j,β)` (e.g. `K` a field of rational functions in
`η, φ_i^α (0 ≤ α < ℓ), P_i^α`). -/
structure GKLO (K : Type*) [Field K] (N ℓ : ℕ) where
  B : Biderivation K
  antisymm : ∀ x y, B.br x y = - B.br y x
  η : K
  φ : ℤ → Fin N → K
  P : ℤ → Fin N → K
  φ_cyc : ∀ α i, φ (α + ℓ) i = φ α i + η
  P_cyc : ∀ α i, P (α + ℓ) i = P α i
  br_φφ : ∀ α β i j, B.br (φ α i) (φ β j) = 0
  br_PP : ∀ α β i j, B.br (P α i) (P β j) = 0
  br_φP : ∀ α β i j, B.br (φ α i) (P β j) =
    if i = j ∧ α ≡ β [ZMOD ℓ] then P β j else 0
  φ_ne : ∀ α β i j, (i ≠ j ∨ α ≠ β) → φ α i - φ β j ≠ 0

namespace GKLO

variable {K : Type*} [Field K] {N ℓ : ℕ} (G : GKLO K N ℓ)

/-- `χ^α(z) = ∏_k (z - φ_k^α)`. -/
def χ (α : ℤ) (z : K) : K := ∏ k, (z - G.φ α k)

/-- The η-deformed positive monopole operator
`u_i^{α+} = P_i^α χ^{α+1}(φ_i^α) / ∏_{j≠i} (φ_i^α - φ_j^α)`. -/
def u (α : ℤ) (i : Fin N) : K :=
  G.P α i * G.χ (α + 1) (G.φ α i) / ∏ j ∈ Finset.univ.erase i, (G.φ α i - G.φ α j)

/-- One-site `L`-operator `L^{α+}_{ij} = u_j^{α+1,+} / (φ_j^{α+1} - φ_i^α)`. -/
def Lsite (α : ℤ) : Matrix (Fin N) (Fin N) K := fun i j =>
  G.u (α + 1) j / (G.φ (α + 1) j - G.φ α i)

/-- `L^{α+}` for `α : ℕ`. -/
abbrev Lnat (α : ℕ) : Matrix (Fin N) (Fin N) K := G.Lsite α

/-- Total `L`-operator `L = L^{0+} L^{1+} ⋯ L^{ℓ-1,+}`. -/
def L : Matrix (Fin N) (Fin N) K := seg G.Lnat 0 ℓ

/-- The Hamiltonians `H[n] = Tr L^n`. -/
def H (n : ℕ) : K := trace (G.L ^ n)

/-! ### Factorization of the entries -/

/-- `φ`-dependent part of `u_j^{α+1,+}`. -/
def Fc (α : ℤ) (j : Fin N) : K :=
  G.χ (α + 2) (G.φ (α + 1) j) / ∏ m ∈ Finset.univ.erase j, (G.φ (α + 1) j - G.φ (α + 1) m)

/-- `φ`-dependent part of `L^{α+}_{ij}`. -/
def Fl (α : ℤ) (i j : Fin N) : K := G.Fc α j / (G.φ (α + 1) j - G.φ α i)

lemma Lsite_eq (α : ℤ) (i j : Fin N) : G.Lsite α i j = G.P (α + 1) j * G.Fl α i j := by
  simp only [Lsite, u, Fl, Fc, show α + 1 + 1 = α + 2 by ring]
  ring

lemma Lsite_eq' (α : ℤ) (i j : Fin N) :
    G.Lsite α i j = G.P (α + 1) j * G.Fc α j / (G.φ (α + 1) j - G.φ α i) := by
  rw [Lsite_eq, Fl]; ring

/-! ### Functions of the `φ`'s Poisson commute -/

/-- The subfield generated by all `φ_i^α`. -/
def Φ : Subfield K := Subfield.closure (Set.range fun p : ℤ × Fin N => G.φ p.1 p.2)

lemma φ_mem (γ : ℤ) (m : Fin N) : G.φ γ m ∈ G.Φ := Subfield.subset_closure ⟨(γ, m), rfl⟩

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

lemma br_Φ {F F' : K} (hF : F ∈ G.Φ) (hF' : F' ∈ G.Φ) : G.B.br F F' = 0 := by
  have h1 : ∀ γ m, G.B.br (G.φ γ m) F' = 0 := by
    intro γ m
    have : G.Φ ≤ G.annR (G.φ γ m) :=
      Subfield.closure_le.mpr (by rintro _ ⟨⟨δ, n⟩, rfl⟩; exact G.br_φφ γ δ m n)
    exact this hF'
  have : G.Φ ≤ G.annL F' := Subfield.closure_le.mpr (by rintro _ ⟨⟨γ, m⟩, rfl⟩; exact h1 γ m)
  exact this hF

lemma Fl_mem (α : ℤ) (i j : Fin N) : G.Fl α i j ∈ G.Φ := by
  unfold Fl Fc χ
  refine div_mem (div_mem (prod_mem fun k _ => sub_mem (G.φ_mem _ _) (G.φ_mem _ _))
    (prod_mem fun k _ => sub_mem (G.φ_mem _ _) (G.φ_mem _ _))) (sub_mem (G.φ_mem _ _) (G.φ_mem _ _))

/-! ### Bracket of one-site entries -/

/-- `{φ_m^γ, P_l^{β'}} = P_l^{β'} e_{β',l}(γ,m)`. -/
def e (_G : GKLO K N ℓ) (β' : ℤ) (l : Fin N) (γ : ℤ) (m : Fin N) : K :=
  if m = l ∧ γ ≡ β' [ZMOD ℓ] then 1 else 0

lemma br_φ_P (γ β' : ℤ) (m l : Fin N) :
    G.B.br (G.φ γ m) (G.P β' l) = G.P β' l * G.e β' l γ m := by
  rw [G.br_φP]; unfold e; split_ifs <;> simp

/-- Logarithmic derivative of `Fl α i j` in the direction `{·, P_l^{β'}}`. -/
def sF (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) : K :=
  ∑ m, (G.e β' l (α + 1) j - G.e β' l (α + 2) m) / (G.φ (α + 1) j - G.φ (α + 2) m)
  - ∑ m ∈ Finset.univ.erase j,
      (G.e β' l (α + 1) j - G.e β' l (α + 1) m) / (G.φ (α + 1) j - G.φ (α + 1) m)
  - (G.e β' l (α + 1) j - G.e β' l α i) / (G.φ (α + 1) j - G.φ α i)

lemma br_Fl_P (α : ℤ) (i j : Fin N) (β' : ℤ) (l : Fin N) :
    G.B.br (G.Fl α i j) (G.P β' l) = G.P β' l * G.Fl α i j * G.sF α i j β' l := by
  set D := G.B.left (G.P β' l) with hDdef
  have hD : ∀ γ m, D.toFun (G.φ γ m) = G.P β' l * G.e β' l γ m :=
    fun γ m => G.br_φ_P γ β' m l
  have hDsub : ∀ γ m γ' m', D.toFun (G.φ γ m - G.φ γ' m') =
      G.P β' l * (G.e β' l γ m - G.e β' l γ' m') := by
    intro γ m γ' m'; rw [D.map_sub, hD, hD]; ring
  have hne1 : ∀ m ∈ (Finset.univ : Finset (Fin N)), G.φ (α + 1) j - G.φ (α + 2) m ≠ 0 :=
    fun m _ => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have hne2 : ∀ m ∈ Finset.univ.erase j, G.φ (α + 1) j - G.φ (α + 1) m ≠ 0 :=
    fun m hm => G.φ_ne _ _ _ _ (Or.inl (Finset.ne_of_mem_erase hm).symm)
  have hne3 : G.φ (α + 1) j - G.φ α i ≠ 0 := G.φ_ne _ _ _ _ (Or.inr (by omega))
  have hR : ∏ m ∈ Finset.univ.erase j, (G.φ (α + 1) j - G.φ (α + 1) m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne2
  change D.toFun (G.Fl α i j) = _
  unfold Fl Fc χ
  rw [D.map_div_div _ _ _
    (∑ m, G.P β' l * (G.e β' l (α + 1) j - G.e β' l (α + 2) m) / (G.φ (α + 1) j - G.φ (α + 2) m))
    (∑ m ∈ Finset.univ.erase j,
      G.P β' l * (G.e β' l (α + 1) j - G.e β' l (α + 1) m) / (G.φ (α + 1) j - G.φ (α + 1) m))
    (G.P β' l * (G.e β' l (α + 1) j - G.e β' l α i) / (G.φ (α + 1) j - G.φ α i))
    hR hne3 ?_ ?_ ?_]
  · unfold sF
    simp only [mul_div_assoc, ← Finset.mul_sum]
    ring
  · rw [D.map_prod _ _ hne1]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [hDsub]
  · rw [D.map_prod _ _ hne2]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [hDsub]
  · rw [hDsub]; field_simp

/-- **Bracket of one-site entries.** -/
lemma br_Lsite (α β : ℤ) (i j k l : Fin N) :
    G.B.br (G.Lsite α i j) (G.Lsite β k l) =
      G.Lsite α i j * G.Lsite β k l * (G.sF α i j (β + 1) l - G.sF β k l (α + 1) j) := by
  rw [G.Lsite_eq, G.Lsite_eq, G.B.leibniz_left, G.B.leibniz_right, G.B.leibniz_right,
    G.br_Φ (G.Fl_mem α i j) (G.Fl_mem β k l), G.br_PP,
    G.antisymm (G.P (α + 1) j) (G.Fl β k l), G.br_Fl_P, G.br_Fl_P]
  ring

/-! ### Reduction of the logarithmic derivatives -/

lemma sum_e (E : K) (β' γ : ℤ) (l : Fin N) (d : Fin N → K) :
    ∑ m, (E - G.e β' l γ m) / d m =
      E * ∑ m, (d m)⁻¹ - if γ ≡ β' [ZMOD ℓ] then (d l)⁻¹ else 0 := by
  have h0 : ∀ m, (E - G.e β' l γ m) / d m = E * (d m)⁻¹ - G.e β' l γ m * (d m)⁻¹ :=
    fun m => by ring
  simp only [h0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e
  by_cases h : γ ≡ β' [ZMOD ℓ] <;> simp [h, ite_mul]

lemma sum_e_erase (E : K) (β' γ : ℤ) (l j : Fin N) (d : Fin N → K) :
    ∑ m ∈ Finset.univ.erase j, (E - G.e β' l γ m) / d m =
      E * ∑ m ∈ Finset.univ.erase j, (d m)⁻¹ -
        if l ≠ j ∧ γ ≡ β' [ZMOD ℓ] then (d l)⁻¹ else 0 := by
  have h0 : ∀ m, (E - G.e β' l γ m) / d m = E * (d m)⁻¹ - G.e β' l γ m * (d m)⁻¹ :=
    fun m => by ring
  simp only [h0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  unfold e
  by_cases h : γ ≡ β' [ZMOD ℓ] <;> by_cases hl : l = j <;>
    simp [h, hl, ite_mul, Finset.mem_erase]

lemma modEq_succ_iff {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) :
    ((a : ℤ) + 1 ≡ (b : ℤ) + 1 [ZMOD ℓ]) ↔ a = b := by
  constructor
  · intro h
    have h' := Int.ModEq.add_right_cancel' 1 h
    unfold Int.ModEq at h'
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
    exact_mod_cast h'
  · rintro rfl; rfl

lemma modEq_add_one_iff (a b : ℤ) :
    (a + 1 ≡ b + 1 [ZMOD ℓ]) ↔ (a ≡ b [ZMOD ℓ]) :=
  ⟨Int.ModEq.add_right_cancel' 1, Int.ModEq.add_right 1⟩

lemma modEq_iff_mod {a b : ℕ} (ha : a < ℓ) (hb : b < ℓ) :
    ((a : ℤ) + 1 ≡ (b : ℤ) [ZMOD ℓ]) ↔ b = (a + 1) % ℓ := by
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt (a := (b : ℤ)) (by omega) (by omega),
    show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, ← Int.natCast_mod]
  constructor
  · intro h; exact_mod_cast h.symm
  · intro h; rw [h]

/-- The three contributions to `sF - sF`. -/
def part1 (α β : ℤ) (i j k l : Fin N) : K :=
  (if j = l then (G.φ (β + 1) l - G.φ β k)⁻¹ - (G.φ (α + 1) j - G.φ α i)⁻¹ else 0)
  + (if l ≠ j then (G.φ (α + 1) j - G.φ (α + 1) l)⁻¹ - (G.φ (β + 1) l - G.φ (β + 1) j)⁻¹
    else 0)

def part2 (α β : ℤ) (j k l : Fin N) : K :=
  -(G.φ (α + 1) j - G.φ (α + 2) l)⁻¹ - (if k = j then (G.φ (β + 1) l - G.φ β k)⁻¹ else 0)

def part3 (α β : ℤ) (i j l : Fin N) : K :=
  (if i = l then (G.φ (α + 1) j - G.φ α i)⁻¹ else 0) + (G.φ (β + 1) l - G.φ (β + 2) j)⁻¹

lemma sF_sub_sF {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) (i j k l : Fin N) :
    G.sF α i j ((β : ℤ) + 1) l - G.sF β k l ((α : ℤ) + 1) j =
      (if α = β then G.part1 α β i j k l else 0)
      + (if β = (α + 1) % ℓ then G.part2 α β j k l else 0)
      + (if α = (β + 1) % ℓ then G.part3 α β i j l else 0) := by
  simp only [sF, G.sum_e, G.sum_e_erase]
  unfold e
  have c1 := modEq_succ_iff (ℓ := ℓ) hα hβ
  have c1' : ((β : ℤ) + 1 ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ α = β :=
    (modEq_succ_iff (ℓ := ℓ) hβ hα).trans eq_comm
  have c2 : ((α : ℤ) + 2 ≡ (β : ℤ) + 1 [ZMOD ℓ]) ↔ β = (α + 1) % ℓ := by
    rw [show (α : ℤ) + 2 = ((α : ℤ) + 1) + 1 by ring]
    exact (modEq_add_one_iff _ _).trans (modEq_iff_mod hα hβ)
  have c2' : ((β : ℤ) ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ β = (α + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (modEq_iff_mod hα hβ)
  have c3 : ((α : ℤ) ≡ (β : ℤ) + 1 [ZMOD ℓ]) ↔ α = (β + 1) % ℓ :=
    (⟨Int.ModEq.symm, Int.ModEq.symm⟩ : _ ↔ _).trans (modEq_iff_mod hβ hα)
  have c3' : ((β : ℤ) + 2 ≡ (α : ℤ) + 1 [ZMOD ℓ]) ↔ α = (β + 1) % ℓ := by
    rw [show (β : ℤ) + 2 = ((β : ℤ) + 1) + 1 by ring]
    exact (modEq_add_one_iff _ _).trans (modEq_iff_mod hβ hα)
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
      (G.φ α i - G.φ α k)⁻¹ * (G.Lsite α i j - G.Lsite α k j) * (G.Lsite α k l - G.Lsite α i l)
      - ((G.φ (α + 1) l - G.φ (α + 1) j)⁻¹ * G.Lsite α i l * G.Lsite α k j
        - (G.φ (α + 1) j - G.φ (α + 1) l)⁻¹ * G.Lsite α i j * G.Lsite α k l) := by
  simp only [G.Lsite_eq', part1]
  have hxa : ∀ p q, G.φ (α + 1) q - G.φ α p ≠ 0 :=
    fun p q => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have h1 := hxa i j; have h2 := hxa k j; have h3 := hxa k l; have h4 := hxa i l
  rcases eq_or_ne i k with rfl | hik <;> rcases eq_or_ne j l with rfl | hjl
  · simp only [sub_self, inv_zero, if_true, ne_eq, not_true_eq_false, if_false]
    ring
  · have hx : G.φ (α + 1) j - G.φ (α + 1) l ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hjl)
    have hx' : G.φ (α + 1) l - G.φ (α + 1) j ≠ 0 := G.φ_ne _ _ _ _ (Or.inl (Ne.symm hjl))
    simp only [sub_self, inv_zero, hjl, Ne.symm hjl, if_false, ne_eq, not_false_eq_true,
      if_true]
    field_simp
    ring
  · have ha : G.φ α i - G.φ α k ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hik)
    simp only [sub_self, inv_zero, if_true, ne_eq, not_true_eq_false, if_false]
    field_simp
    ring
  · have ha : G.φ α i - G.φ α k ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hik)
    have hx : G.φ (α + 1) j - G.φ (α + 1) l ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hjl)
    have hx' : G.φ (α + 1) l - G.φ (α + 1) j ≠ 0 := G.φ_ne _ _ _ _ (Or.inl (Ne.symm hjl))
    simp only [hjl, Ne.symm hjl, if_false, ne_eq, not_false_eq_true, if_true]
    field_simp
    ring

/-- Shift relations between neighbouring nodes. -/
lemma shift_of_mod {α β : ℕ} (hα : α < ℓ) (h : β = (α + 1) % ℓ) :
    ∃ t : K, ∀ m, G.φ ((α : ℤ) + 1) m = G.φ β m + t ∧
      G.φ ((α : ℤ) + 2) m = G.φ ((β : ℤ) + 1) m + t := by
  by_cases hlt : α + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hlt] at h
    subst h
    refine ⟨0, fun m => ⟨?_, ?_⟩⟩
    · push_cast; rw [add_zero]
    · push_cast; rw [add_zero, show (α : ℤ) + 2 = (α : ℤ) + 1 + 1 by ring]
  · have hαℓ : α + 1 = ℓ := by omega
    rw [hαℓ, Nat.mod_self] at h
    subst h
    have hαℓ' : (α : ℤ) + 1 = 0 + ℓ := by push_cast; omega
    refine ⟨G.η, fun m => ⟨?_, ?_⟩⟩
    · rw [hαℓ']; simpa using G.φ_cyc 0 m
    · rw [show (α : ℤ) + 2 = 1 + ℓ by omega]; simpa using G.φ_cyc 1 m

lemma I2 {α β : ℕ} (hα : α < ℓ) (h : β = (α + 1) % ℓ) (i j k l : Fin N) :
    G.Lsite α i j * G.Lsite β k l * G.part2 α β j k l =
      (G.φ ((α : ℤ) + 1) k - G.φ ((α : ℤ) + 1) j)⁻¹ * G.Lsite α i j *
        (G.Lsite β k l - G.Lsite β j l) := by
  obtain ⟨t, ht⟩ := G.shift_of_mod hα h
  unfold part2
  generalize G.Lsite (α : ℤ) i j = La
  simp only [G.Lsite_eq', (ht _).1, (ht _).2, add_sub_add_right_eq_sub]
  have hy : ∀ p, G.φ ((β : ℤ) + 1) l - G.φ β p ≠ 0 :=
    fun p => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have hy' : ∀ p, G.φ β p - G.φ ((β : ℤ) + 1) l ≠ 0 :=
    fun p => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have h1 := hy k; have h2 := hy j; have h3 := hy' j
  rcases eq_or_ne k j with rfl | hkj
  · simp only [sub_self, inv_zero, if_true]
    field_simp
    ring
  · have hb : G.φ β k - G.φ β j ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hkj)
    simp only [hkj, if_false]
    field_simp
    ring

lemma I3 {α β : ℕ} (hβ : β < ℓ) (h : α = (β + 1) % ℓ) (i j k l : Fin N) :
    G.Lsite α i j * G.Lsite β k l * G.part3 α β i j l =
      -((G.φ α i - G.φ α l)⁻¹ * G.Lsite β k l * (G.Lsite α i j - G.Lsite α l j)) := by
  obtain ⟨t, ht⟩ := G.shift_of_mod hβ h
  unfold part3
  generalize G.Lsite (β : ℤ) k l = Lb
  simp only [G.Lsite_eq', (ht _).1, (ht _).2, add_sub_add_right_eq_sub]
  have hx : ∀ p, G.φ ((α : ℤ) + 1) j - G.φ α p ≠ 0 :=
    fun p => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have hx' : ∀ p, G.φ α p - G.φ ((α : ℤ) + 1) j ≠ 0 :=
    fun p => G.φ_ne _ _ _ _ (Or.inr (by omega))
  have h1 := hx i; have h2 := hx l; have h3 := hx' l
  rcases eq_or_ne i l with rfl | hil
  · simp only [sub_self, inv_zero, if_true]
    field_simp
    ring
  · have ha : G.φ α i - G.φ α l ≠ 0 := G.φ_ne _ _ _ _ (Or.inl hil)
    simp only [hil, if_false]
    field_simp
    ring

omit [Field K] in
lemma ite_entry {R : Type*} [Zero R] {m n : Type*} (c : Prop) [Decidable c] (M : Matrix m n R)
    (p : m) (q : n) : (if c then M else 0) p q = if c then M p q else 0 := by
  split_ifs <;> rfl

/-- **One-site bracket** (thesis: Proposition on the one-site `L`-operators), for sites
`0 ≤ α, β < ℓ`. -/
lemma oneSite {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    G.B.brMat2 (G.Lnat α) (G.Lnat β) =
      (if α = β then rMat (G.φ α) * (G.Lnat α ⊗ₖ G.Lnat α)
          - (G.Lnat α ⊗ₖ G.Lnat α) * rlowMat (G.φ ((α : ℤ) + 1)) else 0)
      + (if β = (α + 1) % ℓ then
          (G.Lnat α ⊗ₖ (1 : Matrix (Fin N) (Fin N) K))
            * (rbarMat (G.φ ((α : ℤ) + 1))).submatrix Prod.swap Prod.swap
            * ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ G.Lnat β) else 0)
      - (if α = (β + 1) % ℓ then
          ((1 : Matrix (Fin N) (Fin N) K) ⊗ₖ G.Lnat β) * rbarMat (G.φ α)
            * (G.Lnat α ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)) else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change G.B.br (G.Lsite α i j) (G.Lsite β k l) = _
  rw [G.br_Lsite, G.sF_sub_sF hα hβ]
  simp only [Matrix.add_apply, Matrix.sub_apply, ite_entry, Lnat,
    rMat_mul_kron_apply, kron_mul_rlowMat_apply, kron_rbar_kron_apply, kron_rbar_kron_apply']
  rw [mul_add, mul_add]
  have t1 : G.Lsite α i j * G.Lsite β k l * (if α = β then G.part1 α β i j k l else 0) =
      if α = β then (G.φ α i - G.φ α k)⁻¹ * (G.Lsite α i j - G.Lsite α k j)
          * (G.Lsite α k l - G.Lsite α i l)
        - ((G.φ ((α : ℤ) + 1) l - G.φ ((α : ℤ) + 1) j)⁻¹ * G.Lsite α i l * G.Lsite α k j
          - (G.φ ((α : ℤ) + 1) j - G.φ ((α : ℤ) + 1) l)⁻¹ * G.Lsite α i j * G.Lsite α k l)
      else 0 := by
    split_ifs with hab
    · subst hab; exact G.I1 α i j k l
    · simp
  have t2 : G.Lsite α i j * G.Lsite β k l *
      (if β = (α + 1) % ℓ then G.part2 α β j k l else 0) =
      if β = (α + 1) % ℓ then (G.φ ((α : ℤ) + 1) k - G.φ ((α : ℤ) + 1) j)⁻¹
        * G.Lsite α i j * (G.Lsite β k l - G.Lsite β j l) else 0 := by
    split_ifs with h
    · exact G.I2 hα h i j k l
    · simp
  have t3 : G.Lsite α i j * G.Lsite β k l *
      (if α = (β + 1) % ℓ then G.part3 α β i j l else 0) =
      -(if α = (β + 1) % ℓ then (G.φ α i - G.φ α l)⁻¹ * G.Lsite β k l
        * (G.Lsite α i j - G.Lsite α l j) else 0) := by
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
def Q (γ : ℕ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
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

lemma Q_comb (γ : ℕ) (W X Y Z : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    G.Q γ W - G.Q γ X + G.Q γ Y - G.Q γ Z = G.Q γ (W - X + Y - Z) := by
  simp only [Q, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

/-- The `r`-matrices at node `ℓ` agree with those at node `0`. -/
lemma φ_ℓ : G.φ (ℓ : ℤ) = fun i => G.φ 0 i + G.η := by
  funext i; simpa using G.φ_cyc 0 i

/-- The summand of the double sum, rewritten through the one-site bracket. -/
lemma term {α β : ℕ} (hα : α < ℓ) (hβ : β < ℓ) :
    (seg G.Lnat 0 α ⊗ₖ seg G.Lnat 0 β) * G.B.brMat2 (G.Lnat α) (G.Lnat β) *
      (seg G.Lnat (α + 1) (ℓ - α - 1) ⊗ₖ seg G.Lnat (β + 1) (ℓ - β - 1)) =
    (if α = β then G.Q α (rMat (G.φ α)) - G.Q (α + 1) (rlowMat (G.φ ((α : ℤ) + 1))) else 0)
    + (if β = (α + 1) % ℓ then (G.Apre α ⊗ₖ G.Apre β) *
        ((G.Lnat α ⊗ₖ 𝟙) * (rbarMat (G.φ ((α : ℤ) + 1))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat β)) * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) else 0)
    - (if α = (β + 1) % ℓ then (G.Apre α ⊗ₖ G.Apre β) *
        ((𝟙 ⊗ₖ G.Lnat β) * rbarMat (G.φ α) * (G.Lnat α ⊗ₖ 𝟙))
          * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) else 0) := by
  rw [G.oneSite hα hβ, Nat.sub_sub, Nat.sub_sub]
  change (G.Apre α ⊗ₖ G.Apre β) * _ * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (β + 1)) = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_ite, ite_mul,
    Matrix.mul_zero, Matrix.zero_mul]
  congr 2
  split_ifs with hab
  · subst hab
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [G.Ssuf_eq hα, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
    · rw [G.Apre_succ, mul_kronecker_mul]; simp only [Matrix.mul_assoc]
  · rfl

lemma T3_inner {α : ℕ} (h : α + 1 < ℓ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre α ⊗ₖ G.Apre (α + 1)) * ((G.Lnat α ⊗ₖ 𝟙) * X * (𝟙 ⊗ₖ G.Lnat (α + 1)))
      * (G.Ssuf (α + 1) ⊗ₖ G.Ssuf (α + 1 + 1)) = G.Q (α + 1) X := by
  unfold Q
  rw [G.Ssuf_eq h, G.Apre_succ]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, Matrix.one_mul]

lemma T4_inner {β : ℕ} (h : β + 1 < ℓ) (X : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    (G.Apre (β + 1) ⊗ₖ G.Apre β) * ((𝟙 ⊗ₖ G.Lnat β) * X * (G.Lnat (β + 1) ⊗ₖ 𝟙))
      * (G.Ssuf (β + 1 + 1) ⊗ₖ G.Ssuf (β + 1)) = G.Q (β + 1) X := by
  unfold Q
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
      rMat (G.φ 0) * (G.L ⊗ₖ G.L) - (G.L ⊗ₖ G.L) * rlowMat (G.φ 0)
      + (G.L ⊗ₖ 𝟙) * (rbarMat (G.φ 0)).submatrix Prod.swap Prod.swap * (𝟙 ⊗ₖ G.L)
      - (𝟙 ⊗ₖ G.L) * rbarMat (G.φ 0) * (G.L ⊗ₖ 𝟙) := by
  rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
  · subst hℓ
    have hL : G.L = 1 := rfl
    rw [hL, Biderivation.brMat_eq, G.B.brMat2_one_left]
    simp only [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
    exact (rMat_identity (G.φ 0)).symm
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
  have e1 : (∑ x ∈ Finset.range (m + 1), if x < m + 1 then G.Q x (rMat (G.φ x))
        - G.Q (x + 1) (rlowMat (G.φ ((x : ℤ) + 1))) else 0) =
      G.Q 0 (rMat (G.φ 0)) + ∑ x ∈ Finset.range m, G.Q (x + 1) (rMat (G.φ ((x : ℤ) + 1)))
        - (∑ x ∈ Finset.range m, G.Q (x + 1) (rlowMat (G.φ ((x : ℤ) + 1)))
          + G.Q (m + 1) (rlowMat (G.φ ((m : ℤ) + 1)))) := by
    rw [Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.sum_sub_distrib,
      Finset.sum_range_succ', Finset.sum_range_succ (fun x => G.Q (x + 1) _)]
    push_cast
    abel
  have e2 : (∑ x ∈ Finset.range (m + 1), (G.Apre x ⊗ₖ G.Apre ((x + 1) % (m + 1))) *
        ((G.Lnat x ⊗ₖ 𝟙) * (rbarMat (G.φ ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap
          * (𝟙 ⊗ₖ G.Lnat ((x + 1) % (m + 1)))) *
        (G.Ssuf (x + 1) ⊗ₖ G.Ssuf ((x + 1) % (m + 1) + 1))) =
      ∑ x ∈ Finset.range m,
        G.Q (x + 1) ((rbarMat (G.φ ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      + (G.L ⊗ₖ 𝟙) * (rbarMat (G.φ ((m : ℤ) + 1))).submatrix Prod.swap Prod.swap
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
        ((𝟙 ⊗ₖ G.Lnat x) * rbarMat (G.φ ((x + 1) % (m + 1) : ℕ))
          * (G.Lnat ((x + 1) % (m + 1)) ⊗ₖ 𝟙)) *
        (G.Ssuf ((x + 1) % (m + 1) + 1) ⊗ₖ G.Ssuf (x + 1))) =
      ∑ x ∈ Finset.range m, G.Q (x + 1) (rbarMat (G.φ ((x : ℤ) + 1)))
      + (𝟙 ⊗ₖ G.L) * rbarMat (G.φ 0) * (G.L ⊗ₖ 𝟙) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (show x + 1 < m + 1 by omega), G.T4_inner (by omega)]
      push_cast; rfl
    · rw [Nat.mod_self]
      have := G.T4_wrap (m := m) rfl (rbarMat (G.φ 0))
      simpa using this
  rw [e1, e2, e3]
  -- the boundary terms
  have hQ0 : ∀ X, G.Q 0 X = X * (G.L ⊗ₖ G.L) := by
    intro X; simp [Q, G.Apre_zero, G.Ssuf_zero]
  have hQℓ : ∀ X, G.Q (m + 1) X = (G.L ⊗ₖ G.L) * X := by
    intro X; simp [Q, G.Apre_self, G.Ssuf_self]
  have hcyc : G.φ ((m : ℤ) + 1) = fun i => G.φ 0 i + G.η := by
    have := G.φ_ℓ; push_cast at this; exact this
  rw [hQ0, hQℓ, hcyc, rlowMat_add_const, rbarMat_add_const]
  -- the bulk terms cancel by the classical Yang–Baxter-type identity
  have hmid : ∑ x ∈ Finset.range m, G.Q (x + 1) (rMat (G.φ ((x : ℤ) + 1)))
      - ∑ x ∈ Finset.range m, G.Q (x + 1) (rlowMat (G.φ ((x : ℤ) + 1)))
      + ∑ x ∈ Finset.range m,
          G.Q (x + 1) ((rbarMat (G.φ ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      - ∑ x ∈ Finset.range m, G.Q (x + 1) (rbarMat (G.φ ((x : ℤ) + 1))) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [G.Q_comb, rMat_identity]
    simp [Q]
  have key : ∑ x ∈ Finset.range m, G.Q (x + 1) (rMat (G.φ ((x : ℤ) + 1))) =
      ∑ x ∈ Finset.range m, G.Q (x + 1) (rlowMat (G.φ ((x : ℤ) + 1)))
      - ∑ x ∈ Finset.range m,
          G.Q (x + 1) ((rbarMat (G.φ ((x : ℤ) + 1))).submatrix Prod.swap Prod.swap)
      + ∑ x ∈ Finset.range m, G.Q (x + 1) (rbarMat (G.φ ((x : ℤ) + 1))) := by
    rw [← sub_eq_zero, ← hmid]; abel
  rw [key]
  abel

/-- **Main theorem.** The Hamiltonians `H[n] = Tr L^n` of the rational spin RS model are
mutually Poisson commuting. (`H[0] = N` is a constant and trivially central.) -/
theorem H_involutive (m k : ℕ) : G.B.br (G.H (m + 1)) (G.H (k + 1)) = 0 :=
  G.B.br_trace_pow_eq_zero G.L _ _ _ G.totalL_bracket (rMat_identity (G.φ 0)) m k

end GKLO

end GKLO

end SpinRS
