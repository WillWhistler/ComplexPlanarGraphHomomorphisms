module

public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Core.AlgebraicMatrixEntries
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

/-!
# Isometries with algebraic entries onto the ranges of algebraic projections

A self-adjoint idempotent matrix with algebraic entries is `U U^*` for an isometry `U` with algebraic entries
(orthonormal columns obtained by normalising columns of the projection, the square root of a positive algebraic
number being algebraic); the bases of the labels of the bundles may therefore be taken with algebraic entries
(Theorem 13.32(a)(iv), Section 15).

* `exists_isometry_of_projection_algebraic`: such an isometry with `isoRank P` columns;
* `algIsoMat`: a fixed isometry onto the range of a projection, with algebraic entries when the projection has them
  (`algIsoMat_spec`, `algIsoMat_algebraic`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.AlgebraicIsometry

open Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem alg_div {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a / b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr hb))

theorem alg_sub {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a - b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sub_mem (mem_algebraicClosure_iff.mpr ha)
    (mem_algebraicClosure_iff.mpr hb))

/-- A projection of trace zero is zero. -/
theorem proj_eq_zero_of_trace {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (h : P.trace = 0) : P = 0 := by
  have h' : (Pᴴ * P).trace = 0 := by rw [hP, hP2, h]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h'

/-- **One unit vector in the range** of an algebraic projection of nonzero trace, with algebraic entries. -/
theorem exists_unit_column {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P)
    (halg : ∀ i k, IsAlgebraic ℚ (P i k)) (h : P.trace ≠ 0) :
    ∃ V : Matrix I (Fin 1) ℂ, Vᴴ * V = 1 ∧ P * V = V ∧ ∀ i k, IsAlgebraic ℚ (V i k) := by
  obtain ⟨j, -, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hj : P j j ≠ 0 := hj0
  have hjj : P j j = ∑ i, star (P i j) * P i j := by
    have e : Pᴴ * P = P := by rw [hP, hP2]
    conv_lhs => rw [← e]
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply]
  set r : ℝ := ∑ i, Complex.normSq (P i j) with hr
  have hjr : P j j = (r : ℂ) := by
    rw [hjj, hr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have r0 : 0 ≤ r := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  set c : ℂ := ((Real.sqrt r : ℝ) : ℂ) with hc
  have cc : c * c = P j j := by
    rw [hc, ← Complex.ofReal_mul, Real.mul_self_sqrt r0, hjr]
  have cstar : star c = c := by rw [hc, Complex.star_def, Complex.conj_ofReal]
  have calg : IsAlgebraic ℚ c := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [pow_two, cc]; exact halg j j
  refine ⟨Matrix.of fun i _ => P i j / c, ?_, ?_, fun i _ => alg_div (halg i j) calg⟩
  · ext a b
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha hb
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    simp only [conjTranspose_apply, of_apply, star_div₀, cstar]
    have : ∀ i, star (P i j) / c * (P i j / c) = (star (P i j) * P i j) / (c * c) := fun i => by
      rw [div_mul_div_comm]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_div, ← hjj, cc, div_self hj]
  · ext i k
    rw [Matrix.mul_apply]
    simp only [of_apply]
    have e := congrFun (congrFun hP2 i) j
    rw [Matrix.mul_apply] at e
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, e]

/-- **Isometries with algebraic entries onto algebraic projections, by the trace.** -/
theorem exists_isometry_of_trace : ∀ (n : ℕ) (P : Matrix I I ℂ), Pᴴ = P → P * P = P →
    (∀ i k, IsAlgebraic ℚ (P i k)) → P.trace = n →
    ∃ U : Matrix I (Fin n) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ ∀ i k, IsAlgebraic ℚ (U i k) := by
  intro n
  induction n with
  | zero =>
    intro P hP hP2 _ ht
    refine ⟨0, Subsingleton.elim _ _, ?_, fun i k => k.elim0⟩
    rw [proj_eq_zero_of_trace hP hP2 (by rw [ht]; simp), Matrix.zero_mul]
  | succ n ih =>
    intro P hP hP2 halg ht
    have h0 : P.trace ≠ 0 := by rw [ht]; exact_mod_cast n.succ_ne_zero
    obtain ⟨V, hV, hPV, hValg⟩ := exists_unit_column hP hP2 halg h0
    have hVP : Vᴴ * P = Vᴴ := by
      have := congrArg conjTranspose hPV
      rwa [conjTranspose_mul, hP] at this
    set P' := P - V * Vᴴ with hP'
    have hP'h : P'ᴴ = P' := by
      rw [hP', conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hP]
    have hP'2 : P' * P' = P' := by
      rw [hP', sub_mul, mul_sub, mul_sub, hP2, ← Matrix.mul_assoc, hPV, Matrix.mul_assoc V Vᴴ P, hVP,
        Matrix.mul_assoc V Vᴴ (V * Vᴴ), ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
      abel
    have hP'alg : ∀ i k, IsAlgebraic ℚ (P' i k) := fun i k => by
      rw [hP', Matrix.sub_apply]
      exact alg_sub (halg i k) (SymPlGH.AlgEntries.mul hValg (SymPlGH.AlgEntries.conjTranspose hValg) i k)
    have hP't : P'.trace = n := by
      rw [hP', Matrix.trace_sub, Matrix.trace_mul_comm, hV, ht]
      simp
    obtain ⟨U', hU', hU'P, hU'alg⟩ := ih P' hP'h hP'2 hP'alg hP't
    have hP'V : P' * V = 0 := by
      rw [hP', Matrix.sub_mul, hPV, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
    have hU'V : U'ᴴ * V = 0 := by
      calc U'ᴴ * V = U'ᴴ * (U' * U'ᴴ) * V := by rw [← Matrix.mul_assoc U'ᴴ U' U'ᴴ, hU', Matrix.one_mul]
        _ = U'ᴴ * (P' * V) := by rw [hU'P, Matrix.mul_assoc]
        _ = 0 := by rw [hP'V, Matrix.mul_zero]
    have hVU' : Vᴴ * U' = 0 := by
      have := congrArg conjTranspose hU'V
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (add_comm 1 n))
    have hWW : (Matrix.fromCols V U')ᴴ * Matrix.fromCols V U' = 1 := by
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols, hV, hVU',
        hU'V, hU', Matrix.fromBlocks_one]
    have hWW' : Matrix.fromCols V U' * (Matrix.fromCols V U')ᴴ = P := by
      rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, hU'P, hP']
      abel
    refine ⟨(Matrix.fromCols V U').submatrix id e.symm, ?_, ?_, ?_⟩
    · rw [conjTranspose_submatrix]
      ext a b
      have := congrFun (congrFun hWW (e.symm a)) (e.symm b)
      rw [Matrix.mul_apply] at this ⊢
      simp only [Matrix.submatrix_apply, id]
      rw [this, Matrix.one_apply, Matrix.one_apply]
      exact if_congr e.symm.injective.eq_iff rfl rfl
    · rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_id_id, hWW']
    · intro i k
      show IsAlgebraic ℚ (Matrix.fromCols V U' i (e.symm k))
      rcases e.symm k with a | a
      · exact hValg i a
      · exact hU'alg i a

/-- The trace of a projection is its rank `isoRank`. -/
theorem trace_eq_isoRank {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) :
    P.trace = (SymPlGH.Decision.Spaces.Pair.isoRank P : ℂ) := by
  obtain ⟨h1, h2⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hP hP2
  conv_lhs => rw [← h2]
  rw [Matrix.trace_mul_comm, h1, Matrix.trace_one, Fintype.card_fin]

/-- **An isometry with algebraic entries onto an algebraic projection**, with `isoRank P` columns. -/
theorem exists_isometry_of_projection_algebraic {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P)
    (halg : ∀ i k, IsAlgebraic ℚ (P i k)) :
    ∃ U : Matrix I (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = P ∧ ∀ i k, IsAlgebraic ℚ (U i k) :=
  exists_isometry_of_trace _ P hP hP2 halg (trace_eq_isoRank hP hP2)

open Classical in
/-- **The isometry onto the range of a projection**: one with algebraic entries when the projection is algebraic,
`isoMat` otherwise. -/
def algIsoMat (P : Matrix I I ℂ) : Matrix I (Fin (SymPlGH.Decision.Spaces.Pair.isoRank P)) ℂ :=
  if h : Pᴴ = P ∧ P * P = P ∧ ∀ i k, IsAlgebraic ℚ (P i k) then
    (exists_isometry_of_projection_algebraic h.1 h.2.1 h.2.2).choose
  else SymPlGH.Decision.Spaces.Pair.isoMat P

/-- `algIsoMat P` is an isometry with range projection `P`, as `isoMat_spec`. -/
theorem algIsoMat_spec {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) :
    (algIsoMat P)ᴴ * algIsoMat P = 1 ∧ algIsoMat P * (algIsoMat P)ᴴ = P := by
  unfold algIsoMat
  split_ifs with h
  · exact ⟨(exists_isometry_of_projection_algebraic h.1 h.2.1 h.2.2).choose_spec.1,
      (exists_isometry_of_projection_algebraic h.1 h.2.1 h.2.2).choose_spec.2.1⟩
  · exact SymPlGH.Decision.Spaces.Pair.isoMat_spec hP hP2

/-- At an algebraic projection, `algIsoMat P` has algebraic entries. -/
theorem algIsoMat_algebraic {P : Matrix I I ℂ} (hP : Pᴴ = P) (hP2 : P * P = P)
    (halg : ∀ i k, IsAlgebraic ℚ (P i k)) (i : I) (k) : IsAlgebraic ℚ (algIsoMat P i k) := by
  unfold algIsoMat
  rw [dite_eq_left_of_eq_true (eq_true ⟨hP, hP2, halg⟩)]
  exact (exists_isometry_of_projection_algebraic hP hP2 halg).choose_spec.2.2 i k

end SymPlGH.Paper.AlgebraicIsometry
