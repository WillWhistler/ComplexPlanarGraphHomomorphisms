module

public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Algebra.SuperStar.MatrixChartTrivial
public import SymPlGH.Algebra.SuperStar.GradingGenerator
public import Mathlib.Analysis.Complex.Order

@[expose] public section

attribute [local simp] Function.swap

/-!
# Matrix units of a finite `*`-algebra whose blocks have one dimension

Section 17 (all `D_i` are one number `D`, so all graded blocks have one dimension `D` and all blocks are of
type M or all of type Q; matrix factors are taken in orthonormal matrix units with one scale per corner, by the left
and right star actions).

Let `A` be a finite `*`-superalgebra with the trivial parity whose blocks (`EvenBlocks`) all have one dimension `D`.
Each block corner `z_l A` is a simple algebra; with its trace made standard it has a unitary matrix chart onto
`End(ℂ^s)`, `s² = D` (`exists_matrixChart_of_trivialParity`), which carries the matrix product to the product and the
conjugate transpose to the star. The images of the matrix units `E_pq`, rescaled back to the trace of the corner and
included into `A`, are matrix units of the blocks (`StarMatrixUnits`): they multiply as matrix units inside a block,
vanish across blocks, are reversed by the star, and the diagonal ones of a block sum to its unit, so all of them sum
to the unit of `A` (`exists_starMatrixUnits`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **Matrix units of the blocks of a finite `*`-algebra**, `r` blocks of size `s`: they multiply as matrix units
within a block and vanish across blocks, the star reverses them, and the diagonal ones sum to the unit. -/
structure StarMatrixUnits (A : FinSuperStarAlgebra) {r s : ℕ} (c : Fin r → Fin s → Fin s → Fin A.N → ℂ) : Prop where
  mul : ∀ l p q l' p' q', A.mul (c l p q) (c l' p' q') = if l = l' ∧ q = p' then c l p q' else 0
  star : ∀ l p q, A.sstar (c l p q) = c l q p
  sum : ∑ l, ∑ p, c l p p = A.u

/-! ## Matrix units in a chart -/

section Chart

variable {s : ℕ} {par : Fin s → ZMod 2}

/-- The product of two matrix units `E p q * E p' q'` is `E p q'` when `q = p'` and zero otherwise. -/
theorem single_mul_single_one (p q p' q' : Fin s) :
    Matrix.single p q (1 : ℂ) * Matrix.single p' q' 1 = if q = p' then Matrix.single p q' 1 else 0 := by
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, one_mul]
  · exact Matrix.single_mul_single_of_ne (c := (1 : ℂ)) p q p' h 1

/-- The conjugate transpose of the matrix unit `E_{pq}` is `E_{qp}`. -/
theorem conjTranspose_single_one (p q : Fin s) : (Matrix.single p q (1 : ℂ))ᴴ = Matrix.single q p 1 := by
  ext a b
  simp only [conjTranspose_apply, Matrix.single, of_apply]
  by_cases h : p = b ∧ q = a
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2, h'.1⟩, star_zero]

/-- The diagonal matrix units sum to the identity. -/
theorem sum_single_one : ∑ p : Fin s, Matrix.single p p (1 : ℂ) = 1 := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.single, of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h' => h (h'.1.symm.trans h'.2)

/-- The point of a matrix unit in a chart. -/
def chartUnit (ch : MatrixChart A s par) (p q : Fin s) : Fin A.N → ℂ :=
  ch.c *ᵥ matCoords (Matrix.single p q (1 : ℂ))

/-- The chart matrix units multiply like matrix units. -/
theorem chartUnit_mul (ch : MatrixChart A s par) (p q p' q' : Fin s) :
    A.mul (chartUnit ch p q) (chartUnit ch p' q') = if q = p' then chartUnit ch p q' else 0 := by
  rw [chartUnit, chartUnit, ch.mul, single_mul_single_one]
  split_ifs
  · rfl
  · change ch.c *ᵥ (0 : Fin s × Fin s → ℂ) = 0
    exact mulVec_zero _

/-- The super star of the chart matrix unit `(p, q)` is the chart matrix unit `(q, p)`. -/
theorem chartUnit_sstar (ch : MatrixChart A s par) (p q : Fin s) :
    A.sstar (chartUnit ch p q) = chartUnit ch q p := by
  rw [chartUnit, MatrixChart.sstar_c, conjTranspose_single_one]
  rfl

/-- The diagonal chart matrix units sum to the unit. -/
theorem sum_chartUnit (ch : MatrixChart A s par) : ∑ p, chartUnit ch p p = A.u := by
  have e : ∑ p, matCoords (Matrix.single p p (1 : ℂ)) = matCoords (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [← sum_single_one]
    funext ab
    simp only [Finset.sum_apply, matCoords, Matrix.sum_apply]
  rw [← ch.unit, ← e, mulVec_sum]
  rfl

end Chart

/-! ## Chart units of the standard trace, rescaled to the trace of the algebra -/

section Scaled

variable {C : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2}

variable (c : ℝ) (hc : c ≠ 0)

/-- **The chart unit of a rescaled trace, rescaled back to the trace of `C`.** -/
def scaledUnit (ch : MatrixChart (C.rescale c hc) s par) (p q : Fin s) : Fin C.N → ℂ :=
  ((c : ℂ)⁻¹) • fun i : Fin C.N => chartUnit ch p q i

include hc in
/-- The complex image of the nonzero real constant is nonzero. -/
theorem ofReal_ne_zero' : (c : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hc

/-- The scaled matrix units multiply as matrix units. -/
theorem scaledUnit_mul (ch : MatrixChart (C.rescale c hc) s par) (p q p' q' : Fin s) :
    C.mul (scaledUnit c hc ch p q) (scaledUnit c hc ch p' q') =
      if q = p' then scaledUnit c hc ch p q' else 0 := by
  have h : (c : ℂ)⁻¹ • C.mul (fun i : Fin C.N => chartUnit ch p q i) (fun i : Fin C.N => chartUnit ch p' q' i) =
      if q = p' then (fun i : Fin C.N => chartUnit ch p q' i) else 0 :=
    (rescale_mul c hc _ _).symm.trans (chartUnit_mul ch p q p' q')
  unfold scaledUnit
  rw [smul_mul, mul_smul, smul_smul, _root_.mul_comm, ← smul_smul, h]
  split_ifs
  · rfl
  · exact smul_zero _

/-- The superstar of the scaled matrix unit `(p, q)` is the scaled matrix unit `(q, p)`. -/
theorem scaledUnit_sstar (ch : MatrixChart (C.rescale c hc) s par) (p q : Fin s) :
    C.sstar (scaledUnit c hc ch p q) = scaledUnit c hc ch q p := by
  have h : C.sstar (fun i : Fin C.N => chartUnit ch p q i) = fun i : Fin C.N => chartUnit ch q p i :=
    (rescale_sstar c hc _).symm.trans (chartUnit_sstar ch p q)
  unfold scaledUnit
  rw [sstar_smul, h, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The diagonal scaled matrix units sum to the unit. -/
theorem sum_scaledUnit (ch : MatrixChart (C.rescale c hc) s par) : ∑ p, scaledUnit c hc ch p p = C.u := by
  have h : ∑ p, (fun i : Fin C.N => chartUnit ch p p i) = (c : ℂ) • C.u :=
    (sum_chartUnit ch).trans (rescale_u c hc)
  unfold scaledUnit
  rw [← Finset.smul_sum, h, smul_smul, inv_mul_cancel₀ (ofReal_ne_zero' c hc), one_smul]

end Scaled

/-! ## The block corners -/

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- **The corner of a block**, in the coordinates of the isometry onto it. -/
abbrev blockCorner (l : Fin Z.r) : FinSuperStarAlgebra :=
  corner (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l)

/-- **A block is minimal**: an even central idempotent under it is zero or the block. -/
theorem z_minimal (l : Fin Z.r) {e : Fin A.N → ℂ} (he : A.EvenCentral e) (hee : A.mul e e = e)
    (hez : A.mul e (Z.z l) = e) : e = 0 ∨ e = Z.z l := by
  obtain ⟨c, rfl⟩ := Z.span e he
  have hz : A.mul (∑ j, c j • Z.z j) (Z.z l) = c l • Z.z l := by
    rw [sum_mul]
    simp only [smul_mul, Z.orth]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj, smul_zero])
      (fun h => absurd (Finset.mem_univ l) h), ite_eq_left rfl]
  rw [hez] at hz
  rw [hz] at hee ⊢
  rw [smul_mul, mul_smul, Z.idem, smul_smul] at hee
  have h0 := sub_eq_zero.mpr hee
  rw [← sub_smul] at h0
  have hc : c l * c l - c l = 0 := (smul_eq_zero.mp h0).resolve_right (Z.ne l)
  rcases mul_eq_zero.mp (show c l * (c l - 1) = 0 by rw [_root_.mul_sub, _root_.mul_one]; exact hc) with h | h
  · left
    rw [h, zero_smul]
  · right
    rw [sub_eq_zero.mp h, one_smul]

/-- The corner of each central block is graded-simple. -/
theorem blockCorner_gradedSimple (l : Fin Z.r) : (Z.blockCorner l).GradedSimple :=
  corner_gradedSimple (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l)
    fun _ he hee hez => Z.z_minimal l he hee hez

/-- If the grading is trivial, then so is the grading of every block corner. -/
theorem blockCorner_γ (hγ : A.γ = 1) (l : Fin Z.r) : (Z.blockCorner l).γ = 1 := by
  change (Z.V l)ᴴ * A.γ * Z.V l = 1
  rw [hγ, Matrix.mul_one, Z.iso l]

/-- A block has a nonzero dimension. -/
theorem k_ne_zero' (l : Fin Z.r) : Z.k l ≠ 0 := by
  intro h0
  apply Z.ne l
  have he : IsEmpty (Fin (Z.k l)) := by rw [h0]; infer_instance
  have hV : Z.V l * (Z.V l)ᴴ = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    rw [Finset.univ_eq_empty, Finset.sum_empty]
  have h := congrArg (· *ᵥ A.u) (Z.range l)
  simp only [hV, zero_mulVec, leftMat_mulVec, mul_one'] at h
  exact h.symm

/-- **Each block has a standard unitary matrix chart** of size `s` when its dimension is `s²`. -/
theorem exists_blockChart (hγ : A.γ = 1) (l : Fin Z.r) {s : ℕ} (hs : Z.k l = s ^ 2) :
    ∃ par : Fin s → ZMod 2, Nonempty (MatrixChart (Z.blockCorner l).standardize s par) := by
  obtain ⟨s', -, hN, par, ⟨ch⟩⟩ := exists_matrixChart_of_trivialParity (A := (Z.blockCorner l).standardize)
    ((standardize_γ).trans (Z.blockCorner_γ hγ l))
    (gradedSimple_rescale _ _ (Z.blockCorner_gradedSimple l)) standard_standardize
    (Nat.pos_of_ne_zero (Z.k_ne_zero' l))
  have hss : s' = s := by
    have h2 : s' ^ 2 = s ^ 2 := hN.symm.trans hs
    exact Nat.pow_left_injective (by norm_num) h2
  subst hss
  exact ⟨par, ⟨ch⟩⟩

/-- **The matrix units of a block, in `A`**: the chart units of its standard corner, rescaled to the trace of the
corner and included into `A`. -/
def blockUnit (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p q : Fin s) : Fin A.N → ℂ :=
  Z.V l *ᵥ scaledUnit (Z.blockCorner l).standardScale standardScale_ne_zero ch p q

/-- The matrix units of one block multiply as matrix units: `e_{pq} e_{p'q'} = δ_{qp'} e_{pq'}`. -/
theorem blockUnit_mul_same (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p q p' q' : Fin s) :
    A.mul (Z.blockUnit l ch p q) (Z.blockUnit l ch p' q') = if q = p' then Z.blockUnit l ch p q' else 0 := by
  refine (corner_mul (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l) _ _).symm.trans ?_
  refine (congrArg (Z.V l *ᵥ ·)
    (scaledUnit_mul (Z.blockCorner l).standardScale standardScale_ne_zero ch p q p' q')).trans ?_
  split_ifs
  · rfl
  · exact mulVec_zero _

/-- Matrix units of distinct blocks multiply to zero. -/
theorem blockUnit_mul_ne (l l' : Fin Z.r) (hl : l ≠ l') {s : ℕ} {par par' : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (ch' : MatrixChart (Z.blockCorner l').standardize s par')
    (p q p' q' : Fin s) : A.mul (Z.blockUnit l ch p q) (Z.blockUnit l' ch' p' q') = 0 := by
  have h1 := corner_zV (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l)
    (scaledUnit (Z.blockCorner l).standardScale standardScale_ne_zero ch p q)
  have h2 := corner_zV (Z.central l') (Z.idem l') (Z.sa l') (Z.iso l') (Z.range l')
    (scaledUnit (Z.blockCorner l').standardScale standardScale_ne_zero ch' p' q')
  unfold blockUnit
  rw [← h1, ← h2, mul_assoc', ← mul_assoc' _ (Z.z l'), (Z.central l').2, mul_assoc', ← mul_assoc',
    Z.orth, ite_eq_right hl, zero_mul]

/-- The superstar of the matrix unit `e_{pq}` of a block is `e_{qp}`. -/
theorem blockUnit_sstar (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) (p q : Fin s) :
    A.sstar (Z.blockUnit l ch p q) = Z.blockUnit l ch q p :=
  (corner_st_eq (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l) _).symm.trans
    (congrArg (Z.V l *ᵥ ·) (scaledUnit_sstar (Z.blockCorner l).standardScale standardScale_ne_zero ch p q))

/-- The diagonal matrix units of a block sum to its central idempotent. -/
theorem sum_blockUnit (l : Fin Z.r) {s : ℕ} {par : Fin s → ZMod 2}
    (ch : MatrixChart (Z.blockCorner l).standardize s par) : ∑ p, Z.blockUnit l ch p p = Z.z l := by
  unfold blockUnit
  rw [← mulVec_sum]
  exact (congrArg (Z.V l *ᵥ ·) (sum_scaledUnit (Z.blockCorner l).standardScale standardScale_ne_zero ch)).trans
    (corner_u_eq (Z.central l) (Z.idem l) (Z.sa l) (Z.iso l) (Z.range l))

end EvenBlocks

/-- **A finite `*`-algebra with the trivial parity whose blocks have one dimension `D` has matrix units of its
blocks**, of size `√D`, the diagonal ones of a block summing to its unit (Section 17). -/
theorem exists_starMatrixUnits (hγ : A.γ = 1) (Z : A.EvenBlocks) {D : ℕ} (hk : ∀ l, Z.k l = D) :
    ∃ c : Fin Z.r → Fin (Nat.sqrt D) → Fin (Nat.sqrt D) → Fin A.N → ℂ,
      StarMatrixUnits A c ∧ (∀ l, ∑ p, c l p p = Z.z l) ∧ ∀ l, Z.k l = Nat.sqrt D ^ 2 := by
  have hsq : ∀ l, Z.k l = Nat.sqrt D ^ 2 := fun l => by
    obtain ⟨s', -, hN, -⟩ := exists_matrixChart_of_trivialParity (A := (Z.blockCorner l).standardize)
      ((standardize_γ).trans (Z.blockCorner_γ hγ l))
      (gradedSimple_rescale _ _ (Z.blockCorner_gradedSimple l)) standard_standardize
      (Nat.pos_of_ne_zero (Z.k_ne_zero' l))
    have h1 : Z.k l = s' ^ 2 := hN
    rw [h1, ← hk l, h1, Nat.sqrt_eq']
  have hch : ∀ l, ∃ par : Fin (Nat.sqrt D) → ZMod 2,
      Nonempty (MatrixChart (Z.blockCorner l).standardize (Nat.sqrt D) par) :=
    fun l => Z.exists_blockChart hγ l (hsq l)
  choose par hne using hch
  let ch := fun l => (hne l).some
  refine ⟨fun l p q => Z.blockUnit l (ch l) p q, ⟨fun l p q l' p' q' => ?_, fun l p q => Z.blockUnit_sstar l _ p q,
    ?_⟩, fun l => Z.sum_blockUnit l _, hsq⟩
  · by_cases hl : l = l'
    · subst hl
      rw [Z.blockUnit_mul_same]
      by_cases hq : q = p'
      · rw [ite_eq_left hq, ite_eq_left ⟨rfl, hq⟩]
      · rw [ite_eq_right hq, ite_eq_right fun h => hq h.2]
    · rw [Z.blockUnit_mul_ne l l' hl, ite_eq_right fun h => hl h.1]
  · simp only [Z.sum_blockUnit]
    exact Z.sum

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
