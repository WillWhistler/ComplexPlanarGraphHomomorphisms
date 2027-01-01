module

public import SymPlGH.Evaluation.Odd.Record.ComplexExpectIdem
public import SymPlGH.Core.FrobeniusCentralIdempotent

/-!
# The root and the reading of a record datum at a minimal central idempotent

Section 15 (at the final regular reference `R` a minimal nonzero
available projection `h` and a simple matrix block `α` of `R` under `h` are chosen, with `ζ_α` the
corresponding character of the centre), Section 13 (every central character reads the
value).

The reference is a special dagger Frobenius algebra (`SpecialDaggerFrobeniusMatrix`). For a
nonzero central idempotent `e` that is minimal (`e Z = ℂ e`: every central `z` has `z e = χ(z) e`):

* `e` is self-adjoint (`frobeniusPointAdjoint_of_central_idem`), and the Frobenius form
  `τ(x) = ⟨1, x⟩` has `τ(e) = ‖e‖² > 0` (`tau_star_prod`: `τ(a^* b) = ⟨a, b⟩`);
* the reading `ζ = χ_e ∘ E` with `χ_e(x) = τ(e x)/τ(e)` (`minimalRow`) and `E` the central
  expectation (`expectReadingOf`) reads every central `z` as `χ(z)`;
* `χ` is a unital `*`-character of the centre with `χ(e) = 1`, since the centre is closed under
  products and the involution, and the involution is antimultiplicative and conjugate-linear.

`rootReadingLaws`: with `root = e` and `reading = χ_e ∘ E`, the six laws `root_central`,
`root_idem`, `reading_mul`, `reading_unit`, `reading_star`, `reading_root` of the datum hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {C : ComplexRecordData}

/-- A vector of the reference as a column. -/
abbrev col (C : ComplexRecordData) (a : Fin C.rdim → ℂ) : Matrix (Fin C.rdim) Unit ℂ :=
  Matrix.of fun i _ => a i

/-- The Frobenius form `τ(x) = ⟨1, x⟩`. -/
def tau (C : ComplexRecordData) (x : Fin C.rdim → ℂ) : ℂ := ∑ i, starRingEnd ℂ (C.unit i) * x i

/-- **The row of `χ_e(x) = τ(e x)/τ(e)`.** -/
def minimalRow {r : ℕ} (m : Matrix (Fin r) (Fin r × Fin r) ℂ) (u e : Fin r → ℂ) : Fin r → ℂ :=
  fun b => (∑ i, starRingEnd ℂ (u i) * ∑ a, m i (a, b) * e a) / ∑ i, starRingEnd ℂ (u i) * e i

/-- The Frobenius left action of a column is left multiplication. -/
theorem frobeniusLeftAction_col (a : Fin C.rdim → ℂ) :
    frobeniusLeftAction C.mul (C.col a) = C.leftMul a := by
  ext t b
  simp only [frobeniusLeftAction, insertLeftUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, leftMul, of_apply]

/-- The product `a b` is left multiplication by `a` applied to `b`. -/
theorem prod_eq_leftMul (a b : Fin C.rdim → ℂ) : C.prod a b = C.leftMul a *ᵥ b := by
  funext i
  simp only [prod, leftMul, mulVec, dotProduct, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The product `a b` is right multiplication by `b` applied to `a`. -/
theorem prod_eq_rightMul (a b : Fin C.rdim → ℂ) : C.prod a b = C.rightMul b *ᵥ a := by
  funext i
  simp only [prod, rightMul, mulVec, dotProduct, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Left multiplication by `a` applied to the unit is `a`. -/
theorem leftMul_unit (laws : C.ReferenceLaws) (a : Fin C.rdim → ℂ) : C.leftMul a *ᵥ C.unit = a := by
  funext i
  have h : ∀ x, ∑ b, C.mul i (x, b) * a x * C.unit b = a x * ∑ b, C.unit b * C.mul i (x, b) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [leftMul, mulVec, dotProduct, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h, laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The unit is a right unit for the product. -/
theorem prod_unit (laws : C.ReferenceLaws) (a : Fin C.rdim → ℂ) : C.prod a C.unit = a := by
  rw [prod_eq_leftMul, leftMul_unit laws]

/-- Left multiplication is multiplicative. -/
theorem leftMul_prod (laws : C.ReferenceLaws) (a b : Fin C.rdim → ℂ) :
    C.leftMul (C.prod a b) = C.leftMul a * C.leftMul b := by
  ext i j
  have h : ∀ x y, ∑ s, C.mul i (s, j) * C.mul s (x, y) = ∑ t, C.mul i (x, t) * C.mul t (y, j) :=
    fun x y => laws.mul_assoc i x y j
  calc C.leftMul (C.prod a b) i j
      = ∑ x, ∑ y, (∑ s, C.mul i (s, j) * C.mul s (x, y)) * a x * b y := by
        simp only [leftMul, prod, of_apply, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ x, ∑ y, (∑ t, C.mul i (x, t) * C.mul t (y, j)) * a x * b y := by simp only [h]
    _ = ∑ y, ∑ x, (∑ t, C.mul i (x, t) * C.mul t (y, j)) * a x * b y := Finset.sum_comm
    _ = (C.leftMul a * C.leftMul b) i j := by
        symm
        simp only [leftMul, Matrix.mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => by ring

/-- The product is associative. -/
theorem prod_assoc (laws : C.ReferenceLaws) (a b c : Fin C.rdim → ℂ) :
    C.prod (C.prod a b) c = C.prod a (C.prod b c) := by
  rw [prod_eq_leftMul, leftMul_prod laws, prod_eq_leftMul a, prod_eq_leftMul b, mulVec_mulVec]

/-- An element is central iff it commutes with every element. -/
theorem isCentral_iff_prod (z : Fin C.rdim → ℂ) : C.IsCentral z ↔ ∀ b, C.prod z b = C.prod b z := by
  constructor
  · intro h b
    rw [prod_eq_leftMul, prod_eq_rightMul, h]
  · intro h
    ext i j
    have e := congrFun (h (Pi.single j 1)) i
    rw [prod_eq_leftMul, prod_eq_rightMul] at e
    simpa [mulVec, dotProduct, Pi.single_apply] using e

variable (sdf : SpecialDaggerFrobeniusMatrix C.mul C.unitCol 1)
include sdf

/-- Left multiplication by the star is the adjoint of left multiplication. -/
theorem leftMul_star (a : Fin C.rdim → ℂ) : C.leftMul (C.star a) = (C.leftMul a)ᴴ := by
  have one_kron : (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) = 1 :=
    one_kronecker_one
  have h := frobeniusLeftAction_adjoint_point (C.col a) sdf conjTranspose_one (Matrix.one_mul _)
    (by rw [one_kron, Matrix.mul_one]) (by rw [one_kron, Matrix.mul_one])
  have hs : frobeniusPointAdjoint C.mul C.unitCol (C.col a) = C.col (C.star a) := by
    unfold frobeniusPointAdjoint
    rw [frobeniusLeftAction_col]
    ext i u
    simp only [Matrix.mul_apply, conjTranspose_apply, star, of_apply]
    rfl
  rw [hs, frobeniusLeftAction_col, frobeniusLeftAction_col] at h
  exact h

omit sdf in
/-- Elements with equal left multiplications are equal. -/
theorem eq_of_leftMul (laws : C.ReferenceLaws) {a b : Fin C.rdim → ℂ} (h : C.leftMul a = C.leftMul b) :
    a = b := by
  rw [← leftMul_unit laws a, h, leftMul_unit laws b]

/-- The star is an involution. -/
theorem star_star (laws : C.ReferenceLaws) (a : Fin C.rdim → ℂ) : C.star (C.star a) = a :=
  eq_of_leftMul laws (by rw [leftMul_star sdf, leftMul_star sdf, conjTranspose_conjTranspose])

/-- The star reverses products. -/
theorem star_prod (laws : C.ReferenceLaws) (a b : Fin C.rdim → ℂ) :
    C.star (C.prod a b) = C.prod (C.star b) (C.star a) :=
  eq_of_leftMul laws (by
    rw [leftMul_star sdf, leftMul_prod laws, leftMul_prod laws, conjTranspose_mul, leftMul_star sdf,
      leftMul_star sdf])

omit sdf in
/-- The star is conjugate linear. -/
theorem star_smul (c : ℂ) (a : Fin C.rdim → ℂ) : C.star (c • a) = starRingEnd ℂ c • C.star a := by
  funext i
  simp only [star, leftMul, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∑ x, C.mul j (x, i) * (c * a x) = c * ∑ x, C.mul j (x, i) * a x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, map_mul]
  ring

/-- The star of a central element is central. -/
theorem star_central (laws : C.ReferenceLaws) {z : Fin C.rdim → ℂ} (hz : C.IsCentral z) :
    C.IsCentral (C.star z) := by
  rw [isCentral_iff_prod] at hz ⊢
  intro b
  rw [← star_star sdf laws b, ← star_prod sdf laws, ← star_prod sdf laws, hz]

omit sdf in
/-- The product of central elements is central. -/
theorem prod_central (laws : C.ReferenceLaws) {z z' : Fin C.rdim → ℂ} (hz : C.IsCentral z)
    (hz' : C.IsCentral z') : C.IsCentral (C.prod z z') := by
  rw [isCentral_iff_prod] at hz hz' ⊢
  intro b
  rw [prod_assoc laws, hz', ← prod_assoc laws, hz, prod_assoc laws]

/-- `τ(a^* b) = ⟨a, b⟩`. -/
theorem tau_star_prod (laws : C.ReferenceLaws) (a b : Fin C.rdim → ℂ) :
    C.tau (C.prod (C.star a) b) = ∑ i, starRingEnd ℂ (a i) * b i := by
  rw [prod_eq_leftMul, leftMul_star sdf]
  have ha := leftMul_unit laws a
  simp only [tau, mulVec, dotProduct, conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← congrFun ha j]
  simp only [mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [show (Star.star (C.leftMul a j _) : ℂ) = starRingEnd ℂ (C.leftMul a j _) from rfl]
    ring

/-- A central idempotent is self-adjoint. -/
theorem star_of_central_idem (laws : C.ReferenceLaws) {e : Fin C.rdim → ℂ} (hc : C.IsCentral e)
    (hi : C.prod e e = e) : C.star e = e := by
  have central : frobeniusLeftAction C.mul (C.col e) = C.mul * insertRightUnit (C.col e) := by
    rw [frobeniusLeftAction_col, hc]
    ext t b
    simp only [rightMul, of_apply, insertRightUnit, Matrix.mul_apply, kronecker_apply, submatrix_apply, id,
      Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  have idem : frobeniusLeftAction C.mul (C.col e) * frobeniusLeftAction C.mul (C.col e) =
      frobeniusLeftAction C.mul (C.col e) := by
    rw [frobeniusLeftAction_col, ← leftMul_prod laws, hi]
  have h := frobeniusPointAdjoint_of_central_idem C.mul C.unitCol sdf (C.col e) central idem
  funext i
  have e' := congrFun (congrFun h i) ()
  simpa [frobeniusPointAdjoint, frobeniusLeftAction_col, star, Matrix.mul_apply, conjTranspose_apply] using e'

/-- The Frobenius form is positive at a nonzero central idempotent. -/
theorem tau_ne_zero (laws : C.ReferenceLaws) {e : Fin C.rdim → ℂ} (hc : C.IsCentral e)
    (hi : C.prod e e = e) (h0 : e ≠ 0) : C.tau e ≠ 0 := by
  have h := tau_star_prod sdf laws e e
  rw [star_of_central_idem sdf laws hc hi, hi] at h
  rw [h]
  intro hz
  apply h0
  funext i
  have hnn : ∀ j, 0 ≤ (starRingEnd ℂ (e j) * e j).re := fun j => by
    rw [mul_comm, Complex.mul_conj]; exact Complex.normSq_nonneg _
  have hre := congrArg Complex.re hz
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hre i (Finset.mem_univ _)
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hj
  exact hj

omit sdf in
/-- The minimal row of `e` read against `y` is `τ (e y) / τ e`. -/
theorem minimalRow_read (e y : Fin C.rdim → ℂ) :
    ∑ b, minimalRow C.mul C.unit e b * y b = C.tau (C.prod e y) / C.tau e := by
  simp only [minimalRow, tau, prod, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit sdf in
/-- The product is homogeneous in the right factor. -/
theorem prod_smul_right (a b : Fin C.rdim → ℂ) (c : ℂ) : C.prod a (c • b) = c • C.prod a b := by
  funext i
  simp only [prod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit sdf in
/-- The trace `τ` is homogeneous. -/
theorem tau_smul (c : ℂ) (x : Fin C.rdim → ℂ) : C.tau (c • x) = c * C.tau x := by
  simp only [tau, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit sdf in
/-- **The root and the reading at a minimal central idempotent** (Section 15): with `root = e` and
`reading = χ_e ∘ E`, the laws of the root and of the reading hold. -/
theorem rootReadingLaws (laws : C.ReferenceLaws) {e : Fin C.rdim → ℂ} (hc : C.IsCentral e)
    (hi : C.prod e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, C.IsCentral z → ∃ c : ℂ, C.prod z e = c • e)
    (hroot : C.root = e) (hread : C.reading = expectReadingOf C.mul C.unit (minimalRow C.mul C.unit e)) :
    C.IsCentral C.root ∧ C.prod C.root C.root = C.root ∧
    (∀ z z', C.IsCentral z → C.IsCentral z' →
      ∑ i, C.reading i * C.prod z z' i = (∑ i, C.reading i * z i) * (∑ i, C.reading i * z' i)) ∧
    ∑ i, C.reading i * C.unit i = 1 ∧
    (∀ z, C.IsCentral z → ∑ i, C.reading i * C.star z i = starRingEnd ℂ (∑ i, C.reading i * z i)) ∧
    ∑ i, C.reading i * C.root i = 1 := by
  have sdf := laws.specialDaggerFrobenius
  have hτ := tau_ne_zero sdf laws hc hi h0
  -- the reading of a central element
  have readC : ∀ z, C.IsCentral z → ∑ i, C.reading i * z i = C.tau (C.prod e z) / C.tau e := by
    intro z hz
    rw [expectReading_read hread, centralExpect_of_central laws z hz, minimalRow_read]
  have value : ∀ z, C.IsCentral z → ∀ c : ℂ, C.prod z e = c • e → ∑ i, C.reading i * z i = c := by
    intro z hz c hze
    rw [readC z hz, ← (isCentral_iff_prod z).mp hz e, hze, tau_smul, mul_div_assoc, div_self hτ, mul_one]
  have unitC : C.IsCentral C.unit := by
    rw [isCentral_iff_prod]
    intro b
    rw [prod_unit laws, prod_eq_leftMul]
    funext i
    have h : ∀ y, ∑ x, C.mul i (x, y) * C.unit x * b y = b y * ∑ x, C.unit x * C.mul i (x, y) := by
      intro y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [leftMul, mulVec, dotProduct, of_apply, Finset.sum_mul]
    simp only [h, laws.unit_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have unitE : C.prod C.unit e = (1 : ℂ) • e := by
    rw [one_smul, (isCentral_iff_prod _).mp unitC e, prod_unit laws]
  refine ⟨hroot ▸ hc, hroot ▸ hi, ?_, value _ unitC 1 unitE, ?_, ?_⟩
  · intro z z' hz hz'
    obtain ⟨c, hc'⟩ := hmin z hz
    obtain ⟨c', hc''⟩ := hmin z' hz'
    have hzz : C.prod (C.prod z z') e = (c * c') • e := by
      rw [prod_assoc laws, hc'', prod_smul_right, hc', smul_smul, mul_comm]
    rw [value _ (prod_central laws hz hz') _ hzz, value z hz c hc', value z' hz' c' hc'']
  · intro z hz
    obtain ⟨c, hc'⟩ := hmin z hz
    have hs : C.prod (C.star z) e = starRingEnd ℂ c • e := by
      have h1 := congrArg C.star hc'
      rw [star_prod sdf laws, star_of_central_idem sdf laws hc hi, star_smul,
        star_of_central_idem sdf laws hc hi] at h1
      rw [(isCentral_iff_prod _).mp (star_central sdf laws hz) e]
      exact h1
    rw [value _ (star_central sdf laws hz) _ hs, value z hz c hc']
  · rw [hroot]
    exact value e hc 1 (by rw [one_smul, hi])

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
