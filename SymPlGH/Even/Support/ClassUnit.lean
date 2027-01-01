module

public import SymPlGH.Even.Support.CarryClass
public import SymPlGH.Even.Support.Mirror
public import SymPlGH.Problem.Native.NativeFringeShoreUnit

/-!
# The unit of the class carrier

See Theorem 42.2 and Section 14.
A nonzero native state of an object, normalized, is a native isometry from the unit (`unit_dominated_of_vector`). The
uniform point of the right control (`paidUnit`, all coordinates one) read in the class chart of the carry of power
zero is the unit `√t ∑_J e_J` of the class carrier `D_R` (`classUnit_eq`), so the unit object is dominated by `D_R`
(`unit_dominated_class`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker BigOperators

section Vector

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- **A nonzero native state, normalized, is a native isometry from the unit.** -/
theorem unit_dominated_of_vector {Y : NativeObject R} (v : Matrix Y.X Unit ℂ) (hv : v ∈ (unitObj R).Hom Y)
    (live : v ≠ 0) : Dominated (unitObj R) (fun _ : Unit => Y) := by
  let s : ℝ := ∑ x, ‖v x ()‖ ^ 2
  have spos : 0 < s := by
    obtain ⟨x, u, hx⟩ : ∃ x u, v x u ≠ 0 := by
      by_contra h
      apply live
      ext x u
      by_contra hx
      exact h ⟨x, u, hx⟩
    cases u
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hx) 2)
      (Finset.single_le_sum (f := fun x => ‖v x ()‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x))
  have sq : (vᴴ * v) () () = (s : ℂ) := by
    rw [Matrix.mul_apply]
    push_cast [s]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_apply, ← Complex.conj_mul', starRingEnd_apply]
  have cne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 spos).ne'
  refine Dominated.of_isometry () (((Real.sqrt s : ℝ) : ℂ)⁻¹ • v) (Submodule.smul_mem _ _ hv) ?_
  ext u u'
  cases u; cases u'
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, sq,
    Matrix.one_apply_eq]
  have real : star (((Real.sqrt s : ℝ) : ℂ)⁻¹) = ((Real.sqrt s : ℝ) : ℂ)⁻¹ := by simp
  rw [real, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt spos.le]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr spos.ne')

end Vector

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "ones" => (Matrix.of fun (_ : Fin q) (_ : Unit) => (1 : ℂ))

/-- **The unit of the class carrier**: the uniform point of the right control read in the class chart of the carry of
power zero. -/
def classUnit : Matrix (carryObj C (degreePower C divides twoPower 0)).X Unit ℂ :=
  (C.cut (degreePower C divides twoPower 0)).chartᴴ * (DR.control.hostPacketCut.chart * ones)

/-- The class unit is `∑_J (∑_(y ∈ J) 1/√t) e_J`: the adjoint class chart applied to the uniform column. -/
theorem classUnit_eq : classUnit C divides twoPower =
    (phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2))
      C.fine.width (fun y => (D.presentation.field.complexEmbedding (fieldReaderPhase DR.control.conjugate
        (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q y)) ^
          (degreePower C divides twoPower 0).val))ᴴ * ones := by
  unfold classUnit
  change ((C.cut (degreePower C divides twoPower 0)).chart)ᴴ *
    (physicalPinChart (singleHostNumbering (rightCarryColour q q)) * ones) = _
  rw [C.cut_chart, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ones,
    physicalPinChart_isometry, Matrix.one_mul]

/-- **The class unit is a native state of the class carrier** (Section 14: the unit `η_D`). -/
theorem classUnit_mem :
    classUnit C divides twoPower ∈ (unitObj D.residuePalette).Hom (carryObj C (degreePower C divides twoPower 0)) := by
  have hpt : ones ∈ (unitObj D.residuePalette).Hom (ofCut DR.control.hostPacketCut) :=
    mem_hom_of_paidMap DR.control.paidUnit
  have hproj : (C.cut (degreePower C divides twoPower 0)).chartᴴ * DR.control.hostPacketCut.chart ∈
      (ofCut DR.control.hostPacketCut).Hom (carryObj C (degreePower C divides twoPower 0)) := by
    refine mem_hom_iff.2 (mem_nativeSpan_transfer (carryObj C (degreePower C divides twoPower 0)).proj ?_ rfl rfl
      (carryCurrent_zero C divides twoPower) rfl)
    change (C.cut (degreePower C divides twoPower 0)).chart * (C.cut (degreePower C divides twoPower 0)).chartᴴ =
      (C.cut (degreePower C divides twoPower 0)).chart *
        ((C.cut (degreePower C divides twoPower 0)).chartᴴ * physicalPinChart (singleHostNumbering (rightCarryColour q q))) *
        (physicalPinChart (singleHostNumbering (rightCarryColour q q)))ᴴ
    rw [C.cut_chart, Matrix.conjTranspose_mul,
      Matrix.mul_assoc _ (physicalPinChart (singleHostNumbering (rightCarryColour q q)))ᴴ
        (physicalPinChart (singleHostNumbering (rightCarryColour q q))),
      physicalPinChart_isometry, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have h := comp_mem hpt hproj
  unfold classUnit
  rw [← Matrix.mul_assoc]
  exact h

/-- The class unit at a class `J` is the number of colours of `J` divided by `√t`. -/
theorem classUnit_apply (J : Fine) :
    classUnit C divides twoPower J () =
      ((Finset.univ.filter fun y => fieldReaderClass
          (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y = J).card : ℂ) *
        ((Real.sqrt C.fine.width : ℝ) : ℂ)⁻¹ := by
  rw [classUnit_eq, Matrix.mul_apply, degreePower_zero]
  have term : ∀ y : Fin q, (phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation)
      DR.control.conjugate 2)) C.fine.width (fun y => (D.presentation.field.complexEmbedding (fieldReaderPhase
        DR.control.conjugate (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) q y)) ^
          (⟨0, Nat.zero_lt_of_lt C.large⟩ : Fin period).val))ᴴ J y * ones y () =
      if fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y = J then
        ((Real.sqrt C.fine.width : ℝ) : ℂ)⁻¹ else 0 := by
    intro y
    simp only [Matrix.conjTranspose_apply, phasedClassChart, Matrix.of_apply, pow_zero, mul_one]
    split_ifs <;> simp [balancedCopyScale]
  simp only [term]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The class unit does not vanish: the class of a colour contains that colour. -/
theorem classUnit_ne_zero : classUnit C divides twoPower ≠ 0 := by
  intro h
  let y₀ : Fin q := Classical.arbitrary _
  have e := congrFun₂ h (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2) y₀) ()
  rw [classUnit_apply] at e
  change _ = (0 : ℂ) at e
  have card : 0 < (Finset.univ.filter fun y => fieldReaderClass (rightPowerConjugateRows (P := D.presentation)
      DR.control.conjugate 2) y = fieldReaderClass (rightPowerConjugateRows (P := D.presentation)
        DR.control.conjugate 2) y₀).card :=
    Finset.card_pos.2 ⟨y₀, by simp⟩
  have root : ((Real.sqrt C.fine.width : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.fine.width_pos)).ne')
  exact mul_ne_zero (Nat.cast_ne_zero.mpr card.ne') root e

/-- **The unit object is dominated by the class carrier** (the normalized unit of `D_R`). -/
theorem unit_dominated_class :
    Dominated (unitObj D.residuePalette) (fun _ : Unit => carryObj C (degreePower C divides twoPower 0)) :=
  unit_dominated_of_vector _ (classUnit_mem C divides twoPower) (classUnit_ne_zero C divides twoPower)

end SymPlGH.Even.Support
