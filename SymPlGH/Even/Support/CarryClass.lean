module

public import SymPlGH.Even.Support.Carries
public import SymPlGH.Even.Direct.CarrierWReader

/-!
# The class carrier acting on and passing the carries

Theorem 42.2 and Sections 14 and 13.

The carry of power zero is the class carrier `D_R`. Its graded actions on a carry `W_k` from both sides are the adjoints
of the graded coproducts `W_k → W_0 W_k` and `W_k → W_k W_0` (`classAct_left_mem`, `classAct_right_mem`). Its class
passage `τ` through `W_k` (`carrierPass` at a label of power `k`) is a native unitary `D_R W_k → W_k D_R`
(`exists_classPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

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

/-- The degree power of zero is zero. -/
theorem degreePower_zero :
    degreePower C divides twoPower 0 = ⟨0, Nat.zero_lt_of_lt C.large⟩ :=
  Fin.ext (by rw [degreePower_val]; exact Nat.zero_mod _)

/-- The currents of the carry of power zero vanish. -/
theorem carryCurrent_zero :
    (fun _ : Fin 1 => -((2 * (degreePower C divides twoPower 0).val : ℕ) : D.residuePalette.PortCurrent)) = 0 := by
  funext _
  rw [degreePower_val, Nat.zero_mod, Nat.mul_zero, Nat.cast_zero, neg_zero]
  rfl

variable (DL) in
include DL in
/-- **The class carrier acts on a carry from the left** (Section 14): `m_D : D_R W_k → W_k`, the adjoint of
the graded coproduct, `e_J ⊗ v_I ↦ [I = J] v_I`. -/
theorem classAct_left_mem (k : ℕ) :
    (coordinateCopy (C := Fine))ᴴ ∈ ((carryObj C (degreePower C divides twoPower 0)).tensor
      (carryObj C (degreePower C divides twoPower k))).Hom (carryObj C (degreePower C divides twoPower k)) := by
  have h := carry_split DL C divides twoPower 0 k
  rw [Nat.zero_add] at h
  exact adjoint_mem (MirrorData.ofControl DR.control) h

variable (DL) in
include DL in
/-- **The class carrier acts on a carry from the right** (Section 14): `W_k D_R → W_k`, the adjoint of the graded
coproduct `W_k → W_k W_0`. -/
theorem classAct_right_mem (k : ℕ) :
    (coordinateCopy (C := Fine))ᴴ ∈ ((carryObj C (degreePower C divides twoPower k)).tensor
      (carryObj C (degreePower C divides twoPower 0))).Hom (carryObj C (degreePower C divides twoPower k)) := by
  have h := carry_split DL C divides twoPower k 0
  rw [Nat.add_zero] at h
  exact adjoint_mem (MirrorData.ofControl DR.control) h

/-- The chart of the neutral class reader of a label is the chart of the carry of power zero. -/
theorem neutralReader_chart (tag : RightCarryLabel period phasePeriod) :
    (C.originalNeutralCarryReader DL.control tag).chart = (C.cut (degreePower C divides twoPower 0)).chart := by
  rw [classReaderCut_chart D DL DR C tag, degreePower_zero, C.cut_chart]
  simp only [pow_zero]

variable (DL) in
include DL in
/-- **The class passage of `D_R` through a carry is a native unitary** (Section 14):
`τ : D_R W_k → W_k D_R`, the paid class passage of a label of power `k` read on the carries. -/
theorem exists_classPass (k : ℕ) : ∃ τ : Matrix (Fine × Fine) (Fine × Fine) ℂ,
    τ ∈ ((carryObj C (degreePower C divides twoPower 0)).tensor (carryObj C (degreePower C divides twoPower k))).Hom
      ((carryObj C (degreePower C divides twoPower k)).tensor (carryObj C (degreePower C divides twoPower 0))) ∧
    τᴴ * τ = 1 ∧ τ * τᴴ = 1 := by
  let tag := stringLabel C divides twoPower k
  obtain ⟨⟨F⟩, blocks, -⟩ := carrierPass_classCode D DL DR C tag
  refine ⟨_, ?_, blocks.unitary.1, blocks.unitary.2⟩
  have h := mem_hom_iff.1 (mem_hom_of_paidMap F)
  have hP : (C.packetAt DL.control tag).val.cut = C.cut (degreePower C divides twoPower k) :=
    (C.packetAt DL.control tag).property
  rw [hP] at h
  refine mem_hom_iff.2 ?_
  have hR := neutralReader_chart (DL := DL) C divides twoPower tag
  change orderedProductChart (C.cut (degreePower C divides twoPower k)).chart
      (C.originalNeutralCarryReader DL.control tag).chart *
      @id (Matrix (Fine × Fine) (Fine × Fine) ℂ) (carrierPass D DL DR C tag .classCode) *
      (orderedProductChart (C.originalNeutralCarryReader DL.control tag).chart
        (C.cut (degreePower C divides twoPower k)).chart)ᴴ ∈
    nativeSpan D.residuePalette (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
      (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
      (Fin.append 0 (fun _ : Fin 1 => -((2 * (degreePower C divides twoPower k).val : ℕ) : D.residuePalette.PortCurrent)))
      (Fin.append (fun _ : Fin 1 => -((2 * (degreePower C divides twoPower k).val : ℕ) : D.residuePalette.PortCurrent)) 0)
    at h
  rw [hR, ← carryCurrent_zero C divides twoPower] at h
  exact h

end SymPlGH.Even.Support
