module

public import SymPlGH.Problem.NativeRight.NativeRightTailSuffixWeld
public import SymPlGH.Problem.NativeRight.NativeRightTailSplitValue

/-!
# Read the paid right split on its fine classes

The original paid self-comparison is the occupied identity on
each physical fine chart. The numbered splitter is COPY on
these charts with its displayed nonzero field payment.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.TwoSorted.RightCarryLabel
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "embed" => D.presentation.field.complexEmbedding
local notation "Colour" => Fin q ⊕ Fin q
local notation "coupons" => C.numberedGeneratorCoupons DL DR
local notation "roster" => C.generatorRoster DL DR

/-- Keep the actual fine inclusion, length and paid occupied
comparison of a named entering carrier. -/
def rightFinePacketCut (tag : RightCarryLabel period phasePeriod) :
    NativePacketCut D.residuePalette embed (enc[tag]).word (enc[tag]).currents Fine where
  chart := (enc[tag]).ambientInclusion
  gauge := (enc[tag]).encoded.cut.gauge
  isometry := (enc[tag]).ambientInclusion_isometry
  projector := C.paidRightSuffixComparison DL DR tag
  projectorScale := ((roster).entranceCompletion coupons (.inr ⟨(.inl tag,.inl tag),rfl⟩)).firedPayment.scale
  projectorRead := C.paidRightSuffixComparison_map DL DR tag

variable (s : Adjacent period phasePeriod)

local notation "cut[" tag "]" => C.rightFinePacketCut DL DR tag
local notation "first" => cut[s.val.1]
local notation "last" => cut[s.val.2]
local notation "parent" => cut[joined s]

omit [Nonempty (Fin q)] in
theorem orderedCopy_apply {a b : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (J : Matrix (Fin a → Colour) X ℂ) (S : Matrix (Fin b → Colour) X ℂ)
    (x : Fin a → Colour) (y : Fin b → Colour) (j : X) :
    (orderedProductChart J S * (coordinateCopy (C := X))) (Fin.append x y) j = J x j * S y j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (j,j)]
  · have index : (Fin.appendEquiv a b).symm (Fin.append x y) = (x,y) :=
      (Fin.appendEquiv a b).symm_apply_apply (x,y)
    simp only [orderedProductChart,Matrix.submatrix_apply,index,coordinateCopy,ite_true,mul_one]
    rfl
  · intro v _ off
    simp only [coordinateCopy,ite_eq_right off,mul_zero]
  · simp

/-- The exact ordered old splitter is a paid COPY map from the
parent class chart to its two actual outgoing charts. -/
def paidRightFineSplit :
    (parent).PaidMap ((first).tensor last) (coordinateCopy (C := Fine)) where
  placed := C.paidSplitRectangle DL DR s
  scale := ((roster).entranceCompletion coupons (.inl (generatorNumber (.inl (s,false))))).firedPayment.scale
  read := by
    ext y x
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv _ _).surjective y
    rw [Matrix.map_apply]
    change embed ((C.paidSplitRectangle DL DR s).table (Fin.append a b) x) = _
    rw [C.paidSplitRectangle_map_apply DL DR s x a b]
    let J : Matrix (Fin (enc[s.val.1]).arity → Colour) Fine ℂ := (enc[s.val.1]).ambientInclusion
    let K : Matrix (Fin (enc[s.val.2]).arity → Colour) Fine ℂ := (enc[s.val.2]).ambientInclusion
    let S : Matrix (Fin (enc[joined s]).arity → Colour) Fine ℂ := (enc[joined s]).ambientInclusion
    change _ = C.paidSplitRectangleMultiplier DL DR s *
      (orderedProductChart J K * (coordinateCopy (C := Fine)) * Sᴴ) (Fin.append a b) x
    rw [Matrix.mul_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [orderedCopy_apply,Matrix.conjTranspose_apply]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
