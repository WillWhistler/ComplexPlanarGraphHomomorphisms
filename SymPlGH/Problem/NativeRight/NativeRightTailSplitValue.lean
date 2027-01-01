module

public import SymPlGH.Problem.NativeRight.NativeRightTailSplitRectangle

/-!
# Value of the paid splitter on the original three incidence charts

The two output cuts keep their own ambient inclusions and gauges.
The original trivalent COPY contributes the same fine coordinate at
both outputs, with the exact field payment of the fired graph.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open SymPlGH.TwoSorted.NativeMarkedSourcePacket SymPlGH.TwoSorted.MarkedRectangularOperator
open Matrix
open scoped Matrix Classical BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {N : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "enc[" a "]" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) a
local notation "genRoster" => C.generatorRoster DL DR
local notation "coupons" => C.numberedGeneratorCoupons DL DR
local notation "index[" a "]" => generatorNumber (Sum.inl (a,false) : Gen)
local notation "Colour" => Fin q ⊕ Fin q
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "embed" => D.presentation.field.complexEmbedding

variable (s : RightCarryLabel.Adjacent period phasePeriod)

/-- The field payment printed with the actual old splitter. -/
def paidSplitRectangleScale : D.presentation.field.K :=
  ((genRoster).completedFixedCouponReceipt coupons index[s]).2

/-- The physical multiplier includes the two output gauges and
the original entering parent's gauge. -/
def paidSplitRectangleMultiplier : ℂ :=
  embed (C.paidSplitRectangleScale DL DR s) *
    (↑((enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge /
      (enc[RightCarryLabel.joined s]).encoded.cut.gauge : ℂˣ) : ℂ)

/-- The pair encoding gauge is the product of the two gauges. -/
theorem pairEncoding_gauge :
    (C.pairEncoding DL DR s).encoded.cut.gauge =
      (enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge := by
  change (enc[s.val.1]).encoded.cut.gauge * (C.suffixRebased DL DR s).encoded.cut.gauge = _
  exact congrArg ((enc[s.val.1]).encoded.cut.gauge * ·)
    (retypeStartEncoding_gauge s.property.symm (enc[s.val.2]))

private theorem mul_coordinateCopy {U V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix U (V × V) ℂ) (a : U) (v : V) :
    (M * (coordinateCopy (C := V))) a v = M a (v,v) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (v,v)]
  · simp only [coordinateCopy,ite_true,mul_one]
  · intro p _ ne
    simp only [coordinateCopy,ite_eq_right ne,mul_zero]
  · simp

/-- The table of the numbered old splitter has the precise
field factor and its three actual physical inclusion reads. -/
theorem paidSplitRectangle_map_apply
    (x : Fin (enc[RightCarryLabel.joined s]).arity → Colour)
    (a : Fin (enc[s.val.1]).arity → Colour) (b : Fin (enc[s.val.2]).arity → Colour) :
    embed ((C.paidSplitRectangle DL DR s).table (Fin.append a b) x) =
      C.paidSplitRectangleMultiplier DL DR s *
        ∑ j : Fine, ((enc[s.val.1]).ambientInclusion a j * (enc[s.val.2]).ambientInclusion b j) *
          star ((enc[RightCarryLabel.joined s]).ambientInclusion x j) := by
  rw [C.paidSplitRectangle_table DL DR s]
  let b' := b ∘ Fin.cast (retypeStartEncoding_arity s.property.symm (enc[s.val.2]))
  let first := enc[RightCarryLabel.joined s]
  let output := C.pairEncoding DL DR s
  let _ := first.finiteIndex
  let _ := first.decidableIndex
  let _ := output.finiteIndex
  let _ := output.decidableIndex
  let parentChart : Matrix (Fin first.arity → Colour) Fine ℂ := first.ambientInclusion
  have read := (genRoster).completedFixedCouponRectangleAt_map coupons index[s]
    (C.generatorCoupon DL DR (.inl (s,false))) (C.numberedGeneratorCoupons_read DL DR _)
  change (C.originalSplitRectangle DL DR s).table.map embed =
    (embed (C.paidSplitRectangleScale DL DR s) * (↑(output.encoded.cut.gauge /
      first.encoded.cut.gauge : ℂˣ) : ℂ)) • (output.ambientInclusion * (coordinateCopy (C := Fine)) *
        parentChartᴴ) at read
  have gauge : output.encoded.cut.gauge = (enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge :=
    C.pairEncoding_gauge DL DR s
  rw [gauge] at read
  change embed ((C.originalSplitRectangle DL DR s).table (Fin.append a b') x) = _
  rw [← Matrix.map_apply (f := embed) (M := (C.originalSplitRectangle DL DR s).table),read]
  simp only [Matrix.smul_apply,smul_eq_mul]
  apply congrArg ((C.paidSplitRectangleMultiplier DL DR s) * ·)
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_coordinateCopy,Matrix.conjTranspose_apply]
  change _ = _ * star (parentChart x j)
  have paired := NativeSourceOneEncoding.tensor_ambientInclusion_apply DL.control DR.control
    (enc[s.val.1]) (C.suffixRebased DL DR s) a b' j j
  change output.ambientInclusion (Fin.append a b') (j,j) =
    (enc[s.val.1]).ambientInclusion a j * (C.suffixRebased DL DR s).ambientInclusion b' j at paired
  rw [paired]
  have right : (C.suffixRebased DL DR s).ambientInclusion b' j = (enc[s.val.2]).ambientInclusion b j :=
    retypeStartEncoding_ambientInclusion s.property.symm (enc[s.val.2]) b j
  rw [right]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
