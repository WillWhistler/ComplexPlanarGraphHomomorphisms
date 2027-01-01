module

public import SymPlGH.Problem.Native.NativeBasedCarryHostExchange
public import SymPlGH.Problem.NativeRight.NativeRightTailSplitValue

/-!
# The paid split on its three original based fine charts

The output rebracket separates the first arm from the retained
suffix. The same numbered coupon is COPY between their original
fine charts, with the actual printed field payment and all gauges.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeMarkedSourcePacket SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "Label" => RightCarryLabel period phasePeriod
local notation "Gen" => Generator period phasePeriod
local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "Colour" => Fin q ⊕ Fin q
local notation "emb" => D.presentation.field.complexEmbedding
local notation "roster" => C.basedGeneratorRoster DL DR base
local notation "coupons" => C.numberedBasedGeneratorCoupons DL DR base
local notation "index" => generatorNumber (Sum.inl (s,false) : Gen)
local notation "enc[" a "]" => (C.carryRosterAt DL DR base).encoding a
local notation "cut[" a "]" => C.basedFinePacketCut DL DR base a
local notation "parent" => RightCarryLabel.joined s

private abbrev rebased := (C.packetAt DL.control s.val.2).val.retypeStartEncoding s.property.symm enc[s.val.2]

private theorem paired_gauge :
    (C.pairEncodingAt DL DR base s).encoded.cut.gauge =
      (enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge := by
  change (enc[s.val.1]).encoded.cut.gauge * (rebased DL DR C base s).encoded.cut.gauge = _
  exact congrArg ((enc[s.val.1]).encoded.cut.gauge * ·)
    (retypeStartEncoding_gauge s.property.symm (enc[s.val.2]))

theorem mulCopy {U V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix U (V × V) ℂ) (a : U) (v : V) :
    (M * (coordinateCopy (C := V))) a v = M a (v,v) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (v,v)]
  · simp only [coordinateCopy,ite_true,mul_one]
  · intro p _ ne
    simp only [coordinateCopy,ite_eq_right ne,mul_zero]
  · simp

/-- The retyped split still has the original occupied COPY table
at the exact two ordered physical output pins. -/
theorem basedCarrySplit_map_apply
    (x : Fin (enc[parent]).arity → Colour)
    (a : Fin (enc[s.val.1]).arity → Colour) (b : Fin (enc[s.val.2]).arity → Colour) :
    let scale := ((roster).completedFixedCouponReceipt (coupons) (index)).2
    let gain : ℂ := emb scale * (↑((enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge /
      (enc[parent]).encoded.cut.gauge : ℂˣ) : ℂ)
    emb ((C.basedCarrySplitRectangle DL DR base s).table (Fin.append a b) x) =
      gain * ∑ j : Fine, ((enc[s.val.1]).ambientInclusion a j * (enc[s.val.2]).ambientInclusion b j) *
        star ((enc[parent]).ambientInclusion x j) := by
  intro scale gain
  rw [C.basedCarrySplitRectangle_table DL DR base s]
  let b' := b ∘ Fin.cast (retypeStartEncoding_arity s.property.symm (enc[s.val.2]))
  let first := enc[parent]
  let output := C.pairEncodingAt DL DR base s
  let _ := first.finiteIndex
  let _ := first.decidableIndex
  let _ := output.finiteIndex
  let H : Matrix (Fin first.arity → Colour) (Fine) ℂ := first.ambientInclusion
  have read := C.basedGeneratorSplit_map DL DR base s
  change (C.basedGeneratorSplit DL DR base s).table.map emb =
    (emb scale * (↑(output.encoded.cut.gauge / first.encoded.cut.gauge : ℂˣ) : ℂ)) •
        (output.ambientInclusion * (coordinateCopy (C := (Fine))) * Hᴴ) at read
  rw [show output.encoded.cut.gauge = (enc[s.val.1]).encoded.cut.gauge * (enc[s.val.2]).encoded.cut.gauge
    from paired_gauge DL DR C base s] at read
  change emb ((C.basedGeneratorSplit DL DR base s).table (Fin.append a b') x) = _
  rw [← Matrix.map_apply (f := emb) (M := (C.basedGeneratorSplit DL DR base s).table),read]
  simp only [Matrix.smul_apply,smul_eq_mul]
  apply congrArg (gain * ·)
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [mulCopy,Matrix.conjTranspose_apply]
  have paired := NativeSourceOneEncoding.tensor_ambientInclusion_apply DL.control DR.control
    (enc[s.val.1]) (rebased DL DR C base s) a b' j j
  change output.ambientInclusion (Fin.append a b') (j,j) = _ at paired
  rw [paired,retypeStartEncoding_ambientInclusion]

/-- Pay the same typed based split between the two separate
original fine charts. -/
def basedFineSplit :
    cut[parent].PaidMap (cut[s.val.1].tensor cut[s.val.2]) (coordinateCopy (C := (Fine))) where
  placed := C.basedCarrySplitRectangle DL DR base s
  scale := ((roster).entranceCompletion (coupons) (.inl (index))).firedPayment.scale
  read := by
    ext y x
    obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv _ _).surjective y
    rw [Matrix.map_apply]
    change emb ((C.basedCarrySplitRectangle DL DR base s).table (Fin.append a b) x) = _
    rw [C.basedCarrySplit_map_apply DL DR base s]
    let J : Matrix (Fin (enc[s.val.1]).arity → Colour) (Fine) ℂ := (enc[s.val.1]).ambientInclusion
    let H : Matrix (Fin (enc[s.val.2]).arity → Colour) (Fine) ℂ := (enc[s.val.2]).ambientInclusion
    let G : Matrix (Fin (enc[parent]).arity → Colour) (Fine) ℂ := (enc[parent]).ambientInclusion
    change _ = _ * (orderedProductChart J H * (coordinateCopy (C := (Fine))) * Gᴴ) (Fin.append a b) x
    congr 1
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [mulCopy,Matrix.conjTranspose_apply]
    have indices : (Fin.appendEquiv _ _).symm (Fin.append a b) = (a,b) :=
      (Fin.appendEquiv _ _).symm_apply_apply (a,b)
    simp only [orderedProductChart,Matrix.submatrix_apply,indices]
    rfl

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
