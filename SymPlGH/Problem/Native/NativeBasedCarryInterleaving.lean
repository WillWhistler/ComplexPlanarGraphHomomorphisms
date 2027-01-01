module

public import SymPlGH.Problem.Native.NativeBasedCarrySplitValue
public import SymPlGH.Problem.NativeRight.NativeRightFineInterleavedPayment

/-!
# Split a based old carrier with its matching host colour

The actual fine split, the paid host COPY and the inverse
own-shore passage produce two ordered old-and-host pairs.
Their matched coordinate law is independent of the chosen base.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (base : NativeSourceUnit period phasePeriod) (s : RightCarryLabel.Adjacent period phasePeriod)

local notation "F[" t "]" => C.basedFinePacketCut DL DR base t
local notation "parent" => F[RightCarryLabel.joined s]
local notation "arm" => F[s.val.1]
local notation "suffix" => F[s.val.2]
local notation "host" => DR.control.hostPacketCut
local notation "I" => Fin q
local notation "rows" => rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2
local notation "Fine" => FieldReaderClass rows

def separate_nativeBasedCarryInterleaving :=
  ((C.basedFineSplit DL DR base s).tensor (PaidMap.identity host)).associateOutputRight

def duplicate_nativeBasedCarryInterleaving :=
  (PaidMap.identity (arm)).tensor (((PaidMap.identity (suffix)).tensor DR.control.paidHostCopy).associateOutputLeft)

def distribute_nativeBasedCarryInterleaving :=
  ((PaidMap.identity (arm)).tensor
    (((C.basedFineHostExchange DL DR base s.val.2).tensor
        (PaidMap.identity host)).associateOutputRight)).associateOutputLeft

/-- The actual original split and suffix passage pay for both
ordered pairs on the chosen fine charts. -/
def basedFineInterleavedSplit :
    Σ f : Matrix ((Fine × I) × (Fine × I)) (Fine × I) ℂ,
      ((parent).tensor host).PaidMap (((arm).tensor host).tensor ((suffix).tensor host)) f :=
  ⟨_,((C.separate_nativeBasedCarryInterleaving DL DR base s).series (C.duplicate_nativeBasedCarryInterleaving DL DR base s)).series (C.distribute_nativeBasedCarryInterleaving DL DR base s)⟩

/-- The based interleaved split has the coordinates of the paid right split. -/
theorem basedFineInterleavedSplit_coordinates :
    (C.basedFineInterleavedSplit DL DR base s).1 = (C.paidRightFineInterleavedSplit DL DR s).1 := rfl

/-- The closed-chart coordinate keeps the same fine class and
the same original host colour on both ordered outputs. -/
theorem basedFineInterleavedSplit_column (i : I) :
    let j := fieldReaderClass rows i
    (C.basedFineInterleavedSplit DL DR base s).1.col (j,i) = Pi.single ((j,i),(j,i)) 1 := by
  intro j
  rw [C.basedFineInterleavedSplit_coordinates DL DR base s]
  exact C.paidRightFineInterleavedSplit_column DL DR s i

set_option maxHeartbeats 600000 in
/-- The old chart lengths cancel in the paid original split on
the matched physical pair. -/
theorem basedFineInterleavedSplit_normalized (i : I) :
    let j := fieldReaderClass rows i
    let A := (parent).tensor host
    let B := ((arm).tensor host).tensor ((suffix).tensor host)
    let laid := (C.basedFineInterleavedSplit DL DR base s).2
    laid.placed.table.map D.presentation.field.complexEmbedding *ᵥ ((A.gauge : ℂ) • A.chart.col (j,i)) =
      D.presentation.field.complexEmbedding (laid.scale : D.presentation.field.K) •
        ((B.gauge : ℂ) • B.chart.col ((j,i),(j,i))) := by
  intro j A B laid
  have dual : A.chartᴴ *ᵥ A.chart.col (j,i) = Pi.single (j,i) 1 := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,A.isometry,Matrix.one_mulVec]
  rw [Matrix.mulVec_smul,laid.read,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dual,
    Matrix.mulVec_single_one, C.basedFineInterleavedSplit_column DL DR base s i, Matrix.mulVec_single_one, smul_smul,
        smul_smul]
  congr 1
  change (A.gauge : ℂ) * (D.presentation.field.complexEmbedding (laid.scale : D.presentation.field.K)
    * (↑(B.gauge / A.gauge) : ℂ)) = _
  rw [mul_left_comm,← Units.val_mul,mul_comm A.gauge,div_mul_cancel]

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
