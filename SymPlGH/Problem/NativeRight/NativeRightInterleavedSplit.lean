module

public import SymPlGH.Problem.NativeRight.NativeRightTailSplitValue
public import SymPlGH.Problem.NativeRight.NativeRightSuffixHostExchange
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSealedReturn

/-!
# One physical interleaved right split

Split the selected old carry, copy its host colour, and exchange the
middle two banks using the original suffix passage. The next work
pair is consecutive, with the emitted arm and host before it.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.NativeSourceOneRoster
open scoped Classical Matrix Kronecker BigOperators

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (s : RightCarryLabel.Adjacent period phasePeriod)

set_option quotPrecheck false in
local notation "arm" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) s.val.1
set_option quotPrecheck false in
local notation "suffix" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) s.val.2
local notation "parent" => NativeSourceOneRoster.encoding (C.sourceOneRoster DL DR) (RightCarryLabel.joined s)
local notation "host" => DR.control.hostPacketCut
local notation "copy" => MarkedCheckerboardWrapper.checkerboardControlCopy DR.control
local notation "site" => (fun _ : Fin 1 => true)
local notation "neutral" => (0 : Fin 1 → D.residuePalette.PortCurrent)

def separate_nativeRightInterleavedSplit :=
  ((C.paidSplitRectangle DL DR s).parallel (host).projector).associateOutputRight

def duplicate_nativeRightInterleavedSplit :=
  ((C.paidRightSuffixComparison DL DR s.val.1).parallel
    ((C.paidRightSuffixComparison DL DR s.val.2).parallel copy).associateOutputLeft)

def distribute_nativeRightInterleavedSplit :=
  ((C.paidRightSuffixComparison DL DR s.val.1).parallel
    (((C.paidRightSuffixHostExchange DL DR s.val.2).placed.parallel
        (host).projector).associateOutputRight)).associateOutputLeft

/-- The split has two consecutive signed outputs. Each starts
with its own old carrier and ends with its native host colour. -/
def interleavedRightSplit :
    MarkedRectangularOperator D.residuePalette (Fin.append (parent).word site)
      (Fin.append (Fin.append (arm).word site) (Fin.append (suffix).word site))
      (Fin.append (parent).currents neutral)
      (Fin.append (Fin.append (arm).currents neutral) (Fin.append (suffix).currents neutral)) :=
  ((C.separate_nativeRightInterleavedSplit DL DR s).series (C.duplicate_nativeRightInterleavedSplit DL DR s)).series (C.distribute_nativeRightInterleavedSplit DL DR s)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
