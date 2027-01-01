module

public import SymPlGH.Problem.Native.NativeLeftGlobalSegment
public import SymPlGH.Problem.Native.NativeHigherCarryPacketCut

/-!
# The original one-site carry columns with their chart lengths
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)
  (control : CheckerboardEncoderControl R side colour embed)
  (complete : ∀ x : Fin l ⊕ Fin r, shoreSide x = side → x ∈ Set.range colour)

end SymPlGH.TwoSorted.NativeCarryChart

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.NativeCarryChart
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  (leftControl : CheckerboardEncoderControl D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding)
  {rightControl : CheckerboardEncoderControl D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (tag : RightCarryLabel period phasePeriod)

local notation "rows" => rightPowerConjugateRows (P := D.presentation) rightControl.conjugate 2
local notation "read" => D.presentation.field.complexEmbedding
local notation "cut" => (C.original leftControl tag).packet.cut

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
