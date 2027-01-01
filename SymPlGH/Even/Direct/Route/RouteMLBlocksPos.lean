module

public import SymPlGH.Even.Direct.Route.RouteMoritaLines
public import SymPlGH.Evaluation.Odd.Record.BlockLinks

/-!
# The Morita lines of the route have a block

Lemma 14.36: the Morita lines of the typed datum of the route (`routeML`) have a block, the
block of the reading (`MoritaLines.readingBlock`), so their number of blocks is positive (`routeML_blocks_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The Morita lines of the route have a block**: the block of the reading. -/
theorem routeML_blocks_pos : 0 < (routeML X).blocks :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (routeML X).readingBlock.isLt

end Route

end SymPlGH.Record.Direct
