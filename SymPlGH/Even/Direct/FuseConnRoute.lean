module

public import SymPlGH.Even.Direct.FuseConnRot
public import SymPlGH.Even.Direct.Route.RouteCircleCuts
public import SymPlGH.Even.Direct.Route.RouteShapesFinal

/-!
# The transport of the route continues the letters it copies

Lemmas 14.34 and 14.37 (Lemma 14.34: the transports continue the letters of the word they
cross). At the route the transport label is of list `1` (`routeListOne_transportLabel`) and its table source reads
every output letter but the new current at the input before it (`route_transport_continues`), so the rotations of the
normal form of a fusion keep the strands of its nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle
  SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The transport of the route continues the letters it copies**: its label is of list `1`, and its table source
reads the output `j ≥ 1` at the input `j - 1`. -/
theorem route_transport_continues :
    (routeTable X (routeTyping X)).TransportContinues (routeCutListOne X) (routeCutTsrc X) :=
  ⟨routeListOne_transportLabel X, fun n k j => (routeTable X (routeTyping X)).letterSrcAt_transportLabel _ n k j⟩

end SymPlGH.Record.Direct
