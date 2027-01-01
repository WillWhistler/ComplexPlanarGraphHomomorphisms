module

public import SymPlGH.Even.Direct.FuseJoins
public import SymPlGH.Even.Direct.FuseConnStarts
public import SymPlGH.Even.Direct.FuseConnRoute

/-!
# The strand correspondence of the fusion holds

Lemma 14.23 (the fusion of a disk cuts ribbons at a contour
and restores them by caps; the strands run through the owners and start once).

The two statements of the strand correspondence of the fusion writer hold whenever the transport continues the letters
it copies: the fused owner joins what the disk joined (`ReplayTable.FoldedExtraction.fuseJoinsStmt_of`, from
`fuseWrite_localJoins`) and the node starts of the new state continue those of the state
(`ReplayTable.FoldedExtraction.fuseStartsStmt_of`, from `fuseWrite_newNodeStarts`). At the route the transport does
(`route_transport_continues`), so both hold there for every folded extraction of the table of the route
(`route_fuse_joins`, `route_fuse_starts`).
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

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The fused owner joins what the disk joined** (for Lemma 14.13) when the transport continues the letters it
copies. -/
theorem fuseJoinsStmt_of (htr : T.TransportContinues listOne tsrc) : X.FuseJoinsStmt listOne tsrc :=
  fun st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined =>
    X.fuseWrite_localJoins htr st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined

/-- **The node starts of the new state continue node starts of the state** (for Lemma 14.13) when the transport
continues the letters it copies. -/
theorem fuseStartsStmt_of (htr : T.TransportContinues listOne tsrc) : X.FuseStartsStmt listOne tsrc :=
  fun st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined hown hO lens =>
    X.fuseWrite_newNodeStarts htr st O Z IO Bd wf hn kinds recNodes ports nd bd_out bdNd in_names oldBased plane joined
      hown hO lens

end ReplayTable.FoldedExtraction

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the route the fused owner joins what the disk joined**, for every folded extraction of its table. -/
theorem route_fuse_joins (X' : (routeTable X (routeTyping X)).FoldedExtraction) :
    X'.FuseJoinsStmt (routeCutListOne X) (routeCutTsrc X) :=
  X'.fuseJoinsStmt_of (route_transport_continues X)

/-- **At the route the node starts of the fused owner continue node starts of the disk**, for every folded extraction
of its table. -/
theorem route_fuse_starts (X' : (routeTable X (routeTyping X)).FoldedExtraction) :
    X'.FuseStartsStmt (routeCutListOne X) (routeCutTsrc X) :=
  X'.fuseStartsStmt_of (route_transport_continues X)

end SymPlGH.Record.Direct
