module

public import SymPlGH.Paper.Section14PlusXcnTraverse
public import SymPlGH.Paper.Section14PlusXcnPlace
public import SymPlGH.Paper.Section14PlusXcnRoot

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- The three lists agree at every reachable node, including across insertions. -/
theorem Record.xcn_all (hwt : r.WellTyped K) (hlin : r.ExprsLinear)
    (hshape : ExprsTgtShape r.exprs) (hb : Backward r.program) (wl : ℕ → Word)
    (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) :
    ∀ i o, WrapNodeAt Cat K r i o → Record.XcnAt Cat K r leg cands i o := by
  have hcupW : ∀ i p : ℕ, (r.exprs[i]? = some (.cup p) ∨ ∃ a n, r.exprs[i]? = some (.placeCup p a n)) →
      p < r.program.length := by
    rintro i p (h | ⟨a,n,h⟩) <;> exact hbelow _ (List.mem_of_getElem? h)
  apply Record.xcn_traverse Cat K r leg cands hshape hb wl hf ha hbelow
  intro i o p a n hw he h
  exact Record.xcn_placeCup Cat K r leg cands hw he hwt hlin hshape hb hcupW h

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X

set_option maxHeartbeats 3000000 in
/-- The node invariant at the initial occurrence of the actual root. -/
theorem plusXcn_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    Record.XcnAt 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0 := by
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  exact Record.xcn_all 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 hinv.typed hinv.exprLinear
    (H.concrete.pieces.outcome_tgtShape h) hinv.backward (routeBlocks X).wl rfl rfl hinv.exprsBelow
    r.rootNode 0 (c1_wrapNode_root H h)

/-- Each crossing at a wrap reads the specified letters of its original cup. -/
theorem plusWrapCrossCupLetter_run : PlusWrapCrossCupLetter X H :=
  plusWrapCrossCupLetter X H (fun _ _ _ h => plusXcn_root X H h)


end SymPlGH.Paper.Section14Record
