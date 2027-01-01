module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafKit

/-!
# The decoder leaves of the evaluation expression at the route (Section 14.10, Lemma 14.47; Lemma 14.37)

At the kit of the route the decoder of every listed readout has the string of the readout wire followed by the strand
of its side as its target (`kitDec_output`), so it has as many outputs before its last as letters in the word of the
readout (`route_decOut`). So at the route the island cores of the evaluation expression of a covered record have their
decoder leaves and its leaves outside the island cores are transports (`route_decLeavesOut`), and the chain of every
letter of every leaf table that passes it is found (`route_islLeafChain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (K : RecordKit)

/-- **The decoder of a listed readout of the route has as many outputs before its last as letters in the word of
the readout.** -/
theorem route_decOut : ∀ s d, d ∈ (routeBlocks X).decs s →
    ∀ kd, kitDec X (routeBlocks X) (routeBanks X) ((routeBlocks X).label s d) = some kd →
      ((routeBlocks X).wl ((routeBlocks X).block s d)).length ≤
        (((plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).signature.output kd).dropLast).length :=
  fun s _ hd _ h => by rw [kitDec_output X s hd h]; simp

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐡𝐝₀" => (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- **At the route the evaluation expression has its leaves outside the island cores off the leaf labels and its
island cores have their decoder leaves.** -/
theorem route_decLeavesOut (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    LeavesOut (isIslandC (coreCloseL 𝐤))
      (privOutLeaf 𝐂𝐚𝐭 ws' (routeRail X) (fun _ => True) (couponArity (plusRD X 𝐑 𝐱).signature))
      (DecLeaves ws' (coreLeafL 𝐤)) 𝐜𝐄 :=
  kit_decLeavesOut X (routeBlocks X) (routeBanks X) K NT r hcov hold hin hdec (route_decOut X) sel starts ws' hws

/-- **At the route the chain of every letter of every leaf table of the evaluation expression that passes it is
found**: it starts at the reader of the outputs of the decoder of the leaf and runs along the two bands of the decoder
leaf and across the leaf. -/
theorem route_islLeafChain (NT : NodeTables (plusRD X 𝐑 𝐱).signature) (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (hdec : ∀ (i : ℕ) (t : RTree) (w : ℕ) (sg : Bool × ℕ × GPTree), r.exprs[i]? = some (.detached t w) →
      evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg → ∀ d ∈ sg.2.2.decs, d ∈ (routeBlocks X).decs sg.1)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (datumExpansionAt (plusLo X 𝐑 𝐱) 𝐡𝐝₀ rail
      (plusIslandTableI X (routeBlocks X) (routeBanks X))) ws' 𝐜𝐄 = some (E, ps))
    {o l : ℕ} {s t : ℕ × Bool} (he : (o, CExpr.table l s t) ∈ leavesFrom 𝐜𝐄 0)
    (hl : coreLeafL 𝐤 l = true) {k : ℕ} (hk : k < (portWordAt ws' t).length)
    (hp : privPasses X 𝐑 (coreLeafL 𝐤) ws' l s t k) :
    ∃ (v i₀ : ℕ), islLeafChain ws' 𝐜𝐄 o s k = some (v, [(some (FlowStep.band (i₀ + 1) k), true),
      (some (FlowStep.band i₀ (1 + k)), true), (some (FlowStep.cross o k), true)]) :=
  kit_islLeafChain X (routeBlocks X) (routeBanks X) K NT r hcov hold hin hdec (route_decOut X) sel starts ws' hws rail
    hE he hl hk hp

end SymPlGH.Paper.Section14Record
