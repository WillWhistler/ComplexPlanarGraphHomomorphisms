module

public import SymPlGH.Even.Direct.Elim.ElimValueDeco
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkLetterFit
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTurns

/-!
# The walk of an entry of the route reads the leaves and the lifts of the replay

Lemma 14.37 (every stored word has an immutable address; the address map carries the ports of the
compiled expression to nodes with the same words), Lemma 13.25. Moving the ports of an expression to
ports carrying the same words keeps the leaves at the lifts (`liftLeaf_mapAddr`) and the lifts of the turn coordinates
(`slotLiftsC_turnCoords_mapAddr`). At the route the expression of an entry is the compiled expression of the decorated
replay with its ports moved by the address map of the table to ports with the same words (`routeWalk_portsMoved`), so
the walk reads the leaves (`routeWalk_liftLeaf`) and the lifts (`routeWalk_slotLifts`) of the replay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.KeyRuns

section Moved

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) {ws ws' : WordProgram}
  {f : ℕ × Bool → ℕ × Bool}

/-- **Moving the ports to ports carrying the same words keeps the leaves at the lifts** Lemma 13.25. -/
theorem liftLeaf_mapAddr {d : ℕ} (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    liftLeaf T code (EvenProg.outPC T X ws') (c.mapAddr f) = liftLeaf T code (EvenProg.outPC T X ws) c := by
  funext y j
  unfold liftLeaf
  rw [occLifts_mapAddr T X 1 c hc]

/-- **Moving the ports to ports carrying the same words keeps the lifts of the turn coordinates.** -/
theorem slotLiftsC_turnCoords_mapAddr
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) (ρ : H)
    (c : CExpr R₀.signature) (hc : c.PortsMoved ws ws' f) :
    slotLiftsC T X ws' (turnCoords X letterCup ws') (EvenProg.outPC T X ws') ρ (c.mapAddr f) =
      slotLiftsC T X ws (turnCoords X letterCup ws) (EvenProg.outPC T X ws) ρ c :=
  slotLiftsC_mapAddr T X _ _ (fun e he => turnCoords_mapAddr X letterCup e he) ρ c hc

end Moved

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false

local notation "TT" => routeTable X (routeTyping X)
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
local notation "LO" => (routeTableSide X).NT.listOne
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts
local notation "DFW[" p ", " hpos "]" =>
  decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) (respellState p)

/-- **The expression of an entry of the route is the compiled expression of the decorated replay with its ports moved
to ports carrying the same words** (Lemma 14.34): the address map of the table carries every port address of the
compiled expression to a node of the compressed program with its word, placed before the standalone nodes of any
positions with sharing. -/
theorem routeWalk_portsMoved {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) :
    (DFW[p, hpos]).1.PortsMoved ((routeDeco X p).words (respellState p))
      (eraseDecorated (compactProg Sh PCW[p, S])) (fun q => (phiOf PHI[p, S] q.1, q.2)) :=
  portsMoved_compressDeco_compactProg (fun _ => routeRecipeDatum X p) (respellState p) Sh
    (fun a ha => routePhiOfW_ports X hT hprobes typed hlabels hLC hS a ha) _
    (addrsIn_decoFinalW_derived (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p) (routeEx X) TT
      hpos TLab CO (routeRail X) (routeTableSide_listOneNode X))

/-- **The compiled expression of the oracle of the decorated replay is the compressed replay.** -/
theorem routeDecoFinalW_fst {p : MacroState} (hpos : ∀ a, 0 < (routeRd X).readerCount a) :
    (DFW[p, hpos]).1 = compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf
      (routeDeco X p).addrOf (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p))
      (respellState p) := by
  unfold decoFinalW
  exact finalW_fst _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The walk of an entry of the route reads the leaves of the replay at the lifts** Lemma 13.25: the leaves
of the expression of the entry over the compact program are those of the compiled expression of the decorated replay
over its words. -/
theorem routeWalk_liftLeaf {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H]
    (Tl : LiftedLetters RT (routeRd X).letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) :
    liftLeaf Tl code (EvenProg.outPC Tl (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S])))
        (routeExpr (DFW[p, hpos]).1 PHI[p, S]) =
      liftLeaf Tl code (EvenProg.outPC Tl (routeEx X) ((routeDeco X p).words (respellState p)))
        (compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
          (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) :=
  by
  rw [← routeDecoFinalW_fst X hpos]
  exact liftLeaf_mapAddr Tl (routeEx X) code _ (routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos hS Sh)

/-- **The walk of an entry of the route reads the lifts of the turn coordinates of the replay** Lemma 14.37:
the lifts of the turn coordinates of the expression of the entry over the compact program are those of the compiled
expression of the decorated replay over its words. -/
theorem routeWalk_slotLifts {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S)
    (Sh : SharedPositions (routeRd X)) {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] [Fintype H]
    (Tl : LiftedLetters RT (routeRd X).letters H)
    (letterCup : ∀ a : Letter,
      OExpr (routeRd X).signature [] [(routeEx X).letterOf a, (routeEx X).letterOf (dualLetter a)]) (ρ : H) :
    slotLiftsC Tl (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S]))
        (turnCoords (routeEx X) letterCup (eraseDecorated (compactProg Sh PCW[p, S])))
        (EvenProg.outPC Tl (routeEx X) (eraseDecorated (compactProg Sh PCW[p, S]))) ρ
        (routeExpr (DFW[p, hpos]).1 PHI[p, S]) =
      slotLiftsC Tl (routeEx X) ((routeDeco X p).words (respellState p))
        (turnCoords (routeEx X) letterCup ((routeDeco X p).words (respellState p)))
        (EvenProg.outPC Tl (routeEx X) ((routeDeco X p).words (respellState p))) ρ
        (compressReplayC (routeEx X) (routeTableSide X).NT TT (routeDeco X p).progOf (routeDeco X p).addrOf
          (routeDeco X p).raOf (decoCapOf (routeTableSide X).NT (routeDeco X p)) (respellState p)) :=
  by
  rw [← routeDecoFinalW_fst X hpos]
  exact slotLiftsC_turnCoords_mapAddr Tl (routeEx X) letterCup ρ _
    (routeWalk_portsMoved X hT hprobes typed hlabels hLC hpos hS Sh)

end Route

end SymPlGH.Record.Direct
