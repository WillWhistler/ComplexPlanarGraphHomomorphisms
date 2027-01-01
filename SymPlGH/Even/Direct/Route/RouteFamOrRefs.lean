module

public import SymPlGH.Even.Direct.Route.RouteReadNodeSorts
public import SymPlGH.Even.Direct.Route.RouteFamOrSplit

/-!
# The nodes read by the oracle of the base of the walks of the route

Lemmas 14.34, 14.36 and 14.37.

The oracle of the base of the walk at an input refers only to the empty node and to typed copies of nodes of the program
of the route passing the sort condition of the keys (`refsIn_routeFamOr_sorts`): it is the oracle of the base at the
program of the route (`routeFamOr_split`), which reads such nodes (`refsIn_routeBaseOr_sorts`). This is the premise
`hOr` of `routeTermNodes_hrefsV` at the oracle of the reads of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)


open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph
open SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Frames

section Route

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The lifted letters of the route on the letters of its untyped datum. -/
local notation "𝔗" => routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))

set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝔘" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The expansion of the texts of the route. -/
local notation "𝔛" => (routeDatumAt X (routeTyping X)).routeExpansion (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeRail X) (routeTableSide X).table

variable {Ctx : Type} {bits : BitEncoding Ctx} (st : Ctx → MacroState)

set_option hygiene false in
/-- The word program of the state of a context. -/
local notation "𝔴" => fun x => EvenDatumCore.routeWordsC (routeCutsOf X) (st x)

set_option hygiene false in
/-- The compressed expression of the state of a context. -/
local notation "𝔠" => fun x => (routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table
  (routeTableSide X).NT (routeCutsOf X) (st x)

variable (e₀ : Ctx → OExpr (𝔘).signature [] []) (ps : Ctx → List ℕ)
  (hE : ∀ x, CExpr.expandVars 𝔛 (𝔴 x) (𝔠 x) = some (⟨[], [], e₀ x⟩, ps x))
  (mk : Ctx → StartMarks) (PP : Program Ctx DecoProgram bits decoProgramBits) (x : Ctx)

set_option hygiene false in
/-- The start readers of the labels at the route. -/
local notation "𝔯" => routeWordLabelStarts X st mk PP

include hE in
/-- **The oracle of the base of the walk at an input refers only to the empty node and to typed copies of nodes passing
the sort condition of the keys** (Lemmas 14.34, 14.36 and 14.37), when the straight-line program of the
keys of the input is the program of the keys of its state and the program of the context is the compressed program of
the walk: `refsIn_routeBaseOr_sorts` at the oracle of the base at the program of the route (`routeFamOr_split`). -/
theorem refsIn_routeFamOr_sorts {p : MacroState} (hstp : st x = respellState p)
    (hT : TerminalState (routeTable X (routeTyping X)) p) (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    (letterCup : ∀ a : Letter, OExpr (routeRd X).signature [] [(routeEx X).letterOf a,
      (routeEx X).letterOf (dualLetter a)])
    (hmkp : (mk x).1 = (routeTypingMarks X p (fun _ _ => []) (fun _ _ => []) (fun _ _ => [])).1)
    (hcutsEq : routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts)
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hfind : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ (routeDeco X p).prog (respellState p) →
      (PP.run x).findSome? (nodeLetterAt t.2) = some t.1.1)
    (pf : Ctx → MacroState) (hpf : pf x = p)
    (TPf : Ctx → TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (ssf : Ctx → List CEnd) (rdf : Ctx → ℕ → ℕ → List (ℕ × ℕ)) (Sf : Ctx → KeySLP)
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p)
        (ssf x))
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) (rdf x))
    (hS : Sf x = routeKeyWord X p) (hPP : PP.run x = routeFamPf X pf hpos TPf ssf rdf Sf x)
    (hw : ∀ off, (((moveOrigins (routeTab X p) (routeOriginTable X p hpos)).lookup off).getD []).any
        (pieceHasRail (routeProgR X p hpos (TPf x) (ssf x) (rdf x)) (routeRail X)) = true → ∀ w b s e p',
          (.inr (w, b, s, e, p') : KeyPiece (routeRd X)) ∈
            ((moveOrigins (routeTab X p) (routeOriginTable X p hpos)).lookup off).getD [] →
            w < (routePc X p).length)
    (c : CExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature) (Wo : List GroupWordNode) (leafFlag : ℕ → Bool)
    (Y : List (Fin (textLabelCount (routeTDatum X)))) (off : ℕ) :
    RefsIn (fun j => j = 0 ∨ TypedNodeIn (Equiv.Perm (ClassVariant D DL DR C))
        (TabNodeSorts 𝔗 (𝔛).letterOf (𝔯 x) (PP.run x)) j)
      (routeBaseOr X (routeFamPf X pf hpos TPf ssf rdf Sf x) c (routeFamTm X pf hpos TPf ssf rdf Sf x) Wo leafFlag Y
        off) := by
  subst hpf
  rw [routeFamOr_split X pf hpos TPf ssf rdf Sf x hS c Wo leafFlag Y]
  exact refsIn_routeBaseOr_sorts X st e₀ ps hE mk PP x hstp hT hprobes typed hlabels hLC hpos letterCup hmkp hcutsEq hL
    hfind (TPf x) hss hrd (hPP.trans (routeFamPf_eq_routeProgR X pf hpos TPf ssf rdf Sf x hS)) (routeTab X (pf x))
    (routeOriginTable X (pf x) hpos) hw _ _ c Wo leafFlag Y off

end Route

end SymPlGH.Record.Direct
