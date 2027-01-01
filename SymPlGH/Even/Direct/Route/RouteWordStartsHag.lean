module

public import SymPlGH.Even.Direct.Route.RouteWordMarks

/-!
# The premises of the agreement of the starts of the word tables of the route

Lemmas 14.34, 14.36 and 14.37: every strand of the expansion (Lemma 14.23) has a chosen start with a variable `x_τ`,
a position of the code of its reader.

At a context whose state is the respelled state of a terminal route-typed state and whose marks are its typing starts,
the expression of the decorated replay has the expansion of the text (`routeDeco_expandVars_cut`), so the two have the
same kinds of variables (`varKinds_congr_expand`). The typing starts are reader variables of letters of the sorts of
their labels (`routeTypingMarks_kinds`), so every mark is a reader variable of the text (`routeWordMarks_hkind`), and a
letter carrying the name and label of a letter node of the decorated replay reads as many slots as the letter of every
mark of its label (`routeWordMarks_hsortP`, by `labelSort_of_letterNames`). A tuple of codes decoding at the kinds of
the variables of an expression with the same expansion (the domain of the entry, `RouteDom`) has the code of every
mark below the readers of its letter (`routeWordMarks_hdec`). These are the premises `hkind`, `hsortP` and `hdec` of
`routeWordStarts_agree`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.Record.Direct.CompileProg (NB BB nameLetterProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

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

set_option hygiene false in
/-- The matrices of the coupons of the route. -/
local notation "𝔪" => routeMat (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

set_option hygiene false in
/-- The readers of the typed letters of the route are those of their untyped letters. -/
local notation "𝔥" => routeTD_readerCount_lifted X (routeTyping X) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

set_option hygiene false in
/-- The copy reorders of the route. -/
local notation "𝔰" => copySigma (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))

set_option hygiene false in
/-- The laws of the typed datum of the route. -/
local notation "𝔩" => routeTD_laws X (routeTyping X)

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
  {ws' : WordProgram} {c' : CExpr (𝔘).signature} (h' : CExpr.expandVars 𝔛 ws' c' = some (⟨[], [], e₀ x⟩, ps x))

include hE in
/-- **Every start mark of the word tables of the route is a reader variable of the text** (Lemmas 14.34 and 14.37; the
premise `hkind` of `routeWordStarts_agree`): at a context whose state is the respelled state of a terminal route-typed
state with its owner labels and label components, whose marks are its typing starts, the expression of the decorated
replay has the expansion of the text and its typing starts are reader variables (`routeTypingMarks_kinds`). -/
theorem routeWordMarks_hkind {p : MacroState} (hstp : st x = respellState p)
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
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters) :
    ∀ s ∈ (mk x).1, ∃ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') := by
  have hx : CExpr.expandVars 𝔛 (EvenDatumCore.routeWordsC (routeCutsOf X) (respellState p))
      ((routeDatumAt X (routeTyping X)).routeCC (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
        (routeTable X (routeTyping X)) (routeRail X) (routeTableSide X).table (routeTableSide X).NT (routeCutsOf X)
        (respellState p)) = some (⟨[], [], e₀ x⟩, ps x) := by
    rw [← hstp]
    exact hE x
  have h₀ := (routeDeco_expandVars_cut X hT hprobes typed (routeCutsOf X) hcutsEq
    (hends_of_leafHistory hT hprobes hL)).trans hx
  obtain ⟨hread, -⟩ := routeTypingMarks_kinds X hT hprobes typed hlabels hLC hpos letterCup (fun _ _ => [])
    (fun _ _ => []) (fun _ _ => [])
  intro s hs
  rw [hmkp] at hs
  obtain ⟨a, ha⟩ := hread s hs
  rw [varKinds_congr_expand 𝔛 h₀ (hE x)] at ha
  exact ⟨a, ha⟩

include hE h' in
/-- **The code of every mark lies below the readers of its letter** (Lemma 14.36; the premise `hdec` of
`routeWordStarts_agree`) when the codes decode at the kinds of the variables of an expression with the expansion of
the text (`hdecY`, the domain of the entry `RouteDom`), the readers there being those of the untyped datum. -/
theorem routeWordMarks_hdec {G : Type} {d : ℕ} (code : G ↪ Fin d) (readers : Fin (𝔘).letters → ℕ)
    (hrd : ∀ a, readers a = (𝔘).readerCount a) (y : List (Fin d))
    (hdecY : ∀ (j : ℕ) (k : Option (Fin (𝔘).letters)) (t : Fin d), (CExpr.varKinds c')[j]? = some k → y[j]? = some t →
      LabelDecodesL readers code k t) :
    ∀ s ∈ (mk x).1, ∀ a', (CExpr.varKinds (𝔠 x))[s.2]? = some (some a') →
      ∀ t, y[s.2]? = some t → (t : ℕ) < (𝔘).readerCount a' := by
  intro s _ a' ha' t ht
  rw [← varKinds_congr_expand 𝔛 h' (hE x)] at ha'
  have h := hdecY s.2 (some a') t ha' ht
  rw [← hrd]
  exact h

end Route

end SymPlGH.Record.Direct
