module

public import SymPlGH.Even.Direct.Route.RouteDecoShape
public import SymPlGH.Even.Direct.Route.RouteEnvRoute
public import SymPlGH.Even.Direct.Route.RouteCutReps
public import SymPlGH.Even.Direct.Route.RouteCutRailCongr
public import SymPlGH.Even.Direct.Route.RouteCutsAt
public import SymPlGH.Even.Direct.HendsFlags

/-!
# The text of the route expands as the expression of an entry over the compressed program

Lemmas 14.34, 14.36 and 14.37.

At the respelled terminal state of the route the compiled expression with the readers at the cuts of its circles
expands over the words with the cuts as the compiled expression of the decorated replay over the decorated replay, when
the circles are cut at the cuts of the recipe datum and every representative start is read at the same end on both
sides (`routeDeco_expandVars_cut`); the latter is the expansion of the expression of an entry over the compressed
program, its ports moved by the address map of the table (`expandVars_routeExpr_decoFinalW`). So the text of the route
and the expression of an entry over the compressed program have one expansion (`routeText_expandVars_compact`). The
cuts of the circles of the route are those of its recipe datum (`routeCutsOf_respell`), and with the history of the
leaves the read ends agree (`hends_of_leafHistory`): `routeText_expandVars_route`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The text of the route and the expression of an entry over the compressed program have one expansion**
(Lemmas 14.34 and 14.37): at the respelled terminal state, when the circles are cut at the cuts of the
recipe datum of the route, every representative start is read at the same end of its ribbon in the replay of the starts
as in the drawing, and the port addresses of the decorated replay move to the compressed program with their words. -/
theorem routeText_expandVars_compact {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (cutsOf : MacroState → List (ℕ × ℕ)) (hcutsEq : cutsOf (respellState p) = (routeRecipeDatum X p).cuts)
    (hends : ∀ s ∈ labelStarts (respellState p),
      (((ribbonProgram (respellState p)).occs (wrapperAddr (respellState p) s.1))[s.2]?).map Prod.snd =
        (((drawingProg (respellState p)).occs (drawingAddr (respellState p) s.1))[s.2]?).map Prod.snd)
    (Sh : SharedPositions ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) {Pc : DecoProgram} {tab : List (ℕ × ℕ)}
    (hW : ∀ a, RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) a →
      a < (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).length ∧
      KeyRuns.phiOf tab a < Pc.length ∧
      Pc.word (KeyRuns.phiOf tab a) =
        (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word a) :
    CExpr.expandVars (routeCompileX X) (EvenDatumCore.routeWordsC cutsOf (respellState p))
        (routeCompileC X cutsOf (respellState p)) =
      CExpr.expandVars (routeCompileX X) (eraseDecorated (compactProg Sh Pc))
        (routeExpr (decoFinalW (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
          (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 tab) := by
  have h1 := expandVars_routeExpr_decoFinalW (routeTableSide X).NT (fun _ => routeRecipeDatum X p) (respellState p)
    (routeCompileX X) (routeTable X (routeTyping X)) hpos (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide_listOneNode X) Sh hW
  have h2 : (decoFinalW (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
      (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p) hpos
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
      (respellState p)).1 =
      compressReplayC (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).progOf
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).addrOf
        (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p).raOf
        (decoCapOf (routeTableSide X).NT (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p))
        (respellState p) :=
    finalW_fst (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X)) _ _ _ _ _ _ _ _ _
      (respellState p)
  have h3 := routeDeco_expandVars_cut X hT hprobes typed cutsOf hcutsEq hends
  exact h3.symm.trans ((congrArg (CExpr.expandVars (routeCompileX X) _) h2.symm).trans h1.symm)

/-- **The cuts of the circles of the route at the respelled terminal state are the cuts of its recipe datum**: the
cap words of the owners read old letters and letters of the strands only, where the rails and the letters off the old
letters agree (`routeCircleCuts_cutRail`). -/
theorem routeCutsOf_respell {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) :
    routeCutsOf X (respellState p) = (routeRecipeDatum X p).cuts := by
  have hT' := respellState_terminal (routeTable X (routeTyping X)) p hT hprobes
  have hrec : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r,
      ∀ a ∈ (respellState p).1.1.word w,
      a.1 ∈ (routeTable X (routeTyping X)).oldLetters ∨ a.1 = (routeTable X (routeTyping X)).L.strandL ∨
        a.1 = (routeTable X (routeTyping X)).L.strandR := by
    intro v hv r hr w hw a ha
    rcases hT'.oldNodes v hv with ⟨l, -, hl⟩ | ⟨r', hr', -, words⟩
    · rw [hr] at hl
      cases hl
    · rw [hr] at hr'
      cases hr'
      exact words w ((Expr.capAddrs_sublist r).subset hw) a ha
  exact (routeCircleCuts_cutRail (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    X (routeTyping X) hrec).symm

/-- **The text of the route at its cuts and the expression of an entry over the compressed program have one
expansion** (Lemmas 14.34 and 14.37): at the respelled terminal state with the history of its leaves,
when the port addresses of the decorated replay move to the compressed program with their words. -/
theorem routeText_expandVars_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hL : p.LeafHistory (routeTable X (routeTyping X)).oldLetters)
    (hpos : ∀ a, 0 < ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).readerCount a)
    (Sh : SharedPositions ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K))) {Pc : DecoProgram} {tab : List (ℕ × ℕ)}
    (hW : ∀ a, RoutePortAddr (fun _ => routeRecipeDatum X p) (respellState p) a →
      a < (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).length ∧
      KeyRuns.phiOf tab a < Pc.length ∧
      Pc.word (KeyRuns.phiOf tab a) =
        (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word a) :
    CExpr.expandVars (routeCompileX X) (EvenDatumCore.routeWordsC (routeCutsOf X) (respellState p))
        (routeCompileC X (routeCutsOf X) (respellState p)) =
      CExpr.expandVars (routeCompileX X) (eraseDecorated (compactProg Sh Pc))
        (routeExpr (decoFinalW (routeCompileX X) (routeTableSide X).NT (routeTable X (routeTyping X))
          (derivedDeco (routeTableSide X).NT fun _ => routeRecipeDatum X p) hpos
          (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
          (respellState p)).1 tab) :=
  routeText_expandVars_compact X hT hprobes typed hpos (routeCutsOf X) (routeCutsOf_respell X hT hprobes)
    (hends_of_leafHistory hT hprobes hL) Sh hW

end Route

end SymPlGH.Record.Direct
