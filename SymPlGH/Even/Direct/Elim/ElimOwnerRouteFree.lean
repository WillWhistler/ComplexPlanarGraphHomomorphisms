module

public import SymPlGH.Even.Direct.Elim.ElimOwnerFreeEnds
public import SymPlGH.Even.Direct.Route.RouteOwnerInputs
public import SymPlGH.Even.Direct.OwnerStartFacts

/-!
# The free entering ends of the owners of the route are starts

Lemmas 14.23, 14.34 and 14.37.

At an owner of the respelled terminal state with the facts of its starts (`OwnerStartFacts`) whose occurrences read the
empty word, a free end at which a strand off the rails enters its letter, off the target, is a start: the output of
an occurrence, the new current or the current argument of a transport (`anchorEnd_of_freeEnd_route`). The inputs
without a partner of its tables of list `1` are current arguments of transports, inputs of closures or rails
(`routeOwnerTables_joinPartner_none_in`), its outputs without a partner new currents or rails
(`OwnerStartFacts.freeOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A free end at which a strand off the rails enters its letter, off the target of an owner of the route, is a
start** (Lemmas 14.23, 14.34 and 14.37): the output of an occurrence, the new current or the current
argument of a transport. -/
theorem anchorEnd_of_freeEnd_route {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    {v : MacroVertex} (hv : v ∈ (respellState p).1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
    {cw cv : ℕ → List AccTerm} {P : DecoProgram}
    {Xc : CompressedExpansion ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature}
    {letterCup : ∀ a : Letter, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature [] [Xc.letterOf a, Xc.letterOf (dualLetter a)]}
    {carries : Fin ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature.coupons → Bool}
    {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
    {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm)}
    {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel ((routeDatumAt X (routeTyping X)).datum
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) AccTerm) → Prop}
    {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg}
    (F : OwnerStartFacts (routeTableSide X).NT ws ra cutsAt segs cw cv P Xc letterCup carries tabOrig tabSteps tabV
      (routeRail X) TableOK (respellState p).1.1 (routeTableSide X).NT.listOne
      (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) chartL lab r)
    (hocc : r.OccEmpty (respellState p).1.1 (routeTableSide X).NT.listOne)
    {s : (ℕ × ℕ) × Bool}
    (hs : Expr.FreeEnd (respellState p).1.1 (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) lab r s)
    (hoff : routeRail X (Expr.letterOf (respellState p).1.1 s.1) = false) :
    Expr.AnchorEnd (respellState p).1.1 (routeTableSide X).NT.listOne (routeTable X (routeTyping X)).transportLabel
      r s := by
  refine Expr.anchorEnd_of_freeEnd F.nodup F.once F.typed F.labTyped F.cont F.railDual F.srcEnds hocc F.freeOut
    (fun c hc hl i hi hnone => ?_) (fun c hc h0 => ⟨F.tlOne c hc h0, fun n m j => ?_⟩) F.anchored F.starts hs hoff
  · rcases routeOwnerTables_joinPartner_none_in X hT typed v hv r hr c hc hl i hi hnone with
      h | ⟨hne, s', ch, N, hrc, hN⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hne, fun n m j => letterSrcAt_eq_none_of_cl hne hrc n m j, N, hN⟩)
    · exact Or.inr (Or.inr h)
  · simp [letterSrcAt, tableSrcAt, h0]

end Route

end SymPlGH.Record.Direct
