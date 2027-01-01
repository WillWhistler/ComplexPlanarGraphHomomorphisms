module

public import SymPlGH.Even.Direct.Route.RouteNodeTurns
public import SymPlGH.Even.Direct.Route.RouteTableUntwisted
public import SymPlGH.Even.Direct.Route.RouteTransportLines
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Even.Direct.Route.RouteOpenInputs
public import SymPlGH.Even.Direct.Route.RouteHLeaf
public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Route.RouteMoritaLines

/-!
# The transport entries of the route are line expressions

Section 14 and Lemma 14.37, read at the lifts of the letters (Lemma 14.24).

At a word node the conditions at the blocks are the condition at the node (`blocksFit_word`). At the route every entry
of the table of the table side at the transport label is a line expression at every lift
(`routeTableSide_transport_lineL`): it is the transport read of a guarded word (`routeTable_transportGuard`), whose
travelling word is a word of old letters and whose current is a bank current; the old letters are lines at every lift
(`routeGood_old`), the bank letters are old letters, and the transports keep the bank letters (`routeCur_closed`). So
the expansion of a table node at the transport label over the expansion of the route with unread rail caps is untwisted
and a line expression at every lift (`routeTable_transportFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **At a word node the conditions at the blocks are the condition at the node.** -/
theorem blocksFit_word {Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop} {c : CExpr S} {y : List (Fin d)}
    {off : ℕ} {ρ : H} (hw : IsWordNode c) (h : BlocksFit outP carries isIslandC Qb Qo c y off ρ) :
    Qb c y off ρ := by
  cases c with
  | table _ _ _ => exact h
  | identity _ => exact h
  | cup _ => exact h
  | cap _ => exact h
  | comp _ _ => exact hw.elim
  | tensor _ _ => exact hw.elim
  | occ _ => exact hw.elim
  | read _ => exact hw.elim
  | select _ => exact hw.elim

end Fit

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The transport entries of the table of the route are line expressions at every lift**
(Section 14 and Lemmas 14.24 and 14.37): an entry of the table of the table side of the route at the
transport label is the
transport read of a word of old letters from a bank current, and the old letters, the bank currents and their
transports are lines at every lift. -/
theorem routeTableSide_transport_lineL (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) {u v : Word}
    {e : OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)}
    (he : (routeTableSide X).table (routeTable X (routeTyping X)).transportLabel u v = some e) :
    LineL (routeML X) (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) s (routeDatumAt X (routeTyping X))) e := by
  rw [routeTableSide_table, (routeCouponsAt X (routeTyping X)).routeCoreTable_of_none (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) _ _ _ _ _ _ _ _
    (routeCoreOf_transportLabel X)] at he
  by_cases hch : (routeTable X (routeTyping X)).transportLabel ∈ (routeTable X (routeTyping X)).charts false ∨
      (routeTable X (routeTyping X)).transportLabel ∈ (routeTable X (routeTyping X)).charts true
  · unfold RouteCoupons.routeChartTable at he
    rw [ite_eq_left hch] at he
    cases he
  rw [(routeCouponsAt X (routeTyping X)).routeChartTable_of_not (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) _ _ _ _ hch] at he
  obtain ⟨Y, N, hu, hv, hg, hq⟩ := (routeCouponsAt X (routeTyping X)).routeTable_transportGuard
    (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X))
    (routeRail X) (routeTable X (routeTyping X)).transportLabel
    (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)) he
  have hN := RouteKeyData.isCurrent_of_transportRail (hg.2 Y [] (List.append_nil Y).symm)
  rw [routeKeyData_isCurrent] at hN
  have hc : ∀ M, M ∈ (routeLetters X).bankLetterList → ∀ l : Equiv.Perm (ClassVariant D DL DR C),
      (routeML X).isLine ((routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) s (routeDatumAt X (routeTyping X))).lo l
        ((routeDatumAt X (routeTyping X)).lo (M, false))) := fun M hM l =>
    (routeGood_old X (routeTyping X) (routeML X) (routeML_isLine X) s (M, false)
      (routeBankLetter_old X (routeTyping X) hM)).1 l
  have hY : ∀ y ∈ Y, ∀ l : Equiv.Perm (ClassVariant D DL DR C),
      (routeML X).isLine ((routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) s (routeDatumAt X (routeTyping X))).lo l
        ((routeDatumAt X (routeTyping X)).lo y)) := fun y hy l =>
    (routeGood_old X (routeTyping X) (routeML X) (routeML_isLine X) s y (hg.1 y hy)).1 l
  refine (lineL_of_heq ?_ ?_ hq).mpr
    (lineL_transportRead (fun M => M ∈ (routeLetters X).bankLetterList) hc
      (fun x M hM => routeCur_closed X (routeTyping X) M hM x) N (of_decide_eq_true hN) Y hY)
  · rw [hu]; exact List.map_append
  · rw [hv]; rfl

/-- **The table nodes of the route at the transport label are untwisted line expressions**
(Lemmas 14.24 and 14.37): over
the expansion of the route with unread rail caps, the expansion of a table node at the
transport label is an entry of the table of the table side, untwisted (`routeTableSide_untwisted`) and a line
expression at every lift (`routeTableSide_transport_lineL`). -/
theorem routeTable_transportFacts (ws : WordProgram) {l : ℕ} {a b : ℕ × Bool}
    {E : Σ u v, OExpr ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)).signature u v} {ps : List ℕ}
    (hl : l = (routeTable X (routeTyping X)).transportLabel)
    (hE : CExpr.expandVars (datumExpansionAt (routeDatumAt X (routeTyping X)).lo
      (routeDatumAt X (routeTyping X)).lo_dual_datum (routeRail X) (routeTableSide X).table) ws (.table l a b) =
        some (E, ps)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted (routeLiftedU (routeTD X (routeTyping X))
      (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
      (routeDatumAt X (routeTyping X))).σ E.2.2 ∧
    LineL (routeML X) (routeLiftedU (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (routeDatumAt X (routeTyping X))) E.2.2 := by
  subst hl
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, he, rfl, rfl⟩ := hE
  exact ⟨routeTableSide_untwisted X _ _ _ e he, routeTableSide_transport_lineL X (routePerm X) he⟩

end Route

end SymPlGH.Record.Direct
