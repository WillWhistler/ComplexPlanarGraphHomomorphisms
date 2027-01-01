module

public import SymPlGH.Even.Direct.TerminalMembers
public import SymPlGH.Even.Direct.Cut.CutGraphRouteBase
public import SymPlGH.Even.Direct.TrackCarriedLeafK

/-!
# A read input of a table starts its strand

Lemma 14.24.

An input letter of a table of an owner that no output of the table continues has no partner inside the table
(`Expr.joinPartner_coupon_input`): its end inside the table is free. When the strand leaves the table through that
letter, the end is the start of its cut strand, with the unit as anchor value, since it is no target end of the recipe;
the value is one along the table piece of the letter (`ownerVal_inStart`). At the route the read inputs are the
current arguments `M` of the transports, the last input letter, which no output continues; so their segments, leaving
the transport, have the unit as member (`routeDeco_inputUnit`, the premise `hTin` of `ownerLiveFacts_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **An input letter of a table continued by no output has no partner at its end inside the table.** -/
theorem Expr.joinPartner_coupon_input (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    {c : ℕ × ℕ × ℕ} (hl : listOne c.1 = true) {x : ℕ × ℕ} (hx : x.1 = c.2.1) (hxl : x.2 < (ws.word c.2.1).length)
    (hfree : ∀ i < (ws.word c.2.2).length, tsrc c.1 (ws.word c.2.1).length (ws.word c.2.2).length i ≠ some x.2) :
    Expr.joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) (x, true) = none := by
  obtain ⟨l, s, t⟩ := c
  simp only at hl hx hxl hfree
  simp only [Expr.joinPartner, hl, ↓reduceIte, Bool.true_eq_false, and_false, false_and, hx, true_and, hxl]
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro i hi
  simpa using hfree i (List.mem_range.mp hi)

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The value at a read input of a table is one** (Lemma 14.24): at an input letter of a table of list `1`
of an owner without a partner inside the table, leaving the table, the value of the owner on the table piece of the
letter is the unit. -/
theorem ownerVal_inStart {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    (hOnce : r.TablesOnce p.1.1 listOne tsrc) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {j : ℕ}
    (hdir : (Expr.labOf (ownerLab listOne tsrc p v) (c.2.1, j)).2.2 = false)
    (hnone : Expr.joinPartner p.1.1 listOne tsrc (.coupon c.1 c.2.1 c.2.2) ((c.2.1, j), true) = none)
    (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) :
    AccSame (ownerVal listOne tsrc rail NT ws ra cutsAt segs p (anchorValue listOne tsrc rail NT p v r) v r
      (Expr.pieceRep listOne tsrc p.1.1 r (c.2.1, j), false)) .one := by
  have hnd := owner_nodup hF hv hr
  have hin : Expr.InsideEnd c ((c.2.1, j), true) := Or.inr ⟨rfl, rfl⟩
  have hjp : Expr.joinPartner p.1.1 listOne tsrc r ((c.2.1, j), true) = none := by
    rw [Expr.joinPartner_insideEnd p.1.1 listOne tsrc r hnd c hc _ hin]
    exact hnone
  have htgt : ((c.2.1, j), true) ∉ Expr.tgtEnds p.1.1 r := (Expr.insideEnd_not_boundary p.1.1 r hnd c hc _ hin).2
  have hout : Expr.endOut (ownerLab listOne tsrc p v) ((c.2.1, j), true) = false := by simp [Expr.endOut, hdir]
  have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (c.2.1, j) := not_ownerCut_of_coupon hF hv hr hc (Or.inl rfl)
  have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r ((c.2.1, j), true) := by
    left
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
    exact hjp
  intro G _ leaf fr
  rw [← (ownerVal_piece (NT := NT) (ws := ws) (ra := ra) (cutsAt := cutsAt) (segs := segs) hF hv hr hOnce
      (anchorValue listOne tsrc rail NT p v r) hnc Expr.pieceRep_spec true false) G leaf fr,
    ownerVal_start hF hv hr hOnce _ hcf ⟨hnc, hout⟩]
  simp [anchorValue, htgt, AccTerm.eval]

end Terminal

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The read input segments of the tables of the owners of the route start their strands at the
unit** (Lemma 14.24): at the respelled terminal state, the read input of a table of list `1` is the
current argument of a transport,
its last input letter, which no output continues; its segment, leaving the transport, has the unit as member in the
decorated replay of the route. -/
theorem routeDeco_inputUnit {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ j s,
      ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1))[j]? = some s →
      segInFresh (routeTableSide X).NT ((routeDeco X p).segsAt (respellState p)) c.1
        ((routeDeco X p).raOf (respellState p) c.2.1) ((routeDeco X p).raOf (respellState p) c.2.2) j = true →
      s.2.2.1 = false → ∀ leaf fr : ℕ → ((routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K)).Perms,
        ((routeDeco X p).memOf (respellState p) v s).eval leaf fr = 1 := by
  intro v hv r hr c hc hl j s hjs hfr hd leaf fr
  have hB := CutGraph.baseFacts_route X hT hprobes typed hlabels hLC
  have hL := routeDeco_laws X hT hprobes typed hlabels hLC
  have hIn : (routeTableSide X).NT.inFlags = routeInFlags (routeTable X (routeTyping X)).transportLabel :=
    (routeCouponsAt X (routeTyping X)).routeCoreNodeTables_inFlags _ _ _ _
  obtain ⟨hs, ht⟩ := recipeTriples_addresses r c hc
  have hjl : j < ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length :=
    (List.getElem?_eq_some_iff.mp hjs).1
  rw [CutGraph.segInFresh_route _ _ hIn _ _ _ _ hjl] at hfr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨htl, hjn⟩ := hfr
  have hsegS := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hv hr hs
  have hsegT := segsAt_terminal (rail := routeRail X) (NT := (routeTableSide X).NT) hB.segs hv hr ht
  have hlenS : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).length =
      ((respellState p).1.1.word c.2.1).length := by
    have h := congrArg List.length hsegS
    rw [List.length_map, Expr.length_posWord] at h
    exact h
  have hlenT : ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.2)).length =
      ((respellState p).1.1.word c.2.2).length := by
    have h := congrArg List.length hsegT
    rw [List.length_map, Expr.length_posWord] at h
    exact h
  have hj : j < ((respellState p).1.1.word c.2.1).length := by rw [← hlenS]; exact hjl
  -- the transport keeps the length of its words
  have heq : ((respellState p).1.1.word c.2.2).length = ((respellState p).1.1.word c.2.1).length := by
    obtain ⟨Xs, μ, ν, h1, h2⟩ := hL.transports v hv r hr c hc htl
    rw [← hlenS, ← hlenT, h1, h2]
    simp
  have hfree : ∀ i < ((respellState p).1.1.word c.2.2).length,
      letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) c.1
        ((respellState p).1.1.word c.2.1).length ((respellState p).1.1.word c.2.2).length i ≠ some j := by
    intro i hi h
    simp only [letterSrcAt, tableSrcAt, htl, ↓reduceIte] at h
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · simp [h0] at h
    · have h0' : i ≠ 0 := by omega
      simp only [h0', ↓reduceIte, Option.some.injEq] at h
      omega
  have hnone := Expr.joinPartner_coupon_input (respellState p).1.1 (routeTableSide X).NT.listOne
    (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) hl
    (x := (c.2.1, j)) rfl hj hfree
  have hsj : s = ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1)).getD j
      (0, false, false, 0) := by
    rw [List.getD_eq_getElem?_getD, hjs]
    rfl
  have hmem : s ∈ (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1) :=
    List.mem_of_getElem? hjs
  rw [show (routeDeco X p).memOf (respellState p) v s = _ from
    memOf_terminal (rail := routeRail X) hB.segs hv hr hs hmem v, terminalMem_eq hB.segs hv hr]
  rw [hsj, show (routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) c.2.1) = _ from hsegS,
    getD_map_posWord _ _ _ _ hj] at hd ⊢
  have hdir : (Expr.labOf (ownerLab (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p) v)
      (c.2.1, j)).2.2 = false := by
    rw [← letterKey_dir (respellState p) v r (c.2.1, j)]
    exact hd
  rw [rankPiece_rkTerminal hB.segs hv hr (x := (c.2.1, j)) hs]
  exact ownerVal_inStart hB.segs hv hr (hB.once v hv r hr) hc hdir hnone _ _ _ _ _ leaf fr

end Route

end SymPlGH.Record.Direct
