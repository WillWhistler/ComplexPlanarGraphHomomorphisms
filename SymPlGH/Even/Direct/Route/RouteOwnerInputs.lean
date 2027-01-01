module

public import SymPlGH.Even.Direct.Route.RouteOwnerTables
public import SymPlGH.Even.Direct.RecipeAnchorsShape

/-!
# The inputs without a partner of the tables of list `1` of the owners of the route

Section 14 (a strand ends at a leg of a bounded coupon that is not a continuation, or at a current argument of a
transport), Lemma 14.24 (a transport has a separate position at each of its two currents), Theorem 14.1 (COPY of the
rails) and Lemma 14.37 (the coupons of the enlarged recipe of an island owner, on the strand letter of their shore,
and the closure "
Lambda_N : E (x)_K N -> P_2").

An input of a table of list `1` of an owner of a shaped state without a partner through the join of its table is the
current argument `M` of a transport, the input `Nᵛ` of the closure of a chart, or a rail
(`joinPartner_none_in_of_shaped`): a transport continues every input but its last; the unit of the enlarged COPY, the
split of an enlarged leg and the enlarged strip read strand letters (`coreSource_rail_of_kind`); the enlarged leaf
continues every input but its two strand letters; COPY reads the empty word. At the route this holds at the decorated
replay of the respelled terminal state (`routeOwnerTables_joinPartner_none_in`), the input analogue of
`routeOwnerTables_joinPartner_none`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **An input of a table of list `1` continued by an output has a partner through its join.** -/
theorem joinPartner_coupon_in_of_src {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    {l s t i j : ℕ} (hl : listOne l = true) (hst : s ≠ t) (hi : i < (ws.word s).length)
    (hj : j < (ws.word t).length) (hsrc : tsrc l (ws.word s).length (ws.word t).length j = some i) :
    Expr.joinPartner ws listOne tsrc (.coupon l s t) ((s, i), true) ≠ none := by
  intro h
  simp only [Expr.joinPartner, hl, ↓reduceIte, hst, false_and, true_and, hi, Option.map_eq_none_iff,
    List.find?_eq_none] at h
  exact h j (List.mem_range.mpr hj) (by simp [hsrc])

/-- **A closure continues no letter**: the sources of its outputs are none. -/
theorem letterSrcAt_eq_none_of_cl {transportLabel l : ℕ} {coreOf : ℕ → Option CoreKind} {s : Bool} {ch : ℕ}
    (hl : l ≠ transportLabel) (hc : coreOf l = some (.cl s ch)) (n m j : ℕ) :
    letterSrcAt transportLabel coreOf l n m j = none := by
  simp [letterSrcAt, tableSrcAt, hl, hc]

section Words

variable {L : ExactFieldPresentation} [StarRing L.K] (T : ReplayTable L.K) (types : ℕ → List (Word × Word))
  {tr : Letter → ℕ → ℕ} {rail : Letter → Bool} {stripShape : Bool → Word → Word → Prop} {cur : ℕ → Prop}
  {m : MacroState}

/-- **The unit of the enlarged COPY, the split of an enlarged leg and the enlarged strip read strand letters**
(Lemma 14.37): the pair of rails, and the leg between the two rails. -/
theorem coreSource_rail_of_kind (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {k : CoreKind} {u w : Word}
    (hk : coreShapeAt T types T.islandLabel k (u, w)) (hcl : ∀ b ch, k ≠ .cl b ch) (hdl : ∀ b, k ≠ .dl b) :
    ∀ a ∈ u, rail a = true := by
  have hon : ∀ a ∈ u, ∃ s b, a = (T.L.strand s, b) := by
    cases k with
    | cu s =>
        simp only [coreShapeAt, Prod.mk.injEq] at hk
        rw [hk.1]
        intro a ha
        simp only [IslandShape.source, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact ⟨s, _, rfl⟩
    | dp s =>
        simp only [coreShapeAt, Prod.mk.injEq] at hk
        rw [hk.1]
        intro a ha
        simp only [IslandShape.source, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact ⟨s, _, rfl⟩
    | sl s =>
        obtain ⟨Y, -, hY⟩ := hk
        simp only [Prod.mk.injEq] at hY
        rw [hY.1]
        intro a ha
        simp only [IslandShape.source, enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact ⟨s, _, rfl⟩
    | dl b => exact absurd rfl (hdl b)
    | cl b ch => exact absurd rfl (hcl b ch)
  intro a ha
  obtain ⟨s, b, rfl⟩ := hon a ha
  exact hrailS s b

/-- **An input of a table of list `1` of an owner of a shaped state without a partner through the join of its table is
the current argument of a transport, the input of the closure of a chart or a rail** (Theorem 14.1
and Lemmas 14.24 and 14.37): a transport continues every input but its last, the current `M`; the
unit and the split of the enlarged
COPY and the enlarged strip read strand letters; the enlarged leaf continues every input but its two strand letters;
COPY reads the empty word; the closure of a chart reads the current `N` of the chart. -/
theorem joinPartner_none_in_of_shaped
    (hshaped : m.ListOneShaped T T.transportLabel tr rail stripShape (coreShapeOf T types T.islandLabel) cur)
    (hstrip : ∀ s u v, ¬ stripShape s u v) (hnd : ((coreList T T.islandLabel).map Prod.fst).Nodup)
    (hrailS : ∀ s b, rail (T.L.strand s, b) = true) {listOne : ℕ → Bool}
    {v : MacroVertex} (hv : v ∈ m.1.2.2) {r : Expr} (hr : v.1 = .inr r) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ recipeTriples r) (hL : c.1 ∈ routeCoreListOne T T.transportLabel T.islandLabel)
    (hl : listOne c.1 = true) (hst : c.2.1 ≠ c.2.2) {i : ℕ} (hi : i < (m.1.1.word c.2.1).length)
    (hnone : Expr.joinPartner m.1.1 listOne (letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel))
      (.coupon c.1 c.2.1 c.2.2) ((c.2.1, i), true) = none) :
    (c.1 = T.transportLabel ∧ i + 1 = (m.1.1.word c.2.1).length) ∨
      (c.1 ≠ T.transportLabel ∧ ∃ s ch N, routeCoreOf T T.islandLabel c.1 = some (.cl s ch) ∧
        m.1.1.word c.2.1 = [(N, true)]) ∨
      rail (Expr.letterOf m.1.1 (c.2.1, i)) = true := by
  have src_ne : ∀ j < (m.1.1.word c.2.2).length, letterSrcAt T.transportLabel (routeCoreOf T T.islandLabel) c.1
      (m.1.1.word c.2.1).length (m.1.1.word c.2.2).length j ≠ some i :=
    fun j hj h => joinPartner_coupon_in_of_src hl hst hi hj h hnone
  by_cases htl : c.1 = T.transportLabel
  · refine Or.inl ⟨htl, ?_⟩
    obtain ⟨X, M, -, -, hs, ht⟩ := (hshaped v hv r hr c hc).1 htl
    by_contra hne
    have hlen : (m.1.1.word c.2.2).length = (m.1.1.word c.2.1).length := by
      rw [hs, ht]
      simp
    refine src_ne (i + 1) (by omega) ?_
    simp [letterSrcAt, htl, tableSrcAt]
  · right
    rcases listOne_owner_cases T types hshaped hstrip hnd hv hr hc hL with h | ⟨-, hs0, -⟩ | ⟨k, hrc, hk⟩
    · exact absurd h htl
    · rw [hs0] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · cases k with
      | cl b ch =>
          obtain ⟨⟨N, hN⟩, -⟩ := hk
          simp only [Prod.mk.injEq] at hN
          exact Or.inl ⟨htl, b, ch, N, hrc, hN.1⟩
      | dl b =>
          refine Or.inr ?_
          obtain ⟨Z, -, hZ⟩ := hk
          simp only [Prod.mk.injEq] at hZ
          have hlenS : (m.1.1.word c.2.1).length = Z.length + 2 := by
            rw [hZ.1]
            simp [IslandShape.source]
          have hlenT : (m.1.1.word c.2.2).length = Z.length := by
            rw [hZ.2]
            rfl
          by_cases h0 : i = 0
          · subst h0
            simp only [Expr.letterOf, hZ.1, IslandShape.source, List.singleton_append, List.getD_cons_zero]
            exact hrailS b true
          · by_cases hlast : i = Z.length + 1
            · subst hlast
              have e : (IslandShape.dl (T.L.strand b) Z).source.getD (Z.length + 1) (0, false) =
                  (T.L.strand b, false) := by
                simp [IslandShape.source, List.getD_eq_getElem?_getD]
              simp only [Expr.letterOf, hZ.1, e]
              exact hrailS b false
            · exfalso
              refine src_ne (i - 1) (by omega) ?_
              rw [letterSrcAt_of_ne_sl (fun s' h => by rw [hrc] at h; cases h)]
              simp only [tableSrcAt, htl, ↓reduceIte, hrc]
              congr 1
              omega
      | cu b => exact Or.inr (coreSource_rail_of_kind T types hrailS hk (fun _ _ h => by cases h)
          (fun _ h => by cases h) _ (letterOf_mem hi))
      | dp b => exact Or.inr (coreSource_rail_of_kind T types hrailS hk (fun _ _ h => by cases h)
          (fun _ h => by cases h) _ (letterOf_mem hi))
      | sl b => exact Or.inr (coreSource_rail_of_kind T types hrailS hk (fun _ _ h => by cases h)
          (fun _ h => by cases h) _ (letterOf_mem hi))

end Words

/-! ## The owners of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **An input of a table of list `1` of an owner of the respelled terminal state without a partner through the join
of its table is the current argument of a transport, the input of the closure of a chart or a rail** (Theorem 14.1 and
Lemmas 14.24 and 14.37): the input analogue of `routeOwnerTables_joinPartner_none`. -/
theorem routeOwnerTables_joinPartner_none_in {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X)) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r,
      (routeTableSide X).NT.listOne c.1 = true → ∀ i < ((respellState p).1.1.word c.2.1).length,
      Expr.joinPartner (respellState p).1.1 (routeTableSide X).NT.listOne
          (letterSrcAt (routeTable X (routeTyping X)).transportLabel
            (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (.coupon c.1 c.2.1 c.2.2) ((c.2.1, i), true) = none →
        (c.1 = (routeTable X (routeTyping X)).transportLabel ∧
            i + 1 = ((respellState p).1.1.word c.2.1).length) ∨
          (c.1 ≠ (routeTable X (routeTyping X)).transportLabel ∧
            ∃ s ch N, routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel c.1 =
              some (.cl s ch) ∧ (respellState p).1.1.word c.2.1 = [(N, true)]) ∨
          routeRail X (Expr.letterOf (respellState p).1.1 (c.2.1, i)) = true := by
  intro v hv r hr c hc hl i hi hnone
  have typed' := MacroState.routeTyped_respell (routeTable X (routeTyping X)) (routeTyping X) hT.wellFormed typed
  have hnd : r.addresses.Nodup :=
    addresses_nodup_of_owners (respellState_addresses_nodup p hT.wellFormed.recipes) hv hr
  exact joinPartner_none_in_of_shaped (routeTable X (routeTyping X))
    (routeTypes (routeTable X (routeTyping X)) (routeKeyData X (routeTyping X)).couponType
      (routeKeyData X (routeTyping X)).extraTypes) typed'.2.2.2 (fun _ _ _ h => h)
    (routeCoreNodup X (routeTyping X)) (routeRail_strandLetter X) hv hr hc (of_decide_eq_true hl) hl
    (ne_of_mem_recipeTriples r hnd c hc) hi hnone

end Route

end SymPlGH.Record.Direct
