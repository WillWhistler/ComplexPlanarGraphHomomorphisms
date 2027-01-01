module

public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.PositionsShort
public import SymPlGH.Even.Direct.Replay.ReplayOracleAgree
public import SymPlGH.Even.Direct.NodeReadsFlow
public import SymPlGH.Even.Direct.Replay.ReplayTransportStart
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.Route.RouteTablesFlow

/-!
# The terms of a node are built from its members

See Section 12. The members threaded through a recipe (`memOut`), the members of the oracle
values of its word nodes (`passTurns`) and of its carried positions (`passCarried`) are members of its creators, of its
input or the unit, the inputs of the first arm of a tensor product multiplied by a term without frames (`memOut_closed`,
`passTurns_closed`, `passCarried_closed`). So is every member of the carried positions of the reads of a node
(`readsCarried_closed`) and of the oracle values of the tables of the route (`routeTabVOf_closed`). Any property of
terms holding at the unit and kept by a left factor without frames passes from the members to all these terms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation}

section Lists

variable {R : RecordDatum L} (P : DecoProgram)

/-- Every term of a letter reference is a member. -/
theorem mem_letterRefs_fst : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) {e : AccTerm × (ℕ × ℕ × Bool)},
    e ∈ letterRefs P l ms → e.1 ∈ ms
  | [], _, _, h => by simp [letterRefs] at h
  | _ :: _, [], _, h => by simp [letterRefs] at h
  | s :: l, m :: ms, e, h => by
      simp only [letterRefs, List.zipWith_cons_cons, List.flatten_cons, List.mem_append, List.mem_map,
        List.mem_range] at h
      rcases h with ⟨i, -, rfl⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_letterRefs_fst l ms (by simpa [letterRefs] using h))

/-- Every term of a carried entry is a member. -/
theorem mem_carriedAt_fst (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (h : e ∈ carriedAt P base l ms) : e.1 ∈ ms := by
  unfold carriedAt at h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  exact mem_letterRefs_fst P l ms (List.getElem_mem _)

/-- Every term of a fresh carried entry is a member. -/
theorem mem_freshCarried_fst (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (msT : List AccTerm) (fresh : ℕ → Bool)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (h : e ∈ freshCarried P base segsT msT fresh) : e.1 ∈ msT := by
  unfold freshCarried at h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  have h1 := (List.mem_filter.mp (List.getElem_mem hj)).1
  generalize (List.filter _ ((segsT.zip msT).zipIdx))[j] = pr at h1 ⊢
  obtain ⟨x, i⟩ := pr
  have h2 : (segsT.zip msT)[i]? = some x := List.mk_mem_zipIdx_iff_getElem?.mp h1
  exact (List.of_mem_zip (List.mem_of_getElem? h2)).2

end Lists


section RecipeTerms

variable {R : RecordDatum L} {m : ℕ} {S : CouponSignature m} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (Q : AccTerm → Prop) (hone : Q .one) (hmul : ∀ a b, AccTerm.frames a = [] → Q b → Q (.mul a b))
  (hcw : ∀ k, ∀ a ∈ cw k, Q a) (hcv : ∀ k, ∀ a ∈ cv k, Q a)

include hmul in
/-- The arm inputs consist of members, when the members satisfy `Q`. -/
theorem armIn_closed (f g : Recipe) (offV : ℕ) (ms : List AccTerm) (hms : ∀ a ∈ ms, Q a) :
    ∀ a ∈ armIn NT ws ra cutsAt segs f g offV ms, Q a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hmul _ _ (frames_rootTerm _ _) (hms b (List.mem_of_mem_take hb))

include hmul hcw hcv in
/-- **The members threaded through a recipe are built from its creators and its input.** -/
theorem memOut_closed : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ a ∈ ms, Q a) →
    ∀ a ∈ memOut NT ws ra cutsAt segs cw cv r offW offV ms, Q a
  | .coupon l s t, offW, offV, ms, hms, a, ha => by
      simp only [memOut] at ha
      split_ifs at ha
      · exact hcw _ a ha
      · split at ha
        · exact hcv _ a ha
        · exact hms a ha
  | .identity _, _, _, _, hms, a, ha => hms a ha
  | .cup _, offW, _, _, _, a, ha => by
      simp only [memOut, List.mem_append, List.mem_reverse] at ha
      rcases ha with ha | ha <;> exact hcw offW a ha
  | .cap _, _, _, _, _, a, ha => by simp [memOut] at ha
  | .comp f g, offW, offV, ms, hms, a, ha =>
      memOut_closed g _ _ _ (memOut_closed f offW offV ms hms) a ha
  | .tensor f g, offW, offV, ms, hms, a, ha => by
      simp only [memOut, List.mem_append] at ha
      rcases ha with ha | ha
      · exact memOut_closed f offW offV _ (armIn_closed NT ws ra cutsAt segs Q hmul f g offV ms hms) a ha
      · exact memOut_closed g _ _ _ (fun b hb => hms b (List.mem_of_mem_drop hb)) a ha

variable (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (htab : ∀ l a b msIn msOut σ, (∀ x ∈ msIn, Q x) → (∀ x ∈ msOut, Q x) → tabV l a b msIn msOut = some σ →
    ∀ x ∈ selMembers σ, Q x)

include hmul hcw hcv htab in
/-- **The members of the oracle values of a recipe are built from its creators and its input.** -/
theorem passTurns_closed : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ a ∈ ms, Q a) →
    ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms, ∀ a ∈ selMembers t.2, Q a
  | .coupon l s t, offW, _, ms, hms, u, hu, a, ha => by
      simp only [passTurns] at hu
      split_ifs at hu
      · cases hV : tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) with
        | none => rw [hV] at hu; simp at hu
        | some V =>
            rw [hV] at hu
            simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hu
            subst hu
            exact htab _ _ _ _ _ V hms (hcw _) hV a ha
      · simp at hu
  | .identity _, _, _, _, _, u, hu, _, _ => by simp [passTurns] at hu
  | .cup w, offW, _, _, _, u, hu, a, ha => by
      simp only [passTurns, List.mem_singleton] at hu
      subst hu
      have := mem_selMembers_segSel _ _ ha
      rcases List.mem_append.mp this with h | h
      · exact hcw offW a h
      · exact hcw offW a (List.mem_reverse.mp h)
  | .cap w, offW, _, ms, hms, u, hu, a, ha => by
      simp only [passTurns] at hu
      split_ifs at hu
      · simp at hu
      · rw [List.mem_singleton] at hu
        subst hu
        exact hms a (mem_selMembers_segSel _ _ ha)
  | .comp f g, offW, offV, ms, hms, u, hu, a, ha => by
      simp only [passTurns, List.mem_append] at hu
      rcases hu with hu | hu
      · exact passTurns_closed f offW offV ms hms u hu a ha
      · exact passTurns_closed g _ _ _ (memOut_closed NT ws ra cutsAt segs cw cv Q hmul hcw hcv f offW offV ms hms)
          u hu a ha
  | .tensor f g, offW, offV, ms, hms, u, hu, a, ha => by
      simp only [passTurns, List.mem_append] at hu
      rcases hu with hu | hu
      · exact passTurns_closed f offW offV _ (armIn_closed NT ws ra cutsAt segs Q hmul f g offV ms hms) u hu a ha
      · exact passTurns_closed g _ _ _ (fun b hb => hms b (List.mem_of_mem_drop hb)) u hu a ha

variable (P : DecoProgram)

include hone hmul hcw hcv in
/-- **The members of the carried positions of a recipe are built from its creators and its input.** -/
theorem passCarried_closed : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), (∀ a ∈ ms, Q a) →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms, Q e.1
  | .coupon l s t, offW, offV, ms, hms, e, he => by
      simp only [passCarried] at he
      split_ifs at he
      · rcases List.mem_append.mp he with he | he
        · unfold inCarried at he
          split at he
          · exact hms _ (mem_freshCarried_fst P _ _ _ _ he)
          · simp at he
        · exact hcw _ _ (mem_freshCarried_fst P _ _ _ _ he)
      · split at he
        · rcases List.mem_append.mp he with he | he
          · exact hms _ (mem_carriedAt_fst P _ _ _ he)
          · split at he <;> exact hcv _ _ (mem_carriedAt_fst P _ _ _ he)
        · simp at he
  | .identity _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, _, offV, ms, hms, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, -, he | he⟩ := he <;> subst he
      · rw [List.getD_eq_getElem?_getD]
        cases h : (ms.drop (segs (ra w)).length)[ci.1.1]? with
        | none => exact hone
        | some x => exact hms x (List.mem_of_mem_drop (List.mem_of_getElem? h))
      · rw [List.getD_eq_getElem?_getD]
        cases h : (ms.take (segs (ra w)).length)[(segs (ra w)).length - 1 - ci.1.1]? with
        | none => exact hone
        | some x => exact hms x (List.mem_of_mem_take (List.mem_of_getElem? h))
  | .comp f g, offW, offV, ms, hms, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · exact passCarried_closed f offW offV ms hms e he
      · exact passCarried_closed g _ _ _ (memOut_closed NT ws ra cutsAt segs cw cv Q hmul hcw hcv f offW offV ms hms)
          e he
  | .tensor f g, offW, offV, ms, hms, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · exact passCarried_closed f offW offV _ (armIn_closed NT ws ra cutsAt segs Q hmul f g offV ms hms) e he
      · exact passCarried_closed g _ _ _ (fun b hb => hms b (List.mem_of_mem_drop hb)) e he

end RecipeTerms


section ReadsTabs

variable {R : RecordDatum L} (P : DecoProgram) (segsQ : ℕ × Bool → List (ℕ × Bool × Bool × ℕ)) (ws : WordProgram)
  (Q : AccTerm → Prop) (hone : Q .one)

include hone in
/-- The term of a read reference satisfies `Q` when the members do. -/
theorem readRef_closed (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (n : ℕ) (hms : ∀ a ∈ ms, Q a) :
    Q (readRef P l ms n).1 := by
  unfold readRef
  rw [List.getD_eq_getElem?_getD]
  cases h : (letterRefs P l ms)[n]? with
  | none => exact hone
  | some e => exact hms e.1 (mem_letterRefs_fst P l ms (List.mem_of_getElem? h))

include hone in
/-- The layer carried entries satisfy `Q` when the members do. -/
theorem layerCarried_closed (q0 : ℕ × Bool) (n : ℕ) : ∀ (base : ℕ) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)), (∀ ms ∈ mss, ∀ a ∈ ms, Q a) →
    ∀ e ∈ layerCarried P segsQ q0 n base row mss, Q e.1
  | _, [], _, _, e, he => by simp [layerCarried] at he
  | _, _ :: _, [], _, e, he => by simp [layerCarried] at he
  | base, q :: row, ms :: mss, hmss, e, he => by
      simp only [layerCarried, List.mem_append] at he
      rcases he with he | he
      · split_ifs at he
        · rw [List.mem_singleton] at he
          subst he
          exact readRef_closed P Q hone _ ms n (hmss ms List.mem_cons_self)
        · simp at he
      · exact layerCarried_closed q0 n _ row mss (fun ms' h => hmss ms' (List.mem_cons_of_mem _ h)) e he

include hone in
/-- **The members of the carried positions of the reads of a node are built from the members of its runs.** -/
theorem readsCarried_closed (letter : ℕ × Bool → Fin R.letters) (endOf : ℕ → Bool)
    (e0 : ℕ) (addr : ℕ → ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) (hmss : ∀ ms ∈ mss, ∀ a ∈ ms, Q a) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R.signature),
      ∀ e ∈ readsCarried P segsQ ws letter endOf e0 addr row mss pieces c, Q e.1
  | [], _, e, he => by simp [readsCarried] at he
  | st :: rest, c, e, he => by
      simp only [readsCarried] at he
      split_ifs at he
      · rcases List.mem_append.mp he with he | he
        · exact layerCarried_closed P segsQ Q hone _ _ _ row mss hmss e he
        · exact readsCarried_closed letter endOf e0 addr row mss hmss rest _ e he
      · exact readsCarried_closed letter endOf e0 addr row mss hmss rest c e he

variable (hpos : ∀ a, 0 < R.readerCount a) (X : CompressedExpansion R.signature)
  (progOf : MacroState → DecoProgram) (addrOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)

include hone in
/-- **The members of the oracle values of the tables of the route are members of their outputs or the unit.** -/
theorem routeTabVOf_closed (p : MacroState) (v : MacroVertex) (l a b : ℕ) (msIn msOut : List AccTerm)
    (hout : ∀ x ∈ msOut, Q x) {σ : DecoSel R AccTerm}
    (h : routeTabVOf hpos X progOf addrOf segsAt transportLabel coreOf (stripLetterVal segsAt) p v l a b msIn msOut =
      some σ) : ∀ x ∈ selMembers σ, Q x := by
  unfold routeTabVOf at h
  split_ifs at h
  · simp only [Option.some.injEq] at h
    subst h
    intro x hx
    have hx' := mem_selMembers_segSel _ _ hx
    rw [List.mem_singleton] at hx'
    subst hx'
    cases msOut with
    | nil => exact hone
    | cons y ys => exact hout y List.mem_cons_self
  · split at h
    · simp only [stripLetterVal, Option.some.injEq] at h
      subst h
      intro x hx
      simp only [selMembers, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hout x (List.mem_of_mem_take (mem_selMembers_segSel _ _ hx))
      · exact hout x (List.mem_of_mem_drop (mem_selMembers_segSel _ _ hx))
    · simp only [Option.some.injEq] at h
      subst h
      intro x hx
      have hx' := mem_selMembers_segSel _ _ hx
      unfold leafMems at hx'
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with rfl | rfl | rfl | rfl <;> exact hout _ hy
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      intro x hx
      simp [selMembers] at hx

end ReadsTabs

end SymPlGH.Record.Direct
