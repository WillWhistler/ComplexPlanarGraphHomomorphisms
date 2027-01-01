module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge

/-!
# The replay of a walk names the vertices of the walk

Lemma 17.26 (the tree), Theorem 17.23. Replaying a walk from its root names its vertices:
the vertex `v` of the walk (numbered in the order of entry) is the `v`-th entered vertex of the
replay. Through this naming the replay's stack is the stack of the walk, its tree edges are those
of the down steps, its legs those of the leg steps at their vertices, and each down step crosses
its edge from the vertex of the step to the child (`walk_names`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {steps : List WalkStep}

/-- **The replay of a walk under the naming of its vertices.** -/
theorem walk_names (far : ℕ → VertexCode → Option VertexCode) (root : VertexCode)
    (hv : ValidWalk steps) (hrep : (walkRunOn far (WalkState.init root) steps).isSome) :
    ∀ k, k ≤ steps.length → ∃ st, walkRunOn far (WalkState.init root) (steps.take k) = some st ∧
      st.entered.length = (stackState steps k).2 ∧
      st.stack = (stackState steps k).1.map (fun v => st.entered.getD v root) ∧
      st.downs = ((List.range k).filter fun j => tagAt steps j = 0).map (edgeAt steps) ∧
      st.legs = ((List.range k).filter fun j => tagAt steps j = 2).map
        (fun j => (edgeAt steps j, st.entered.getD (vertexAt steps j) root)) ∧
      (∀ j < k, tagAt steps j = 0 →
        far (edgeAt steps j) (st.entered.getD (vertexAt steps j) root) =
          some (st.entered.getD (childAt steps j) root))
  | 0, _ => ⟨WalkState.init root, rfl, rfl, rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨st, hst, hlen, hstack, hdowns, hlegs, hfar⟩ := walk_names far root hv hrep k (by omega)
    have hkm : k < steps.length := by omega
    have hsplit : steps.take (k + 1) = steps.take k ++ [steps[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkm]; rfl
    have hsome : (walkRunOn far (WalkState.init root) (steps.take (k + 1))).isSome := by
      rw [← List.take_append_drop (k + 1) steps, walkRunOn_append] at hrep
      cases h : walkRunOn far (WalkState.init root) (steps.take (k + 1)) with
      | none => rw [h] at hrep; simp at hrep
      | some _ => rfl
    rw [hsplit, walkRunOn_append, hst, Option.bind_some] at hsome ⊢
    simp only [walkRunOn] at hsome ⊢
    have htag : tagAt steps k = steps[k].1 := by
      simp [tagAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm]
    have hedge : edgeAt steps k = steps[k].2 := by
      simp [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkm]
    have hvk := vertexAt_eq steps hkm
    have hgood := stackGood_stackState hv k hkm.le
    -- entries of the stack are below the number of entered vertices
    have hbelow : ∀ v ∈ (stackState steps k).1, v < st.entered.length := fun v hv' => by
      rw [hlen]; exact hgood.2.2.2 v hv'
    have hfilter : ∀ (P : ℕ → Prop) [DecidablePred P],
        (List.range (k + 1)).filter (fun j => P j) =
          (List.range k).filter (fun j => P j) ++ (if P k then [k] else []) := by
      intro P _
      rw [List.range_succ, List.filter_append]
      by_cases h : P k <;> simp [h]
    -- the naming is unchanged when vertices are entered later
    have hstable : ∀ (l : List VertexCode) (v : ℕ), v < st.entered.length →
        (st.entered ++ l).getD v root = st.entered.getD v root := by
      intro l v hv'
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv']
    have hvk_lt : vertexAt steps k < st.entered.length := by
      rw [hvk]
      cases hs : (stackState steps k).1 with
      | nil => exact absurd hs hgood.1
      | cons a l => exact hbelow a (by rw [hs]; simp)
    have hprev_lt : ∀ j < k, vertexAt steps j < st.entered.length := fun j hj => by
      rw [hlen]; exact vertexAt_lt_next hv hj hkm.le
    have hchild_lt : ∀ j < k, tagAt steps j = 0 → childAt steps j < st.entered.length := by
      intro j hj ht
      rw [hlen, next_eq_childAt hv k hkm.le]
      unfold childAt
      have := filter_range_length_lt (fun i => tagAt steps i = 0) hj ht
      omega
    rcases tag_cases hv hkm with h0 | h1 | h2
    · -- a down step
      have hss := stackState_succ_down hkm h0
      obtain ⟨a, l, hs⟩ : ∃ a l, (stackState steps k).1 = a :: l := by
        cases hs : (stackState steps k).1 with
        | nil => exact absurd hs hgood.1
        | cons a l => exact ⟨a, l, rfl⟩
      rw [hs] at hstack
      simp only [List.map_cons] at hstack
      cases hw : walkStepOn far st steps[k] with
      | none => rw [hw] at hsome; simp at hsome
      | some st' =>
        refine ⟨st', rfl, ?_⟩
        unfold walkStepOn at hw
        rw [hstack] at hw
        rw [← htag, h0] at hw
        simp only at hw
        obtain ⟨w, hfw, rfl⟩ := Option.map_eq_some_iff.mp hw
        have hnext : (stackState steps k).2 = childAt steps k := next_eq_childAt hv k hkm.le
        have hcw : (st.entered ++ [w]).getD (childAt steps k) root = w := by
          rw [← hnext, ← hlen]; simp
        refine ⟨by simp [hss, hlen], ?_, ?_, ?_, ?_⟩
        · have e1 : (st.entered ++ [w]).getD (stackState steps k).2 root = w := by
            rw [← hlen]; simp
          have e2 : ∀ v ∈ (stackState steps k).1,
              (st.entered ++ [w]).getD v root = st.entered.getD v root :=
            fun v hv' => hstable [w] v (hbelow v hv')
          rw [hss]
          simp only [List.map_cons]
          rw [e1, hs, List.map_cons, e2 a (by rw [hs]; simp),
            List.map_congr_left (fun v hv' => e2 v (by rw [hs]; simp [hv']))]
        · simp only [hdowns, hfilter, h0, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
            hedge]
        · simp only [hlegs, hfilter, show tagAt steps k ≠ 2 by omega, ↓reduceIte, List.append_nil]
          refine List.map_congr_left fun j hj => ?_
          have := List.mem_range.mp (List.mem_filter.mp hj).1
          rw [hstable [w] _ (hprev_lt j this)]
        · intro j hj ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · rw [hstable [w] _ (hprev_lt j hj), hstable [w] _ (hchild_lt j hj ht)]
            exact hfar j hj ht
          · rw [hstable [w] _ hvk_lt, hcw, hvk, hs]
            simp only [List.headD_cons]
            rw [hedge]; exact hfw
    · -- an up step
      have hss := stackState_succ_up hkm h1
      have h2le := hv.up_ok k hkm h1
      obtain ⟨a, b, l, hs⟩ : ∃ a b l, (stackState steps k).1 = a :: b :: l := by
        match hs : (stackState steps k).1, h2le with
        | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
      rw [hs] at hstack
      simp only [List.map_cons] at hstack
      cases hw : walkStepOn far st steps[k] with
      | none => rw [hw] at hsome; simp at hsome
      | some st' =>
        refine ⟨st', rfl, ?_⟩
        unfold walkStepOn at hw
        rw [hstack] at hw
        rw [← htag, h1] at hw
        simp only [Option.some.injEq] at hw
        subst hw
        refine ⟨by simp [hss, hlen], ?_, ?_, ?_, ?_⟩
        · simp [hss, hs]
        · simp only [hdowns, hfilter, show tagAt steps k ≠ 0 by omega, ↓reduceIte, List.append_nil]
        · simp only [hlegs, hfilter, show tagAt steps k ≠ 2 by omega, ↓reduceIte, List.append_nil]
        · intro j hj ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hfar j hj ht
          · omega
    · -- a leg
      have hss := stackState_succ_leg hkm h2
      obtain ⟨a, l, hs⟩ : ∃ a l, (stackState steps k).1 = a :: l := by
        cases hs : (stackState steps k).1 with
        | nil => exact absurd hs hgood.1
        | cons a l => exact ⟨a, l, rfl⟩
      rw [hs] at hstack
      simp only [List.map_cons] at hstack
      cases hw : walkStepOn far st steps[k] with
      | none => rw [hw] at hsome; simp at hsome
      | some st' =>
        refine ⟨st', rfl, ?_⟩
        unfold walkStepOn at hw
        rw [hstack] at hw
        rw [← htag, h2] at hw
        simp only at hw
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hw
        refine ⟨by simp [hss, hlen], ?_, ?_, ?_, ?_⟩
        · simp [hss, hs]
        · simp only [hdowns, hfilter, show tagAt steps k ≠ 0 by omega, ↓reduceIte, List.append_nil]
        · simp only [hlegs, hfilter, h2, ↓reduceIte, List.map_append, List.map_cons, List.map_nil,
            hedge, hvk, hs, List.headD_cons]
        · intro j hj ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hfar j hj ht
          · omega

end SymPlGH.Evaluation.Ordinary.TypedRecord
