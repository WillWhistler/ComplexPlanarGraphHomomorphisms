module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerTyping
public import SymPlGH.Geometry.PlaneTreeRead

/-!
# Correct plane tree codes satisfy the hypotheses of the typing

Lemma 17.26 (the tree), Theorem 17.23. The walk of a correct plane tree code
(`PlaneTreeCorrectOn`) is valid (`validWalk_of_correct`), its legs are paired by their edges
(`legsPaired_of_correct`), and its cap order closes the done legs with opposite letters
(`capsClose_of_correct`); so its compiled groups run `[A]` to the empty word
(`compiledGroupsOf_run_of_correct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {steps : List WalkStep}

/-- The edges of the legs before position `k`. -/
abbrev legEdges (steps : List WalkStep) (k : ℕ) : List ℕ :=
  ((List.range k).filter fun j => tagAt steps j = 2).map (edgeAt steps)

/-- **The replay of a walk follows the stack of positions**: the stacks have the same length,
the legs met are those of the leg steps, every step has a tag at most `2`, and the stack has two
entries at an up step. -/
theorem walk_sim (far : ℕ → VertexCode → Option VertexCode) (root : VertexCode)
    (hrep : (walkRunOn far (WalkState.init root) steps).isSome) :
    ∀ k, k ≤ steps.length → ∃ st, walkRunOn far (WalkState.init root) (steps.take k) = some st ∧
      st.stack.length = (stackState steps k).1.length ∧
      st.legs.map Prod.fst = legEdges steps k ∧
      ∀ j < k, tagAt steps j ≤ 2 ∧ (tagAt steps j = 1 → 2 ≤ (stackState steps j).1.length)
  | 0, _ => ⟨WalkState.init root, rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨st, hst, hlen, hlegs, hprev⟩ := walk_sim far root hrep k (by omega)
    have hsplit : steps.take (k + 1) = steps.take k ++ [steps[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hsome : (walkRunOn far (WalkState.init root) (steps.take (k + 1))).isSome := by
      rw [← List.take_append_drop (k + 1) steps, walkRunOn_append] at hrep
      cases h : walkRunOn far (WalkState.init root) (steps.take (k + 1)) with
      | none => rw [h] at hrep; simp at hrep
      | some _ => rfl
    rw [hsplit, walkRunOn_append, hst, Option.bind_some] at hsome ⊢
    simp only [walkRunOn] at hsome ⊢
    have htag : tagAt steps k = steps[k].1 := by
      simp [tagAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < steps.length by omega)]
    have hedge : edgeAt steps k = steps[k].2 := by
      simp [edgeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < steps.length by omega)]
    have hss := stackState_succ steps (show k < steps.length by omega)
    rw [show steps.getD k (0, 0) = steps[k] by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < steps.length by omega)]] at hss
    have hlegs' : legEdges steps (k + 1) = legEdges steps k ++
        (if tagAt steps k = 2 then [edgeAt steps k] else []) := by
      unfold legEdges
      rw [List.range_succ, List.filter_append, List.map_append]
      by_cases h : tagAt steps k = 2 <;> simp [h]
    cases hw : walkStepOn far st steps[k] with
    | none => rw [hw] at hsome; simp at hsome
    | some st' =>
      refine ⟨st', rfl, ?_⟩
      unfold walkStepOn at hw
      rw [hss, hlegs']
      split at hw
      · rename_i v rest h1 h2
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hw
        refine ⟨?_, ?_, ?_⟩
        · simp [stackStep, h1, h2] at hlen ⊢; omega
        · simp [h1, htag, hlegs]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hprev j hj
          · omega
      · rename_i a u rest h1 h2
        cases hw
        refine ⟨?_, ?_, ?_⟩
        · simp [stackStep, h1, h2] at hlen ⊢; omega
        · simp [h1, htag, hlegs]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hprev j hj
          · refine ⟨by omega, fun _ => ?_⟩
            rw [h2] at hlen; simp at hlen; omega
      · rename_i v rest h1 h2
        obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.mp hw
        refine ⟨?_, ?_, ?_⟩
        · simp [stackStep, h1] at hlen ⊢; exact hlen
        · simp [h1, htag, hedge, hlegs]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hprev j hj
          · omega
      · simp at hw

/-- The bottom of the stack stays the root while no up step empties it. -/
theorem stack_last (h : ∀ j < steps.length, tagAt steps j = 1 → 2 ≤ (stackState steps j).1.length) :
    ∀ k, k ≤ steps.length → (stackState steps k).1.getLast? = some 0
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := stack_last h k (by omega)
    have hss := stackState_succ steps (show k < steps.length by omega)
    rw [hss]
    unfold stackStep
    split
    · cases hs : (stackState steps k).1 with
      | nil => rw [hs] at ih; simp at ih
      | cons a l => rw [hs] at ih; simpa [List.getLast?_cons] using ih
    · rename_i ht
      have h2 := h k (by omega) (by unfold tagAt; simpa using ht)
      cases hs : (stackState steps k).1 with
      | nil => rw [hs] at h2; simp at h2
      | cons a l =>
        rw [hs] at ih h2
        cases l with
        | nil => simp at h2
        | cons b l' => simpa [List.getLast?_cons] using ih
    · exact ih

variable {far : ℕ → VertexCode → Option VertexCode} {verts : List VertexCode} {edgeCount : ℕ}
  {edgeLegsOf : ℕ → List (ℕ × VertexCode)} {code : PlaneTreeCode}

/-- **The walk of a correct plane tree code is valid.** -/
theorem validWalk_of_correct (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code) :
    ValidWalk code.2.1 := by
  obtain ⟨st, hst, hlen, -, hprev⟩ := walk_sim far code.1 hc.replays _ le_rfl
  rw [List.take_length] at hst
  have hstack := hc.returns st hst
  have hup : ∀ j < code.2.1.length, tagAt code.2.1 j = 1 → 2 ≤ (stackState code.2.1 j).1.length :=
    fun j hj => (hprev j hj).2
  refine ⟨fun j hj => (hprev j hj).1, hup, ?_⟩
  have hlast := stack_last hup _ le_rfl
  rw [hstack] at hlen
  cases hs : (stackState code.2.1 code.2.1.length).1 with
  | nil => rw [hs] at hlen; simp at hlen
  | cons a l =>
    rw [hs] at hlen hlast
    cases l with
    | nil => simp at hlast; rw [hlast]
    | cons b l' => simp at hlen

/-- The legs of the final state of a correct walk are those of its leg steps. -/
theorem legs_of_correct (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code) :
    ∃ st, walkRunOn far (WalkState.init code.1) code.2.1 = some st ∧
      st.legs.map Prod.fst = legEdges code.2.1 code.2.1.length := by
  obtain ⟨st, hst, -, hlegs, -⟩ := walk_sim far code.1 hc.replays _ le_rfl
  rw [List.take_length] at hst
  exact ⟨st, hst, hlegs⟩

/-- **Each leg edge occurs twice** among the leg steps of a correct walk whose edges have two
legs each. -/
theorem count_legEdges (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e]) {e : ℕ}
    (he : e ∈ legEdges code.2.1 code.2.1.length) :
    (legEdges code.2.1 code.2.1.length).count e = 2 := by
  obtain ⟨st, hst, hmap⟩ := legs_of_correct hc
  have hp := (hc.legs st hst).map Prod.fst
  rw [hmap, List.map_flatMap] at hp
  set L := (List.range edgeCount).filter fun e => e ∉ st.downs with hL
  have hfl : L.flatMap (fun e => (edgeLegsOf e).map Prod.fst) = L.flatMap (fun e => [e, e]) := by
    apply List.flatMap_congr
    intro x hx
    rw [hL, List.mem_filter, List.mem_range] at hx
    exact hlegs x hx.1
  rw [hfl] at hp
  rw [hp.count_eq]
  have heL : e ∈ L := by
    have := hp.subset he
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_self] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact hx
  have hnd : L.Nodup := List.nodup_range.filter _
  obtain ⟨a, b, hab⟩ := List.append_of_mem heL
  rw [hab] at hnd
  have hna : e ∉ a := fun h => (List.nodup_append.mp hnd).2.2 e h e List.mem_cons_self rfl
  have hnb : e ∉ b := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  rw [hab, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]
  have h0 : ∀ l : List ℕ, e ∉ l → (l.flatMap fun e => [e, e]).count e = 0 := by
    intro l hl
    rw [List.count_eq_zero]
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_self, not_exists,
      not_and]
    intro x hx he'; exact hl (he' ▸ hx)
  rw [h0 a hna, h0 b hnb]
  simp

/-- **The legs of a correct walk are paired by their edges.** -/
theorem legsPaired_of_correct (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e]) : LegsPaired code.2.1 := by
  intro k hk h2
  set J := (List.range code.2.1.length).filter fun j => tagAt code.2.1 j = 2 with hJ
  have hkJ : k ∈ J := by simp [hJ, hk, h2]
  have hcount := count_legEdges hc hlegs (List.mem_map_of_mem hkJ)
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hcount
  set S := J.filter ((fun x => x == edgeAt code.2.1 k) ∘ edgeAt code.2.1) with hS
  have hkS : k ∈ S := by simp [hS, hkJ]
  have hnd : S.Nodup := (List.nodup_range.filter _).filter _
  have hmemS : ∀ j, j ∈ S ↔ j < code.2.1.length ∧ tagAt code.2.1 j = 2 ∧
      edgeAt code.2.1 j = edgeAt code.2.1 k := by
    intro j; simp [hS, hJ]; exact fun _ => and_comm
  obtain ⟨a, b, hSe⟩ : ∃ a b, S = [a, b] := by
    match S, hcount with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  · rw [hSe] at hkS hnd
    have hab : a ≠ b := by simpa using hnd
    have ha := (hmemS a).mp (by rw [hSe]; simp)
    have hb := (hmemS b).mp (by rw [hSe]; simp)
    rcases List.mem_pair.mp hkS with rfl | rfl
    · refine ⟨b, hb.1, Ne.symm hab, hb.2.1, hb.2.2, fun j hj hjt hje => ?_⟩
      have := (hmemS j).mpr ⟨hj, hjt, hje⟩
      rw [hSe] at this; exact List.mem_pair.mp this
    · refine ⟨a, ha.1, hab, ha.2.1, ha.2.2, fun j hj hjt hje => ?_⟩
      have := (hmemS j).mpr ⟨hj, hjt, hje⟩
      rw [hSe] at this
      exact (List.mem_pair.mp this).symm

/-- The edge mate of a leg is the other leg of its edge. -/
theorem tauN_leg (hl : LegsPaired steps) {a b : ℕ} (ha : a < steps.length) (hta : tagAt steps a = 2)
    (hb : b < steps.length) (htb : tagAt steps b = 2) (hab : a ≠ b)
    (he : edgeAt steps b = edgeAt steps a) : tauN steps a = b := by
  obtain ⟨k', hk', hne, ht2, he', huniq⟩ := hl a ha hta
  have hbk : b = k' := by
    rcases huniq b hb htb he with h | h
    · exact absurd h.symm hab
    · exact h
  subst hbk
  have hn1 : tagAt steps a ≠ 0 := by omega
  have hn2 : tagAt steps a ≠ 1 := by omega
  simp only [tauN, hn1, hn2, ↓reduceIte]
  apply findIdx_range_eq _ hk' (by simp [hne, ht2, he'])
  intro j hj
  simp only [decide_eq_false_iff_not, not_and]
  intro hja hjt hje
  rcases huniq j (by omega) hjt hje with h' | h'
  · exact hja h'
  · omega

/-- Mapping commutes with erasing an index. -/
theorem map_eraseIdx' {α β : Type} (f : α → β) (l : List α) (i : ℕ) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map, List.getElem?_eraseIdx, List.getElem?_eraseIdx]
  split_ifs <;> simp

/-- **A cap order emptying the word of legs closes the done legs.** -/
theorem capsClose_of_capRun (hv : ValidWalk steps) (hl : LegsPaired steps) :
    ∀ (caps J : List ℕ) (word : List (ℕ × VertexCode)), J.Nodup →
      (∀ j ∈ J, j < steps.length ∧ tagAt steps j = 2) →
      word.map Prod.fst = J.map (edgeAt steps) → capRun word caps = some [] →
      CapsClose (J.map fun j => (edgeAt steps j, outN steps j)) caps
  | [], J, word, _, _, hw, hrun => by
    have : word = [] := by simpa [capRun] using hrun
    subst this
    have : J = [] := by simpa using hw.symm
    subst this; rfl
  | e :: rest, J, word, hnd, hJ, hw, hrun => by
    simp only [capRun] at hrun
    cases hcs : capStep word e with
    | none => rw [hcs] at hrun; simp at hrun
    | some w' =>
      rw [hcs, Option.bind_some] at hrun
      have hidx : word.findIdx (fun x => x.1 = e) = J.findIdx (fun j => edgeAt steps j = e) := by
        have := congrArg (fun l => l.findIdx (fun x => decide (x = e))) hw
        simp only [List.findIdx_map] at this
        exact this
      have hidx' : (J.map fun j => (edgeAt steps j, outN steps j)).findIdx (fun x => x.1 = e) =
          J.findIdx (fun j => edgeAt steps j = e) := by
        rw [List.findIdx_map]; rfl
      set i := J.findIdx (fun j => edgeAt steps j = e) with hi
      have hlenw : word.length = J.length := by simpa using congrArg List.length hw
      unfold capStep at hcs
      simp only [hidx] at hcs
      split at hcs
      · rename_i x hx
        split_ifs at hcs with hc
        cases hcs
        have hi1 : i + 1 < J.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1; omega
        have hiJ : i < J.length := by omega
        have he1 : edgeAt steps J[i] = e := by
          have := List.findIdx_getElem (p := fun j => decide (edgeAt steps j = e)) (xs := J)
            (w := hiJ)
          simpa using this
        have he2 : edgeAt steps J[i + 1] = e := by
          have h1 := congrArg (fun l => l[i + 1]?) hw
          simp only [List.getElem?_map, hx, List.getElem?_eq_getElem hi1, Option.map_some,
            Option.some.injEq] at h1
          rw [← h1]; exact hc.1
        have hne : J[i] ≠ J[i + 1] := by
          intro h
          have := (List.Nodup.getElem_inj_iff hnd).mp h
          omega
        have hmi := hJ _ (List.getElem_mem hiJ)
        have hmi1 := hJ _ (List.getElem_mem hi1)
        have htau := tauN_leg hl hmi.1 hmi.2 hmi1.1 hmi1.2 hne (he2.trans he1.symm)
        have hopp : outN steps J[i + 1] = !outN steps J[i] := by
          rw [← htau, outN_tauN hv hl hmi.1]
        refine ⟨?_, ?_, ?_⟩
        · rw [hidx']; simpa using hi1
        · rw [hidx']
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem hiJ, hopp]
        · rw [hidx', ← map_eraseIdx', ← map_eraseIdx']
          refine capsClose_of_capRun hv hl rest _ _ ?_ ?_ ?_ hrun
          · exact ((List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist _ _)).nodup hnd
          · intro j hj
            exact hJ j (((List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist _ _)).subset hj)
          · rw [map_eraseIdx', map_eraseIdx', hw, ← map_eraseIdx', ← map_eraseIdx']
      · simp at hcs

/-- **The cap order of a correct plane tree code closes its done legs.** -/
theorem capsClose_of_correct (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e]) :
    CapsClose (doneAt code.2.1 code.2.1.length) code.2.2 := by
  obtain ⟨st, hst, hmap⟩ := legs_of_correct hc
  have hv := validWalk_of_correct hc
  have hl := legsPaired_of_correct hc hlegs
  unfold doneAt
  refine capsClose_of_capRun hv hl code.2.2 _ st.legs (List.nodup_range.filter _) ?_ hmap
    (hc.caps st hst)
  intro j hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  exact hj

/-- **The compiled groups of a correct plane tree code run `[A]` to the empty word.** -/
theorem compiledGroupsOf_run_of_correct {N : ℕ} {W : Type} (words : W → List (LineLetter N))
    (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
    (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap words).Perm occ)
    (hc : PlaneTreeCorrectOn far verts edgeCount edgeLegsOf code)
    (hlegs : ∀ e < edgeCount, (edgeLegsOf e).map Prod.fst = [e, e]) :
    runLayers words [CompiledLetter.even]
      ((compiledGroupsOf hN words collect code).flatMap (Group.layers words)) = some [] :=
  compiledGroupsOf_run words hN collect hcollect code (validWalk_of_correct hc)
    (legsPaired_of_correct hc hlegs) (capsClose_of_correct hc hlegs)

end SymPlGH.Evaluation.Ordinary.TypedRecord
