module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFacts

/-!
# The unshaded bigon on records: the nodes the contents of the visit write (Theorem 14.10, `The diagram`)

The rotations of the contents number at most one for each dart and one more (`VisitSpot.rots`). The cups placed in the
content of a face are at most the cups of the face, since the items of its new reading have distinct keys and sides;
over all faces they are at most the cups between consecutive visits, since a cup lies across one edge of `F₁` and so in
one face; and the visits are at most one for each hanging tree on an edge of `F₁` and one for each edge of `F₁`, at
most half the darts (`sum_faceExprs_le`, `sum_faceProg_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

theorem sum_ite_le_one (P : ℕ → Bool) : ∀ n : ℕ, (∀ i < n, ∀ j < n, P i → P j → i = j) →
    ((List.range n).map fun i => if P i then 1 else 0).sum ≤ 1
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hn : P n = true
    · have : ((List.range n).map fun i => if P i then 1 else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hi' := List.mem_range.mp hi
        have : P i = false := by
          by_contra hp
          have := h i (by omega) n (by omega) (by simpa using hp) hn
          omega
        simp [this]
      rw [this, if_pos hn]
    · rw [if_neg hn]
      have := sum_ite_le_one P n fun i hi j hj => h i (by omega) j (by omega)
      omega

/-- **Filters by predicates that hold of each entry for at most one index** take at most the entries in all. -/
theorem sum_filter_le {α : Type} (P : ℕ → α → Bool) (n : ℕ) : ∀ (T : List α),
    (∀ c ∈ T, ∀ i < n, ∀ j < n, P i c → P j c → i = j) →
    ((List.range n).map fun i => (T.filter (P i)).length).sum ≤ T.length
  | [], _ => by simp
  | c :: T, h => by
    have e : ((List.range n).map fun i => ((c :: T).filter (P i)).length) =
        (List.range n).map fun i => (if P i c then 1 else 0) + (T.filter (P i)).length := by
      refine List.map_congr_left fun i _ => ?_
      simp only [List.filter_cons]
      split <;> simp_all <;> omega
    rw [e, sum_map_add']
    have h₁ := sum_ite_le_one (fun i => P i c) n fun i hi j hj => h c List.mem_cons_self i hi j hj
    have h₂ := sum_filter_le P n T fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    simp only [List.length_cons]
    omega

theorem sum_ite_key_count (Ks : List ℕ) (k m : ℕ) :
    (Ks.map fun e => if e = k then m else 0).sum = Ks.count k * m := by
  induction Ks with
  | nil => simp
  | cons a Ks ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    by_cases ha : a = k <;> simp [ha] <;> ring

/-- **The lengths of the entries at distinct keys** take at most all lengths. -/
theorem sum_lookup_le {β : Type} : ∀ (l : List (ℕ × List β)) (Ks : List ℕ), Ks.Nodup →
    (Ks.map fun e => ((l.lookup e).getD []).length).sum ≤ (l.map fun s => s.2.length).sum
  | [], Ks, _ => by simp [List.lookup]
  | s :: l, Ks, hK => by
    have e : (Ks.map fun e => (((s :: l).lookup e).getD []).length) =
        Ks.map fun e => (if e = s.1 then s.2.length else 0) + (if e = s.1 then 0 else ((l.lookup e).getD []).length) := by
      refine List.map_congr_left fun e _ => ?_
      obtain ⟨k, v⟩ := s
      simp only [List.lookup]
      by_cases hk : e = k
      · subst hk; simp
      · have : (e == k) = false := by simpa using hk
        simp [this, hk]
    rw [e, sum_map_add']
    have h₁ : (Ks.map fun e => if e = s.1 then s.2.length else 0).sum ≤ s.2.length := by
      have hc : Ks.count s.1 ≤ 1 := List.nodup_iff_count_le_one.mp hK s.1
      rw [sum_ite_key_count]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> simp [h]
    have h₂ : (Ks.map fun e => if e = s.1 then 0 else ((l.lookup e).getD []).length).sum ≤
        (Ks.map fun e => ((l.lookup e).getD []).length).sum :=
      sum_map_le_of_le _ _ _ fun e _ => by split <;> omega
    have h₃ := sum_lookup_le l Ks hK
    simp only [List.map_cons, List.sum_cons]
    omega

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

theorem tagCups_length : ∀ l : List (ℕ × Visit), (V.tagCups r l).length ≤ l.length
  | [] => le_refl _
  | [_] => by simp [tagCups]
  | a :: b :: l => by
    simp only [tagCups, List.length_cons]
    have := tagCups_length (b :: l)
    simp only [List.length_cons] at this
    omega

theorem visitTagged_length : (V.visitTagged r).length ≤
    ((V.host r).map fun e => (stretch r e).length).sum + (V.host r).length := by
  unfold visitTagged
  rw [List.length_flatMap]
  have : ∀ e, ((fringeVisits r e ++ (if V.visited r (r.graph.R e) then [Visit.corner (r.graph.R e)] else [])).map
      (e, ·)).length ≤ (stretch r e).length + 1 := by
    intro e
    simp only [List.length_map, List.length_append, fringeVisits, List.length_range]
    split <;> simp
  calc ((V.host r).map fun e => ((fringeVisits r e ++ (if V.visited r (r.graph.R e) then
        [Visit.corner (r.graph.R e)] else [])).map (e, ·)).length).sum
      ≤ ((V.host r).map fun e => (stretch r e).length + 1).sum := sum_map_le_of_le _ _ _ fun e _ => this e
    _ = _ := by rw [sum_map_add']; simp

theorem cupStartPositions_length (len : RItem → ℕ) (C : List (RItem × RItem)) :
    ∀ (pre : ℕ) (L : List RItem), (cupStartPositions len C pre L).length = (L.filter (isCupStart C)).length
  | _, [] => rfl
  | pre, a :: L => by
    simp only [cupStartPositions, List.length_append, List.filter_cons, cupStartPositions_length len C _ L]
    split <;> simp <;> omega

theorem filter_cupStart_le {C : List (RItem × RItem)} {L : List RItem} (h : (L.map RItem.ks).Nodup) :
    (L.filter (isCupStart C)).length ≤ C.length := by
  have hsub : ((L.filter (isCupStart C)).map RItem.ks).Subperm (C.map fun c => c.1.ks) := by
    refine List.Nodup.subperm ((List.filter_sublist).map _ |>.nodup h) fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, hca⟩ := List.mem_filter.mp ha
    unfold isCupStart at hca
    obtain ⟨c, hc, e⟩ := List.any_eq_true.mp hca
    exact List.mem_map.mpr ⟨c, hc, by simpa using e⟩
  have := hsub.length_le
  simpa using this

theorem sublist_flatMap_mem {α β : Type} (g : α → List β) : ∀ {l : List α} {x : α}, x ∈ l → (g x).Sublist (l.flatMap g)
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap_mem g h).trans (List.sublist_append_right _ _)

theorem index_unique_of_flatMap {α : Type} {L : List (List ℕ × α)} (hnd : (L.flatMap Prod.fst).Nodup) {i j w : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hwi : w ∈ L[i].1) (hwj : w ∈ L[j].1) : i = j := by
  obtain ⟨-, hp⟩ := List.nodup_flatMap.mp hnd
  rw [List.pairwise_iff_getElem] at hp
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp i j hi hj h hwi hwj
  · exact hp j i hj hi h hwj hwi

variable {K : RecordKit} {letters : List ℕ}

/-- The items of a new reading have distinct keys and sides. -/
theorem newReading_ks_nodup (hs : VisitSpot r V) (hS : StageInv K letters r) {fi : ℕ} (hfi : fi < r.faces.length) :
    ((Record.faceReading (V.faceAfter r (faceAt r fi))).map RItem.ks).Nodup := by
  have hk := visitBase_itemsKeyed hs hS.facesNodup hS.entriesStart hS.keyed hS.itemsOfTrees
  have hmem : V.faceAfter r (faceAt r fi) ∈ (V.visitBase r).faces := by
    simp only [visitBase_faces]
    refine List.mem_map.mpr ⟨faceAt r fi, ?_, rfl⟩
    unfold faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem _
  have hsub := (sublist_flatMap_mem (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten) hmem).map RItem.ks
  have h₁ : ((V.faceAfter r (faceAt r fi)).2.1.flatten.map RItem.ks).Nodup := hsub.nodup hk.1
  unfold Record.faceReading
  exact ((List.reverse_perm _).flatten.map RItem.ks).nodup_iff.mpr h₁

/-- **The cups placed in all contents are at most the cups between consecutive visits.** -/
theorem sum_stepCups_le (hs : VisitSpot r V) (hS : StageInv K letters r) :
    ((List.range r.faces.length).map fun fi => (V.stepCups r fi).length).sum ≤ (V.tagCups r (V.visitTagged r)).length := by
  have hc := hs.code
  have step : ∀ fi < r.faces.length, (V.stepCups r fi).length ≤
      ((V.tagCups r (V.visitTagged r)).filter fun c => (faceAt r fi).1.any fun w => r.graph.R w == c.1).length := by
    intro fi hfi
    unfold stepCups
    rw [cupPositions_eq, cupStartPositions_length]
    have hN := newReading_ks_nodup r V hs hS hfi
    have hN' : ((startReading (V.faceCups r (r.faces.getD fi ([], [], 0)))
        (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0))))).map RItem.ks).Nodup := by
      unfold startReading
      split
      · exact ((List.rotate_perm _ _).map RItem.ks).nodup_iff.mpr hN
      · exact hN
    have := filter_cupStart_le (C := V.faceCups r (r.faces.getD fi ([], [], 0))) hN'
    refine this.trans (le_of_eq ?_)
    unfold faceCups faceAt
    rw [List.length_map]
  refine le_trans (sum_map_le_of_le _ _ _ fun fi hfi => step fi (List.mem_range.mp hfi)) ?_
  refine sum_filter_le _ _ _ fun c _ i hi j hj hpi hpj => ?_
  obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hpi
  obtain ⟨w', hw', ew'⟩ := List.any_eq_true.mp hpj
  simp only [beq_iff_eq] at ew ew'
  have hfi : faceAt r i = r.faces[i] := by unfold faceAt; rw [List.getD_eq_getElem _ _ hi]
  have hfj : faceAt r j = r.faces[j] := by unfold faceAt; rw [List.getD_eq_getElem _ _ hj]
  rw [hfi] at hw; rw [hfj] at hw'
  have hwl := hS.facesNodup.2.1 _ (List.getElem_mem _) w hw
  have hwl' := hS.facesNodup.2.1 _ (List.getElem_mem _) w' hw'
  have : w = w' := hc.R_inj hwl hwl' (ew.trans ew'.symm)
  subst this
  exact index_unique_of_flatMap hS.facesNodup.1 hi hj hw hw'

/-- **The visits are at most the hanging trees and one for each edge of `F₁`.** -/
theorem tagCups_le (hs : VisitSpot r V) :
    (V.tagCups r (V.visitTagged r)).length ≤ r.hangCount + (V.host r).length := by
  refine le_trans (V.tagCups_length r _) (le_trans (V.visitTagged_length r) ?_)
  have := sum_lookup_le r.stretches (V.host r) hs.host_nodup
  unfold Record.hangCount
  unfold stretch
  omega

end WBVisitKeys

end SymPlGH.Paper.Section14Record
