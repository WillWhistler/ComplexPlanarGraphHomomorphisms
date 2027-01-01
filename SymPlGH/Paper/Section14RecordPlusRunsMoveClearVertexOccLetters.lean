module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexRunSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveChainRibbons

/-!
# The occurrences of the old nodes through the clearing, letter by letter (Theorem 14.10, Lemma 14.23)

An item reads the node of its string as its dual by the flag of its side and its passage (`sideDual_of_atom`); the
chains of the clearing pass forwards. So an occurrence of an old node at an old item of the tree of the vertex is an
occurrence at the letters of its atom in the item of its token (`hubTok_occs`), an occurrence in an old content stays
in the content with the placed cups; and back.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem lookup_eq_of_mem_nodup {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (l.map Prod.fst).Nodup →
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (j, c) :: l, k, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp
    · have hkj : k ≠ j := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      have : (k == j) = false := by simpa using hkj
      simp only [List.lookup, this]
      exact lookup_eq_of_mem_nodup hnd.2 h

mutual
theorem RTree.cv_crossingsKI_keys_sub : ∀ t : RTree, (t.crossingsKI.map Prod.fst).Sublist t.keys
  | .equality cs => RForest.cv_crossingsKI_keys_sub cs
  | .crossing κ _ _ c => by
    simp only [RTree.crossingsKI, RTree.keys, List.map_cons]
    exact (RTree.cv_crossingsKI_keys_sub c).cons₂ κ
  | .readout _ _ _ _ => by simp [RTree.crossingsKI, RTree.keys]
  | .corner _ => by simp [RTree.crossingsKI, RTree.keys]

theorem RForest.cv_crossingsKI_keys_sub : ∀ cs : RForest, (cs.crossingsKI.map Prod.fst).Sublist cs.keys
  | .nil => by simp [RForest.crossingsKI, RForest.keys]
  | .cons t rest => by
    simp only [RForest.crossingsKI, RForest.keys, List.map_append]
    exact (RTree.cv_crossingsKI_keys_sub t).append (RForest.cv_crossingsKI_keys_sub rest)
end

mutual
theorem RTree.oatoms_crossingsKI : ∀ (t : RTree) {κ p : ℕ} {s inv : Bool},
    CAtom.old ⟨κ, some s, p⟩ inv ∈ t.oatoms → (κ, inv) ∈ t.crossingsKI
  | .equality cs, _, _, _, _, h => RForest.oatoms_crossingsKI cs h
  | .crossing key p' inv' c, κ, p, s, inv, h => by
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at h
    simp only [RTree.crossingsKI, List.mem_cons]
    rcases h with h | h | h
    · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, -⟩, rfl⟩ := h
      exact .inl rfl
    · exact .inr (RTree.oatoms_crossingsKI c h)
    · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, -⟩, rfl⟩ := h
      exact .inl rfl
  | .readout _ _ _ _, _, _, _, _, h => by simp [RTree.oatoms] at h
  | .corner _, _, _, _, _, h => by simp [RTree.oatoms] at h

theorem RForest.oatoms_crossingsKI : ∀ (cs : RForest) {κ p : ℕ} {s inv : Bool},
    CAtom.old ⟨κ, some s, p⟩ inv ∈ cs.oatoms → (κ, inv) ∈ cs.crossingsKI
  | .nil, _, _, _, _, h => by simp [RForest.oatoms] at h
  | .cons t rest, _, _, _, _, h => by
    simp only [RForest.oatoms, List.mem_append] at h
    simp only [RForest.crossingsKI, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.oatoms_crossingsKI t h)
    · exact .inr (RForest.oatoms_crossingsKI rest h)
end

/-- **An item of a tree reads the node of its string as its dual by the flag of its side and its passage.** -/
theorem sideDual_of_atom {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {T : RTree} (hT : T ∈ r.rtrees)
    {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ T.oatoms) :
    Record.sideDual r it.key it.sideCode = itemFlag it inv := by
  obtain ⟨κ, s, p⟩ := it
  rcases s with _ | b
  · simp [Record.sideDual, RItem.sideCode, readSide, itemFlag]
  · have hKI := RTree.oatoms_crossingsKI T h
    have hsub : ∀ ts : List RTree, ((ts.flatMap RTree.crossingsKI).map Prod.fst).Sublist (ts.flatMap RTree.keys) := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append]
        exact (RTree.cv_crossingsKI_keys_sub t).append ih
    have hl : (Record.crossingInvs r).lookup κ = some inv := by
      apply lookup_eq_of_mem_nodup
      · exact hnd.sublist (hsub r.rtrees)
      · exact List.mem_flatMap.mpr ⟨T, hT, hKI⟩
    cases b
    · simp [Record.sideDual, RItem.sideCode, nearSide, itemFlag, hl]
    · simp [Record.sideDual, RItem.sideCode, farSide, itemFlag, hl]

mutual
/-- The chains of the clearing pass forwards. -/
theorem RTree.bare_oatoms_false : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∀ c ∈ (t.bare acc s).1,
    ∀ it inv, CAtom.old it inv ∈ c.oatoms → inv = false
  | .equality .nil, none, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc; simp [RTree.oatoms, RForest.oatoms] at h
  | .equality .nil, some P, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    simp only [RTree.oatoms, RForest.oatoms, List.nil_append, List.mem_cons, List.mem_singleton,
      CAtom.old.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> exact h.2
  | .equality (.cons t rest), acc, s, c, hc, it, inv, h => by
    rw [RTree.bare_equality_cons] at hc
    exact RForest.bare_oatoms_false (.cons t rest) acc s c hc it inv h
  | .crossing _ p inv' c', acc, s, c, hc, it, inv, h => by
    rw [RTree.bare_crossing] at hc
    exact RTree.bare_oatoms_false c' _ _ c hc it inv h
  | .readout key k z d, none, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    simp only [RTree.oatoms, List.mem_singleton, CAtom.old.injEq] at h
    exact h.2
  | .readout key k z d, some P, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    simp only [RTree.oatoms, List.mem_singleton, CAtom.old.injEq] at h
    exact h.2
  | .corner cn, none, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc; simp [RTree.oatoms] at h
  | .corner cn, some P, s, c, hc, it, inv, h => by
    simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, CAtom.old.injEq,
      List.not_mem_nil, or_false, reduceCtorEq, false_or] at h
    rcases h with h | h <;> exact h.2

theorem RForest.bare_oatoms_false : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), ∀ c ∈ (cs.bare acc s).1,
    ∀ it inv, CAtom.old it inv ∈ c.oatoms → inv = false
  | .nil, _, _, c, hc, _, _, _ => by simp [RForest.bare] at hc
  | .cons t rest, acc, s, c, hc, it, inv, h => by
    rw [RForest.bare_cons] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact RTree.bare_oatoms_false t acc s c hc it inv h
    · exact RForest.bare_oatoms_false rest acc _ c hc it inv h
end

theorem perm_swap4 (a b c d : List ℕ) : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right d List.perm_append_comm

mutual
theorem RTree.keys_perm_items : ∀ t : RTree,
    t.keys.Perm (t.crossingsKN.map Prod.fst ++ t.readoutsKND.map Prod.fst)
  | .equality cs => RForest.keys_perm_items cs
  | .crossing κ _ _ c => by
    simp only [RTree.keys, RTree.crossingsKN, RTree.readoutsKND, List.map_cons, List.cons_append]
    exact (RTree.keys_perm_items c).cons κ
  | .readout _ _ _ _ => by simp [RTree.keys, RTree.crossingsKN, RTree.readoutsKND]
  | .corner _ => by simp [RTree.keys, RTree.crossingsKN, RTree.readoutsKND]

theorem RForest.keys_perm_items : ∀ cs : RForest,
    cs.keys.Perm (cs.crossingsKN.map Prod.fst ++ cs.readoutsKND.map Prod.fst)
  | .nil => by simp [RForest.keys, RForest.crossingsKN, RForest.readoutsKND]
  | .cons t rest => by
    simp only [RForest.keys, RForest.crossingsKN, RForest.readoutsKND, List.map_append]
    exact ((RTree.keys_perm_items t).append (RForest.keys_perm_items rest)).trans (perm_swap4 _ _ _ _)
end

theorem trees_keys_perm : ∀ ts : List RTree, (ts.flatMap RTree.keys).Perm
    ((ts.flatMap RTree.crossingsKN).map Prod.fst ++ (ts.flatMap RTree.readoutsKND).map Prod.fst)
  | [] => by simp
  | t :: ts => by
    simp only [List.flatMap_cons, List.map_append]
    exact ((RTree.keys_perm_items t).append (trees_keys_perm ts)).trans (perm_swap4 _ _ _ _)

/-- **A key names one item kind and one node.** -/
theorem items_key_unique {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) :
    (∀ κ p p', (κ, p) ∈ Record.crossingItems r → (κ, p') ∈ Record.crossingItems r → p = p') ∧
    (∀ κ p p' d, (κ, p) ∈ Record.crossingItems r → (κ, p', d) ∈ Record.readoutItems r → False) := by
  have h := ((trees_keys_perm r.rtrees).nodup_iff).mp hnd
  rw [List.nodup_append] at h
  obtain ⟨h₁, -, h₃⟩ := h
  refine ⟨fun κ p p' a b => ?_, fun κ p p' d a b => ?_⟩
  · unfold Record.crossingItems at a b
    have := List.inj_on_of_nodup_map h₁ a b rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  · unfold Record.crossingItems at a
    unfold Record.readoutItems at b
    exact h₃ κ (List.mem_map_of_mem (f := Prod.fst) a) κ (List.mem_map_of_mem (f := Prod.fst) b) rfl

theorem RTree.oatoms_collapse : ∀ L : List RTree, (RTree.collapse L).oatoms = L.flatMap RTree.oatoms
  | [] => by simp [RTree.collapse, RTree.oatoms, RForest.oatoms]
  | [t] => by simp [RTree.collapse]
  | t :: u :: ts => by
    simp only [RTree.collapse, RTree.oatoms]
    exact RForest.oatoms_ofTrees (t :: u :: ts)

end SymPlGH.Paper.Section14Record
