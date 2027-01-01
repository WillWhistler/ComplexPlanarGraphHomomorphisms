module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRenode

/-!
# The contour of a tree as the sides its items read (Lemma 14.39(d))

The contour of a tree lists, item by item, the node of the item and whether the item reads the dual of the string of
its node: the near side of a crossing by the passage, the far side by the inverse passage, a readout leaf never
(`RTree.contour_sideDual`). In a record whose trees have distinct keys, these passages are the passages of the
record (`Record.contour_sideDual`). The nodes of the regrouping along the contour are the nodes themselves where
the entry reads no dual, and else new nodes holding the dual, written in order after the program
(`slRegroupNodes_getD`, `slRegroupNodes_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- Whether an item reads the dual of the string of its node, from a list of passages. -/
def dualOfL (L : List (ℕ × Bool)) (it : RItem) : Bool :=
  match it.sideCode, L.lookup it.key with
  | 0, some inv => !inv
  | 1, some inv => inv
  | _, _ => false

theorem sideDual_eq_dualOfL (r : Record) (it : RItem) :
    Record.sideDual r it.key it.sideCode = dualOfL (Record.crossingInvs r) it := rfl

mutual
/-- **The contour of a tree is the list of the nodes of its items with the sides they read.** -/
theorem RTree.contour_sideDual (L : List (ℕ × Bool)) : ∀ t : RTree,
    (∀ x ∈ t.crossingsKI, L.lookup x.1 = some x.2) → t.contour = t.ritems.map fun it => (it.node, dualOfL L it)
  | .equality cs, h => RForest.contour_sideDual L cs h
  | .crossing κ p inv c, h => by
    have hκ : L.lookup κ = some inv := h (κ, inv) (by simp [RTree.crossingsKI])
    have hc := RTree.contour_sideDual L c (fun x hx => h x (by simp [RTree.crossingsKI, hx]))
    simp only [RTree.contour, RTree.ritems, List.map_cons, List.map_append, hc]
    simp [dualOfL, RItem.sideCode, nearSide, farSide, hκ]
  | .readout κ k p dd, _ => by
    simp [RTree.contour, RTree.ritems, dualOfL, RItem.sideCode, readSide]
  | .corner _, _ => rfl

theorem RForest.contour_sideDual (L : List (ℕ × Bool)) : ∀ cs : RForest,
    (∀ x ∈ (RTree.equality cs).crossingsKI, L.lookup x.1 = some x.2) →
      (RTree.equality cs).contour = (RTree.equality cs).ritems.map fun it => (it.node, dualOfL L it)
  | .nil, _ => rfl
  | .cons t rest, h => by
    have h1 := RTree.contour_sideDual L t (fun x hx => h x (by simp [RTree.crossingsKI, RForest.crossingsKI, hx]))
    have h2 := RForest.contour_sideDual L rest (fun x hx => h x (by
      simp only [RTree.crossingsKI] at hx
      simp [RTree.crossingsKI, RForest.crossingsKI, hx]))
    simp only [RTree.contour, RTree.ritems, RForest.contour, RForest.ritems] at h2 ⊢
    rw [h1, h2, List.map_append]
end

/-- **In a record whose trees have distinct keys, the contour of a tree lists the sides its items read.** -/
theorem Record.contour_sideDual {r : Record} {t : RTree} (ht : t ∈ r.trees)
    (hk : (r.trees.flatMap RTree.keys).Nodup) :
    t.contour = t.ritems.map fun it => (it.node, Record.sideDual r it.key it.sideCode) := by
  simp only [sideDual_eq_dualOfL]
  refine RTree.contour_sideDual _ t fun x hx => ?_
  unfold Record.crossingInvs
  rw [flatMap_crossingsKI_T]
  refine lookup_some_rn ?_ ?_
  · rw [List.map_map]
    have hsub := flatMap_crossT_keys_sub r.trees
    exact List.Nodup.sublist (by simpa [Function.comp_def] using hsub) hk
  · rw [← flatMap_crossingsKI_T]
    exact List.mem_flatMap.mpr ⟨t, ht, hx⟩

/-! ## The nodes of a regrouping -/

/-- **The node of the regrouping at an entry**: the node itself where the entry reads no dual, else a new node holding
its dual, written after the program and the nodes before it. -/
theorem slRegroupNodes_getD : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)) (j : ℕ), j < cs.length →
    ((cs.getD j (0, false)).2 = true ∧ (slRegroupNodes ws cs).1.getD j 0 = (cs.getD j (0, false)).1) ∨
    ((cs.getD j (0, false)).2 = false ∧ ws.length ≤ (slRegroupNodes ws cs).1.getD j 0 ∧
      (slRegroupNodes ws cs).1.getD j 0 < (slRegroupNodes ws cs).2.length ∧
      (slRegroupNodes ws cs).2.getD ((slRegroupNodes ws cs).1.getD j 0) .empty = .dual (cs.getD j (0, false)).1)
  | _, [], _, h => absurd h (by simp)
  | ws, x :: xs, j, h => by
    obtain ⟨m, hm⟩ := slRegroupNodes_grow (slNearNode ws x.1 x.2).2 xs
    cases j with
    | zero =>
      simp only [slRegroupNodes, List.getD_cons_zero]
      rcases x with ⟨p, b⟩
      cases b
      · right
        simp only [slNearNode, Bool.false_eq_true, ↓reduceIte] at hm ⊢
        refine ⟨trivial, le_refl _, ?_, ?_⟩
        · rw [hm]; simp
        · rw [hm, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
          simp
      · left; exact ⟨rfl, by simp [slNearNode]⟩
    | succ j =>
      simp only [slRegroupNodes, List.getD_cons_succ]
      have ih := slRegroupNodes_getD (slNearNode ws x.1 x.2).2 xs j (by simpa using h)
      have hle : ws.length ≤ (slNearNode ws x.1 x.2).2.length := by
        unfold slNearNode; split <;> simp
      rcases ih with ih | ⟨h1, h2, h3, h4⟩
      · exact .inl ih
      · exact .inr ⟨h1, le_trans hle h2, h3, h4⟩

/-- A new node of the regrouping of a tail lies above the node of a head reading the dual. -/
theorem slRegroupNodes_tail_low (ws : WordProgram) (x : ℕ × Bool) (hx : x.2 = false) (xs : List (ℕ × Bool)) (i : ℕ)
    (hi : i < xs.length) (hfi : (xs.getD i (0, false)).2 = false) :
    ws.length < (slRegroupNodes (slNearNode ws x.1 x.2).2 xs).1.getD i 0 := by
  rcases slRegroupNodes_getD (slNearNode ws x.1 x.2).2 xs i hi with ⟨h1, -⟩ | ⟨-, h2, -, -⟩
  · rw [hfi] at h1; cases h1
  · have : ws.length < (slNearNode ws x.1 x.2).2.length := by unfold slNearNode; rw [hx]; simp
    omega

/-- **Distinct entries reading the dual have distinct new nodes.** -/
theorem slRegroupNodes_inj : ∀ (ws : WordProgram) (cs : List (ℕ × Bool)) (j j' : ℕ), j < cs.length →
    j' < cs.length → (cs.getD j (0, false)).2 = false → (cs.getD j' (0, false)).2 = false →
    (slRegroupNodes ws cs).1.getD j 0 = (slRegroupNodes ws cs).1.getD j' 0 → j = j'
  | _, [], _, _, h, _, _, _, _ => absurd h (by simp)
  | ws, x :: xs, j, j', hj, hj', hf, hf', he => by
    have h0 : x.2 = false → (slRegroupNodes ws (x :: xs)).1.getD 0 0 = ws.length := fun hx => by
      simp only [slRegroupNodes, List.getD_cons_zero, slNearNode, hx, Bool.false_eq_true, ↓reduceIte]
    cases j with
    | zero =>
      cases j' with
      | zero => rfl
      | succ k =>
        exfalso
        have hx : x.2 = false := hf
        have := slRegroupNodes_tail_low ws x hx xs k (by simpa using hj') hf'
        rw [h0 hx] at he
        simp only [slRegroupNodes, List.getD_cons_succ] at he
        omega
    | succ k =>
      cases j' with
      | zero =>
        exfalso
        have hx : x.2 = false := hf'
        have := slRegroupNodes_tail_low ws x hx xs k (by simpa using hj) hf
        rw [h0 hx] at he
        simp only [slRegroupNodes, List.getD_cons_succ] at he
        omega
      | succ k' =>
        simp only [slRegroupNodes, List.getD_cons_succ] at he
        have := slRegroupNodes_inj (slNearNode ws x.1 x.2).2 xs k k' (by simpa using hj) (by simpa using hj') hf hf' he
        omega

end SymPlGH.Paper.Section14Record
