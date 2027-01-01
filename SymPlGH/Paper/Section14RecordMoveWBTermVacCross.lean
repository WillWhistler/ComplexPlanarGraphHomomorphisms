module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCodes

/-!
# The unshaded bigon on records: the crossing above the leaf of `Q` from the shape of its tree (Theorem 14.10)

A crossing just above a corner leaf names that leaf among the corner leaves (`RTree.crossAt_mem`). So when the tree of
the vertex of `φ i` starts with the stack of `Q` above its leaf (`VisitShape`), the crossing above the leaf is that of
the stack, or there is none when the stack is empty (`vacCross_of_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.vac_crossAt_mem {k : ℕ} : ∀ {t : RTree} {x : ℕ × ℕ × Bool}, t.crossAt k = some x → k ∈ t.cornerNames
  | .equality cs, x, h => RForest.vac_crossAt_mem (t := cs) h
  | .crossing _ _ _ c, x, h => by
    simp only [RTree.crossAt] at h
    split at h
    · rename_i hc
      cases c with
      | corner m => simp [RTree.cornerName?] at hc; simp [RTree.cornerNames, hc]
      | _ => simp [RTree.cornerName?] at hc
    · exact RTree.vac_crossAt_mem (t := c) h
  | .readout _ _ _ _, x, h => by simp [RTree.crossAt] at h
  | .corner _, x, h => by simp [RTree.crossAt] at h
theorem RForest.vac_crossAt_mem {k : ℕ} : ∀ {t : RForest} {x : ℕ × ℕ × Bool}, t.crossAt k = some x →
    k ∈ t.cornerNames
  | .nil, x, h => by simp [RForest.crossAt] at h
  | .cons t rest, x, h => by
    simp only [RForest.crossAt] at h
    simp only [RForest.cornerNames, List.mem_append]
    split at h
    · rename_i y hy; exact Or.inl (RTree.vac_crossAt_mem hy)
    · exact Or.inr (RForest.vac_crossAt_mem h)
end

/-- A tree that holds no leaf `k` has no crossing above it. -/
theorem RForest.vac_crossAt_none {k : ℕ} {t : RForest} (h : k ∉ t.cornerNames) : t.crossAt k = none := by
  cases hc : t.crossAt k with
  | none => rfl
  | some x => exact absurd (RForest.vac_crossAt_mem hc) h

/-- **The crossing above the leaf of `Q` from the shape of the tree of the vertex of `φ i`.** -/
theorem vacCross_of_top {r : Record} {i : ℕ} {ps : StripStack} {T : RTree}
    (hroot : RootShape r (r.graph.vacPhi i) T) (htop : StackTop r (r.vacCorner i) ps T)
    (hnd : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup) :
    (stackWord ps = [] → r.vacCross i = none) ∧
      (stackWord ps ≠ [] → ∃ κ p, r.vacCross i = some (κ, p, false) ∧ r.program.word p = stackWord ps ∧
        VacTop (r.wbTreeAt (r.graph.vacPhi i)) κ p (r.vacCorner i)) := by
  refine ⟨fun hps => ?_, fun hps => ?_⟩
  · have hT := htop.1 hps
    subst hT
    unfold Record.vacCross
    rcases hroot with h | ⟨rest, h⟩ <;> rw [h]
    · simp [RTree.crossAt]
    · simp only [RTree.crossAt, RForest.crossAt]
      rw [h] at hnd
      simp only [RTree.cornerNames, RForest.cornerNames, List.singleton_append, List.nodup_cons] at hnd
      exact RForest.vac_crossAt_none hnd.1
  · obtain ⟨κ, p, hT, hw⟩ := htop.2 hps
    subst hT
    refine ⟨κ, p, ?_, hw, ?_⟩
    · unfold Record.vacCross
      rcases hroot with h | ⟨rest, h⟩ <;> rw [h] <;> simp [RTree.crossAt, RForest.crossAt, RTree.cornerName?]
    · rcases hroot with h | ⟨rest, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rest, h⟩

end SymPlGH.Paper.Section14Record
