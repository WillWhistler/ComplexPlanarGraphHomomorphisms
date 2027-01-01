module

public import SymPlGH.Paper.Section14RecordMoveM2FacesFuse
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The legs of the moved interval and of the new crossing (Lemma 14.8)

After the contraction the items of the moved interval read the renamed legs `yf` (`readingLegs_moved`), the near side
of the new crossing reads the strip legs `ys` reversed and its far side the old legs of the interval
(`readingLegs_K₀_near`, `readingLegs_K₀_far`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- **An item of a tree has a key of the tree and a node below every bound of the tree's nodes.** -/
theorem RTree.mem_ritems {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.key ∈ t.keys ∧ it.node < b
  | .equality cs, h, it, hit => RForest.mem_ritems cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact ⟨by simp [RTree.keys], h.1⟩
    · obtain ⟨h₁, h₂⟩ := RTree.mem_ritems c h.2 it hit
      exact ⟨by simp [RTree.keys, h₁], h₂⟩
    · exact ⟨by simp [RTree.keys], h.1⟩
  | .readout key k p d, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit
    exact ⟨by simp [RTree.keys], h⟩
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

/-- An item of a forest has a key of the forest and a node below every bound of its nodes. -/
theorem RForest.mem_ritems {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems,
    it.key ∈ cs.keys ∧ it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · obtain ⟨h₁, h₂⟩ := RTree.mem_ritems t h.1 it hit
      exact ⟨by simp [RForest.keys, h₁], h₂⟩
    · obtain ⟨h₁, h₂⟩ := RForest.mem_ritems rest h.2 it hit
      exact ⟨by simp [RForest.keys, h₁], h₂⟩
end

/-- An item of an interval has a key of the interval and a node below the bound. -/
theorem mem_intervalItems {b : ℕ} {fs : List (Bool × RTree)} (h : ∀ f ∈ fs, f.2.NodesBelow b) :
    ∀ it ∈ intervalItems fs, it.key ∈ intervalKeys fs ∧ it.node < b := by
  intro it hit
  obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨h₁, h₂⟩ := RTree.mem_ritems f.2 (h f hf) it hit
  exact ⟨List.mem_flatMap.mpr ⟨f, hf, h₁⟩, h₂⟩

/-- **The moved interval reads the renamed legs.** -/
theorem readingLegs_moved (ws more : WordProgram) (nm : Naming) (B : ℕ) (fs : List (Bool × RTree)) (yf ys : List ℕ)
    (hb : ∀ f ∈ fs, f.2.NodesBelow ws.length) (hK : ∀ κ ∈ intervalKeys fs, κ < B)
    (hnd : (readingLegs ws nm (intervalItems fs)).Nodup) (hlen : (readingLegs ws nm (intervalItems fs)).length = yf.length) :
    readingLegs (ws ++ more) (m2BaseNaming nm B (intervalKeys fs) (readingLegs ws nm (intervalItems fs)) yf ys)
      (intervalItems fs) = yf := by
  have e : readingLegs (ws ++ more) (m2BaseNaming nm B (intervalKeys fs) (readingLegs ws nm (intervalItems fs)) yf ys)
      (intervalItems fs) = (readingLegs ws nm (intervalItems fs)).map
        (renameTo (readingLegs ws nm (intervalItems fs)) yf) := by
    unfold readingLegs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    obtain ⟨hk, hn⟩ := mem_intervalItems hb it hit
    have hne : it.key ≠ 2 * B := by have := hK _ hk; omega
    simp only [RItem.legs, WordProgram.word_append ws more hn, names, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [m2BaseNaming_interval _ _ _ _ _ _ hne hk]
  rw [e, map_renameTo _ _ hnd hlen]

/-- The near side of the new crossing reads the strip legs reversed. -/
theorem readingLegs_K₀_near (ws : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) (Y : ℕ)
    (hY : (ws.word Y).length = ys.length) :
    readingLegs ws (m2BaseNaming nm B IK oldLegs yf ys) [⟨2 * B, some false, Y⟩] = ys.reverse := by
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hY]
  exact names_m2BaseNaming_near nm B IK oldLegs yf ys

/-- The far side of the new crossing reads the old legs of the interval. -/
theorem readingLegs_K₀_far (ws : WordProgram) (nm : Naming) (B : ℕ) (IK oldLegs yf ys : List ℕ) (Y : ℕ)
    (hY : (ws.word Y).length = oldLegs.length) :
    readingLegs ws (m2BaseNaming nm B IK oldLegs yf ys) [⟨2 * B, some true, Y⟩] = oldLegs := by
  simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.legs, RItem.sideCode, hY]
  exact names_m2BaseNaming_far nm B IK oldLegs yf ys

end SymPlGH.Paper.Section14Record
