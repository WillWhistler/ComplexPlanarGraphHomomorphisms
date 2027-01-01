module

public import SymPlGH.Paper.Section14RecordMoveM2InvProgram

/-!
# The depths of the readout leaves under the normal form (proof of Lemma 14.23, `Trees`)

The normal form of a tree (`RTree.norm`) only appends nodes to the program. A crossing absorbed into a readout leaf
of depth `d` gives a readout leaf of depth `d + 1` on three appended nodes; merged crossings and spliced or collapsed
equality tensors keep the readout leaves. So when every readout leaf of a tree has depth at most the length of the
program, every readout leaf of its normal form has depth at most the length of the program after it
(`RTree.norm_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The readout leaves of the forest of a list of trees are those of the trees, in order. -/
theorem RForest.readoutLeaves_ofTrees_flat : ∀ ts : List RTree,
    (RForest.ofTrees ts).readoutLeaves = ts.flatMap RTree.readoutLeaves
  | [] => by simp [RForest.ofTrees, RForest.readoutLeaves]
  | t :: ts => by
    simp only [RForest.ofTrees, RForest.readoutLeaves, List.flatMap_cons]
    rw [RForest.readoutLeaves_ofTrees_flat ts]

/-- The readout leaves of a forest are those of its trees, in order. -/
theorem RForest.readoutLeaves_trees_flat : ∀ cs : RForest,
    cs.readoutLeaves = cs.trees.flatMap RTree.readoutLeaves
  | .nil => by simp [RForest.trees, RForest.readoutLeaves]
  | .cons t rest => by
    simp only [RForest.trees, RForest.readoutLeaves, List.flatMap_cons]
    rw [RForest.readoutLeaves_trees_flat rest]

/-- **A collapsed equality tensor has the readout leaves of its further legs.** -/
theorem RTree.readoutLeaves_collapse_mem (ts : List RTree) {y : ℕ × ℕ × ℕ × ℕ}
    (hy : y ∈ (RTree.collapse ts).readoutLeaves) : ∃ t ∈ ts, y ∈ t.readoutLeaves := by
  match ts, hy with
  | [], hy => simp [RTree.collapse, RTree.readoutLeaves, RForest.readoutLeaves] at hy
  | [t], hy => exact ⟨t, List.mem_singleton_self t, hy⟩
  | t :: u :: ts, hy =>
    simp only [RTree.collapse, RTree.readoutLeaves] at hy
    rw [RForest.readoutLeaves_ofTrees_flat] at hy
    obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.mp hy
    exact ⟨v, hv, hyv⟩

/-- **The trees that a tree contributes to an equality tensor have readout leaves of the tree.** -/
theorem RTree.readoutLeaves_spliceOne_mem (t : RTree) {u : RTree} (hu : u ∈ t.spliceOne)
    {y : ℕ × ℕ × ℕ × ℕ} (hy : y ∈ u.readoutLeaves) : y ∈ t.readoutLeaves := by
  cases t with
  | equality cs =>
    simp only [RTree.spliceOne] at hu
    simp only [RTree.readoutLeaves]
    rw [RForest.readoutLeaves_trees_flat]
    exact List.mem_flatMap.mpr ⟨u, hu, hy⟩
  | crossing _ _ _ _ => simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact hy
  | readout _ _ _ _ => simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact hy
  | corner _ => simp only [RTree.spliceOne, List.mem_singleton] at hu; subst hu; exact hy

/-- **A crossing over a tree in normal form keeps the readout depths below the program**: an absorbed crossing
raises the depth of the readout leaf by one and appends three nodes. -/
theorem RTree.crossOn_readoutDepths (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ)
    (h : ∀ y ∈ c.readoutLeaves, y.2.2.2 ≤ s.1.length) :
    ∀ y ∈ (RTree.crossOn key p inv c s).1.readoutLeaves,
      y.2.2.2 ≤ (RTree.crossOn key p inv c s).2.1.1.length := by
  match c, h with
  | .equality .nil, _ =>
    intro y hy
    simp [RTree.crossOn, RTree.readoutLeaves, RForest.readoutLeaves] at hy
  | .crossing k₂ p₂ inv₂ c₂, h =>
    intro y hy
    obtain ⟨more, hm⟩ := RTree.crossOn_grow key p inv (.crossing k₂ p₂ inv₂ c₂) s
    rw [hm, List.length_append]
    simp only [RTree.crossOn, RTree.readoutLeaves] at hy
    have := h y (by simpa only [RTree.readoutLeaves] using hy)
    omega
  | .readout kr k z d, h =>
    intro y hy
    simp only [RTree.crossOn, RTree.readoutLeaves, List.mem_singleton] at hy
    subst hy
    have := h (kr, k, z, d) (by simp [RTree.readoutLeaves])
    show d + 1 ≤ (s.1 ++ absorbNodes s.1 p z inv).length
    simp only at this
    rw [List.length_append]
    unfold absorbNodes
    split <;> simp only [List.length_cons, List.length_nil] <;> omega
  | .equality (.cons t rest), h =>
    intro y hy
    simp only [RTree.crossOn, RTree.readoutLeaves] at hy ⊢
    exact h y (by simpa only [RTree.readoutLeaves] using hy)
  | .corner cn, h =>
    intro y hy
    simp [RTree.crossOn, RTree.readoutLeaves] at hy

mutual
/-- **The normal form keeps the readout depths below the program** (proof of Lemma 14.23): when every readout leaf
of a tree has depth at most the length of the program, every readout leaf of its normal form has depth at most the
length of the program after it. -/
theorem RTree.norm_readoutDepths : ∀ (t : RTree) (σ : WordProgram × ℕ),
    (∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ σ.1.length) →
    ∀ y ∈ (t.norm σ).1.readoutLeaves, y.2.2.2 ≤ (t.norm σ).2.1.1.length
  | .equality cs, σ, h => by
    intro y hy
    simp only [RTree.norm] at hy ⊢
    obtain ⟨u, hu, hyu⟩ := RTree.readoutLeaves_collapse_mem _ hy
    exact RForest.norm_readoutDepths cs σ (by simpa only [RTree.readoutLeaves] using h) u hu y hyu
  | .crossing key p inv c, σ, h => by
    simp only [RTree.norm]
    exact RTree.crossOn_readoutDepths key p inv _ _
      (RTree.norm_readoutDepths c σ (by simpa only [RTree.readoutLeaves] using h))
  | .readout key k p d, σ, h => by
    simpa only [RTree.norm] using h
  | .corner c, σ, h => by
    simpa only [RTree.norm] using h

/-- **The normal form of a forest keeps the readout depths below the program.** -/
theorem RForest.norm_readoutDepths : ∀ (cs : RForest) (σ : WordProgram × ℕ),
    (∀ y ∈ cs.readoutLeaves, y.2.2.2 ≤ σ.1.length) →
    ∀ u ∈ (cs.norm σ).1, ∀ y ∈ u.readoutLeaves, y.2.2.2 ≤ (cs.norm σ).2.1.1.length
  | .nil, σ, _ => by
    intro u hu
    simp [RForest.norm] at hu
  | .cons t rest, σ, h => by
    intro u hu y hy
    have ht : ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ σ.1.length := fun y hy =>
      h y (by simp only [RForest.readoutLeaves]; exact List.mem_append_left _ hy)
    have hr : ∀ y ∈ rest.readoutLeaves, y.2.2.2 ≤ σ.1.length := fun y hy =>
      h y (by simp only [RForest.readoutLeaves]; exact List.mem_append_right _ hy)
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t σ
    obtain ⟨m₂, h₂⟩ := RForest.norm_grow rest (t.norm σ).2.1
    simp only [RForest.norm] at hu ⊢
    rcases List.mem_append.mp hu with hu | hu
    · have := RTree.norm_readoutDepths t σ ht y (RTree.readoutLeaves_spliceOne_mem _ hu hy)
      rw [h₂, List.length_append]
      omega
    · refine RForest.norm_readoutDepths rest (t.norm σ).2.1 (fun y hy => ?_) u hu y hy
      have := hr y hy
      rw [h₁, List.length_append]
      omega
end

end SymPlGH.Paper.Section14Record
