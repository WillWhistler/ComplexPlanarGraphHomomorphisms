module

public import SymPlGH.Geometry.ContourNoncrossing
public import SymPlGH.Geometry.ContourCaps

/-!
# The two words of a contour cycle: closed, noncrossing, with cap orders

See Section 17.

When right multiplication by an involution `σ` attains the maximal orbit count, every chord of
`σ` has both ends on one cycle of `c` (`sameCycle_of_orbitCount_eq`); a walk around a whole
cycle therefore contains the mate of each of its moved points (`wordClosed_walk`). For a
spanning forest of a planar map this applies to the off-tree pairing (the count of
`contour_counts`) and also to the tree pairing, since `c τ = ρ` and `#ρ = V = T/2 + C`
(`orbitCount_tree_eq`); so the tree word is noncrossing as well
(`chordWordNoncrossing_treeWord`). With the stack scan of `ContourCaps` both words get cap
orders (`isCapOrder_contourWord`, `isCapOrder_treeWord`).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation Equiv

section Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Chords of a maximal involution stay on one cycle.** -/
theorem sameCycle_of_orbitCount_eq (c σ : Perm α) (hσ : σ * σ = 1)
    (hcount : orbitCount (c * σ) = orbitCount c + σ.supportFinset.card / 2) {x : α} (hx : σ x ≠ x) :
    c.SameCycle x (σ x) := by
  by_contra hsep
  obtain ⟨hinv1, hdec1, hcard1, -⟩ := involution_peel hσ hx
  have hjoin := orbitCount_mul_swap_of_not_sameCycle hsep
  have hrest := orbitCount_mul_involution_le _ (c * swap x (σ x)) _ hinv1 rfl
  have hsplit : c * σ = (c * swap x (σ x)) * (swap x (σ x) * σ) := by
    conv_lhs => rw [hdec1]
    simp only [mul_assoc]
  rw [← hsplit] at hrest
  omega

end Perm

variable {M : MapCode} {hM : M.WellFormed} {f : Fin M.dartCount → Bool}
  {hf : ∀ a, f (M.pairing a) = f a}

/-- The tree pairing attains the maximal count: `c τ = ρ`, and `#ρ = T/2 + C = #c + T/2`. -/
theorem orbitCount_tree_eq (plane : M.IsPlanar)
    (connects : (treeMap M f).componentCount = M.componentCount)
    (acyclic : M.vertexCount = treeDartCount M f / 2 + M.componentCount) :
    orbitCount (contourPerm M hM f hf * flagPairing M hM f hf true) =
      orbitCount (contourPerm M hM f hf) + (flagPairing M hM f hf true).supportFinset.card / 2 := by
  have h1 := (contour_counts (hM := hM) (hf := hf) plane connects acyclic).1
  have hc : contourPerm M hM f hf * flagPairing M hM f hf true = M.rotationPermutation hM := by
    rw [contourPerm, mul_assoc, flagPairing_mul_self, mul_one]
  have hT : (flagPairing M hM f hf true).supportFinset.card = treeDartCount M f := by
    rw [flagPairing_support]; rfl
  rw [hc, hT, h1, ← vertexCount_eq_orbitCount M hM, acyclic]
  ring

include hM hf in
/-- The tree word is noncrossing. -/
theorem chordWordNoncrossing_treeWord (plane : M.IsPlanar)
    (connects : (treeMap M f).componentCount = M.componentCount)
    (acyclic : M.vertexCount = treeDartCount M f / 2 + M.componentCount)
    (a : Fin M.dartCount) (k : ℕ) (hnd : (contourWalk M f a k).Nodup) :
    ChordWordNoncrossing M.pairing (treeWord M f a k) := by
  have hinj : ∀ s t, s < k → t < k → (contourPerm M hM f hf ^ s) a =
      (contourPerm M hM f hf ^ t) a → s = t := by
    intro s t hs ht he
    rw [contourWalk_eq M hM f hf] at hnd
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 hs) (List.mem_range.2 ht) he
  have key := chordWordNoncrossing_of_orbitCount_eq _ _ (flagPairing_mul_self M hM f hf true)
    (orbitCount_tree_eq (hM := hM) (hf := hf) plane connects acyclic) a k hinj
  have hword : treeWord M f a k =
      ((List.range k).map fun t => (contourPerm M hM f hf ^ t) a).filter
        fun z => decide (flagPairing M hM f hf true z ≠ z) := by
    rw [treeWord, contourWalk_eq M hM f hf]
    refine List.filter_congr fun z _ => ?_
    simp only [flagPairing_apply]
    by_cases h : f z = true <;> simp [h, hM.2.2 z]
  rw [hword]
  intro x y hsub
  apply key x y
  have hx : f x = true := by
    have := (List.mem_filter.1 (hsub.subset (List.mem_cons_self ..))).2
    by_contra hx; simp [flagPairing_apply, hx] at this
  have hy : f y = true := by
    have := (List.mem_filter.1 (hsub.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
    by_contra hy; simp [flagPairing_apply, hy] at this
  simpa [flagPairing_apply, hx, hy] using hsub

end SymPlGH.Geometry
