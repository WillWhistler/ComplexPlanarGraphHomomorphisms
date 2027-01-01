module

public import SymPlGH.Even.Direct.Leaf.LeafNextChains

/-!
# The roots and shores of the decoders grafted at the leaf

Lemmas 14.9 and 14.22. After the black leaf petal with
grafts, the legs of the detached COPY node of the leaf are the new legs of the clearing of its stem, which are the old
legs of the leaf, the roots of the grafted decoders, read through that clearing: the legs of the detached COPY node are
the roots of the grafts (`tag2_graftRoots`). All grafts have the shore of the leaf, so the detached COPY node is a
single-shore root tree (`tag2_graftShores`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The legs of the detached COPY node of the leaf are the roots of its grafted decoders** (Lemma 14.9), when the
other legs of the leaf at the end of the sweep are distinct. -/
theorem tag2_graftRoots (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d))
    (nd : (petalLegsV M hostIn legs root stem fringe d b).Nodup) :
    (detachedPetal M hostIn legs root stem fringe d b).flatten.Perm
      ((graftsPetal M hostIn legs root stem fringe d b).map GraftedDecoder.root) := by
  have bare : ¬ ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) := fun h' => by
    obtain ⟨f,hf,ne⟩ := graft; exact ne (h' f hf)
  have hroots : (sweepGraftsV (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (sweepName b 1 2) (passIn (fringe d) (hostIn d) (hostName (M.name d)))).map
        GraftedDecoder.root = petalLegsV M hostIn legs root stem fringe d b := by
    unfold petalLegsV
    rw [sweepEnd2_others_grafts]
    simp [leafSide]
  have hdet : detachedPetal M hostIn legs root stem fringe d b =
      [(clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
        (petalLegsV M hostIn legs root stem fringe d b) 0).map (·.2.1)] := by
    unfold detachedPetal; exact ite_eq_right_iff.mpr fun h' => absurd h' bare
  have hl := revChain_legs (clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    (petalLegsV M hostIn legs root stem fringe d b) 0) (by rw [clearChain_fst]; exact nd)
  rw [clearChain_fst] at hl
  rw [hdet,List.flatten_singleton,hl]
  unfold graftsPetal
  rw [List.map_map,← hroots,List.map_map]
  rfl

/-- **The grafted decoders after the black leaf petal all have the shore of the leaf** (Section 42). -/
theorem tag2_graftShores (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) :
    ∀ legs' ∈ detachedPetal M hostIn legs root stem fringe d b, ∀ g ∈ graftsPetal M hostIn legs root stem fringe d b,
      ∀ g' ∈ graftsPetal M hostIn legs root stem fringe d b, g.root ∈ legs' → g'.root ∈ legs' →
      g.shore = g'.shore := by
  intro legs' _ g hg g' hg' _ _
  unfold graftsPetal at hg hg'
  obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg
  obtain ⟨g₀',hg₀',rfl⟩ := List.mem_map.mp hg'
  show g₀.shore = g₀'.shore
  rw [sweepGraftsV_shore _ _ _ _ _ _ _ g₀ hg₀,sweepGraftsV_shore _ _ _ _ _ _ _ g₀' hg₀']

end SymPlGH.Record.Direct
