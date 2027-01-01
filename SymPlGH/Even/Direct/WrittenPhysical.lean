module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten

/-!
# The physical clause of a written state

See Section 14. Written data whose old ribbons, old nodes, fringe leaves and stems lie
on the faces of the live map give the physical material of a shape, with the fringe leaves as host items and no grafted
decoder (`WrittenData.physicalClause`). Every move that writes the live map reads the physical clause of its state
from the written data after the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The physical clause of a written state** (Section 14): written data whose old ribbons, old
nodes, fringe leaves and
stems lie on the faces of the live map give the physical material of a shape, with the fringe leaves as host items and
no grafted decoder. -/
theorem WrittenData.physicalClause {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} (W : WrittenData T M m.1 hostIn legs physical old root stem fringe)
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M.count ≠ 0 → ∀ e ∈ m.1.ribbonNames, (∃ a ∈ macroWord m.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M.darts ∧ M.black (ribbonFace e) = false) ∧
      (∀ v ∈ old, ∀ p ∈ v.2, ∀ p' ∈ v.2, M.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, M.SameFace (M.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M.SameFace (M.pair i) (ribbonFace link.1) ∧ M.SameFace (M.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M.blackDarts, ∀ link ∈ stem i, ∃ w ∈ M.darts, M.rot w = i ∧
        M.SameFace (M.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    ∃ (root' : ℕ → ℕ) (stem' : ℕ → List StripLink) (fringe' : ℕ → List FringeLeaf) (items : ℕ → List HostItem)
      (grafts : List GraftedDecoder) (ribbonFace : ℕ → ℕ),
      PhysicalData T M m hostIn legs [] physical old root' stem' fringe' items grafts ribbonFace := by
  obtain ⟨rf,f₁,f₂,f₃,f₄⟩ := faces
  refine ⟨root,stem,fringe,fun k => (fringe k).map HostItem.leaf,[],rf,
    { ends := W.ends
      copyLegs := W.copyLegs
      copy_rot := W.copy_rot
      leafItems := fun i _ => filterMap_leaf_map_leaf _
      paths := fun i hi => (hostPathI_map_leaf _ _ _).mpr (W.paths i hi)
      passClosed := by
        simp only [filterMap_opens_map_leaf,filterMap_closes_map_leaf,flatMap_fun_nil]; exact List.Perm.refl _
      passFaces := fun i _ j _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
      passWords := fun i _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
      roots := by simp
      phys := ?_
      graftWords := fun g hg => absurd hg List.not_mem_nil
      graftShores := fun _ _ g hg => absurd hg List.not_mem_nil
      graftLegs := by simp
      chains := W.chains
      leaves := W.leaves
      stemOld := W.stemOld
      stemYs := W.stemYs
      stemsApart := W.stemsApart
      leafOlds := W.leafOlds
      hostOutWord := W.hostOutWord
      faceDarts := f₁
      faceOld := f₂
      faceLeaves := f₃
      faceStems := f₄
      faceGrafts := fun _ _ g hg => absurd hg List.not_mem_nil }⟩
  simp only [filterMap_opens_map_leaf,flatMap_fun_nil,List.map_nil,List.append_nil]
  simpa using W.phys

end SymPlGH.Record.Direct
