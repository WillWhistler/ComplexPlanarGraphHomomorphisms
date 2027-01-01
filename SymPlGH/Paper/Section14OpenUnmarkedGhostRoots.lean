module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# Ghost roots

A ghost (a chain of strips over an empty COPY vertex) that is a whole root tree is not a ghost child, and
`dropGhosts` keeps it. `OState.wrapRoot` makes each such root tree the only child of a COPY vertex, which keeps the
contour, the words, the legs, the leaves and the value (`CTree.wrapGhost`); a following `dropGhosts` then removes it.
Wrapping keeps the invariant `UInv` and the value of the state (`uinv_wrapRoot`, `value_wrapRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A ghost root wrapped**: a tree that is a chain of at least one strip over an empty COPY vertex becomes the only
child of a COPY vertex (so that it is a ghost child, which `dropGhosts` removes); any other tree is kept. -/
def CTree.wrapGhost : CTree → CTree
  | .strip W a b c => if c.isGhost then .copy (.cons (.strip W a b c) .nil) else .strip W a b c
  | t => t

section WrapTree

variable {K : StrandKit} {letters : List ℕ}

theorem CTree.wrapGhost_cases (t : CTree) : t.wrapGhost = t ∨ t.wrapGhost = .copy (.cons t .nil) := by
  cases t with
  | strip W a b c =>
      by_cases h : c.isGhost = true
      · right; simp [CTree.wrapGhost, h]
      · left; simp [CTree.wrapGhost, h]
  | copy cs => left; rfl
  | decoder d a => left; rfl
  | leaf k => left; rfl

theorem CTree.items_wrapGhost (t : CTree) : t.wrapGhost.items = t.items := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.items, CForest.items]

theorem CTree.legs_wrapGhost (t : CTree) : t.wrapGhost.legs = t.legs := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.legs, CForest.legs]

theorem CTree.leaves_wrapGhost (t : CTree) : t.wrapGhost.leaves = t.leaves := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.leaves, CForest.leaves]

theorem CTree.word_wrapGhost (t : CTree) : t.wrapGhost.word K = t.word K := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.word, CForest.word]

theorem CTree.wf_wrapGhost (t : CTree) : t.wrapGhost.WF K letters ↔ t.WF K letters := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.WF, CForest.WF]

theorem CTree.decsIn_wrapGhost (dd : List ℕ) (t : CTree) : t.wrapGhost.DecsIn dd ↔ t.DecsIn dd := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.DecsIn, CForest.DecsIn]

theorem CTree.val_wrapGhost (t : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ) : t.wrapGhost.val K p κ ℓ = t.val K p κ ℓ := by
  rcases t.wrapGhost_cases with h | h <;> rw [h]
  simp [CTree.val, CForest.val]

end WrapTree

namespace OState

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The state with its ghost roots wrapped**, each the only child of a COPY vertex. -/
def wrapRoot (st : OState D) : OState D :=
  { st with verts := st.verts.map fun v => ⟨v.root, v.ds, v.tree.wrapGhost⟩ }

end OState

section WrapState

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

theorem mem_wrapRoot_verts {u : VRec D} (hu : u ∈ st.wrapRoot.verts) :
    ∃ v ∈ st.verts, u = ⟨v.root, v.ds, v.tree.wrapGhost⟩ := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact ⟨v, hv, rfl⟩

/-- **Wrapping the ghost roots keeps the invariant.** -/
theorem uinv_wrapRoot (hu : UInv Kt letters decs PM st) : UInv Kt letters decs PM st.wrapRoot := by
  have hrec : (st.wrapRoot.verts.map fun v => (v.root, v.ds)) = st.verts.map fun v => (v.root, v.ds) := by
    simp [OState.wrapRoot, List.map_map, Function.comp_def]
  have hleaves : (st.wrapRoot.verts.flatMap fun v => v.tree.leaves) = st.verts.flatMap fun v => v.tree.leaves := by
    simp [OState.wrapRoot, List.flatMap_map, CTree.leaves_wrapGhost]
  have hobj : st.wrapRoot.objLegs = st.objLegs := by
    simp [OState.objLegs, OState.wrapRoot, List.flatMap_map, CTree.legs_wrapGhost]
    rfl
  exact
    { records := by rw [hrec]; exact hu.records
      cname_inj := hu.cname_inj
      cname_mark := hu.cname_mark
      corners := hu.corners
      items := fun u hu' => by
        obtain ⟨v, hv, rfl⟩ := mem_wrapRoot_verts hu'
        rw [CTree.items_wrapGhost]
        exact hu.items v hv
      seg_legs := hu.seg_legs
      tree_ok := fun u hu' => by
        obtain ⟨v, hv, rfl⟩ := mem_wrapRoot_verts hu'
        obtain ⟨h₁, h₂, h₃⟩ := hu.tree_ok v hv
        refine ⟨(CTree.wf_wrapGhost _).2 h₁, ?_, (CTree.decsIn_wrapGhost _ _).2 h₃⟩
        rw [CTree.word_wrapGhost, CTree.legs_wrapGhost]
        exact h₂
      leaves_nodup := by rw [hleaves]; exact hu.leaves_nodup
      fringe_ok := hu.fringe_ok
      legs_nodup := hu.legs_nodup
      legs_obj := by rw [hobj]; exact hu.legs_obj
      region_mem := hu.region_mem
      pieces_face := hu.pieces_face
      outer_plane := hu.outer_plane
      sel := hu.sel
      supply := hu.supply }

/-- **Wrapping the ghost roots keeps the value.** -/
theorem value_wrapRoot (m₁ m₂ : ℕ) : st.wrapRoot.value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  have hv : ∀ κ ℓ : ℕ → ℕ, st.wrapRoot.frame.vertexProd Kt κ ℓ = st.frame.vertexProd Kt κ ℓ := by
    intro κ ℓ
    simp only [Frame.vertexProd, OState.frame, OState.wrapRoot, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, Deco.vertexVal, CTree.val_wrapGhost]
    rfl
  simp only [OState.value, Frame.value, Frame.integrand]
  congr 1
  funext κ
  congr 1
  funext ℓ
  rw [hv κ ℓ]
  rfl

theorem wrapRoot_pieces : st.wrapRoot.pieces = st.pieces := rfl

end WrapState

end SymPlGH.Decision.Even.Open
