module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeFringes

/-!
# The unshaded bigon on records: the ghosts after the merge (Theorem 14.10)

The merge removes no ghost and makes none: the ghosts of the state after the merge, marks stripped, are those of the
state before it (`merge_ghostList`). The chain of the deleted `P` and the corner of the deleted `Q` hold no ghost, and
the two edges of the disk carry no fringes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

theorem ghosts_stackOn_leaf (k : ℕ) (ps : StripStack) : (stackOn ps (.leaf k)).ghosts = [] := by
  induction ps with
  | nil => rfl
  | cons x ps ih => obtain ⟨W, a, b⟩ := x; simpa [stackOn, CTree.ghosts] using ih

/-- **The ghosts of the state after the merge**, marks stripped, are those before it. -/
theorem merge_ghostList {st : OState D} {pl : MergePlan D} (inv : StateInv Kt letters decs PM st)
    (dat : MergeData st pl) (move : BigonAt st.S st.OuterP pl.d) :
    (st.mgNext Kt move).strip.ghostList = st.strip.ghostList := by
  set flag := (move.cut st.C).flag
  have hX := dat.frameD_verts inv move (Kt := Kt)
  have hB := dat.frameD_blacks inv move (Kt := Kt)
  obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
  obtain ⟨hb₁, hb₂⟩ := inv.cname_mark _ (dat.black_kb inv)
  have hA := stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps
  have hA' : (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))).stripMarks.ghosts = [] := by
    rw [hA]; exact ghosts_stackOn_leaf _ _
  have hAg := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
  have hL := stripMarks_stackOn_leaf_of_ne hb₁ hb₂ []
  have hLg := gclean_stackOn_leaf (st.cname (st.mgKb pl)) []
  unfold OState.ghostList
  congr 1
  · -- the trees
    have es : ∀ (t : OState D) , t.strip.verts.flatMap (fun v => v.tree.ghosts) =
        t.verts.flatMap (fun v => v.tree.stripMarks.ghosts) := fun t => by
      show (t.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap _ = _
      rw [List.flatMap_map]
    have es' : ∀ {E : Type} [Fintype E] [DecidableEq E] (t : OState E),
        t.strip.verts.flatMap (fun v => v.tree.ghosts) = t.verts.flatMap (fun v => v.tree.stripMarks.ghosts) :=
      fun t => by
        show (t.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec _)).flatMap _ = _
        rw [List.flatMap_map]
    rw [es' (st.mgNext Kt move), es st]
    have e₁ : (st.mgNext Kt move).verts.flatMap (fun v => v.tree.stripMarks.ghosts) =
        ((st.mgNext Kt move).verts.map fun v => (⟨flag v.root, v.ds.map flag, v.tree⟩ : VRec D)).flatMap
          (fun v => v.tree.stripMarks.ghosts) := by
      rw [List.flatMap_map]
    rw [e₁]
    have hX' : ((st.mgNext Kt move).verts.map fun v => (⟨flag v.root, v.ds.map flag, v.tree⟩ : VRec D)) =
        ⟨st.mgKz pl, pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ :: ⟨st.mgKb pl, pl.dsY, .copy pl.Ty⟩ :: pl.restV :=
      hX
    rw [hX', dat.verts]
    simp only [List.flatMap_cons, OState.mgX, OState.mgY]
    congr 1
    · simp only [CTree.stripMarks, CTree.substAt, CForest.substAt, CTree.ghosts, CForest.ghosts]
      have e₀ := hA
      simp only [CTree.stripMarks] at e₀
      rw [stackOn_open, e₀, ghosts_stackOn_leaf, hAg.1, hAg.2]
      simp
    · congr 1
      simp [CTree.stripMarks, CTree.substAt, CForest.substAt, CTree.ghosts, CForest.ghosts, hb₁, hb₂, CTree.gclean,
        CTree.isGhost]
  · -- the fringes
    show (st.mgNext Kt move).blacks.flatten.flatMap (fun y => fringeGhosts (st.fringes (flag y))) =
      st.blacks.flatten.flatMap fun x => fringeGhosts (st.fringes x)
    have e₁ : (st.mgNext Kt move).blacks.flatten.flatMap (fun y => fringeGhosts (st.fringes (flag y))) =
        ((st.mgNext Kt move).blacks.map (·.map flag)).flatten.flatMap fun x => fringeGhosts (st.fringes x) := by
      rw [← List.map_flatten, List.flatMap_map]
    have hB' : (st.mgNext Kt move).blacks.map (·.map flag) = (pl.Fx ++ pl.Fy) :: pl.restB := hB
    rw [e₁, hB', dat.blacks]
    simp only [List.flatten_cons, List.flatMap_append, List.flatMap_cons, dat.fringe₁, dat.fringe₂, fringeGhosts,
      List.nil_append, List.append_assoc]

end SymPlGH.Paper.Section14Record
