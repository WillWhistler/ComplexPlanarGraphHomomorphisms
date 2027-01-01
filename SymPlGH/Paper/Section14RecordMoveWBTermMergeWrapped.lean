module

public import SymPlGH.Paper.Section14OpenUnmarkedWrapIf
public import SymPlGH.Decision.Even.Open.StateWBMerge

/-!
# The unshaded bigon: the merge with the dead roots of the other vertices wrapped (Theorem 14.10)

When the roots of the vertices other than `x` and `y` that become ghost strips are wrapped (`OState.wrapIf`), the data
of the merge stay the data of the merge, with these roots wrapped (`MergeData.wrapIf`), and the merge commutes with
the wrapping (`mgNext_wrapIf`): wrapping the state after the merge of the wrapped state is wrapping the state after the
merge.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type}

/-- The record with its root wrapped when `p` holds. -/
def VRec.wrapIf (p : CTree → Bool) (v : VRec D) : VRec D := ⟨v.root, v.ds, v.tree.wrapIf p⟩

/-- **The plan with the roots of the other vertices wrapped.** -/
def MergePlan.wrapV (p : CTree → Bool) (pl : MergePlan D) : MergePlan D :=
  { pl with restV := pl.restV.map (VRec.wrapIf p) }

/-- The roots that become ghost strips once the marks are stripped. -/
def deadStrip (t : CTree) : Bool := t.stripMarks.ghostStripRoot

theorem CTree.wrapIf_of_not {p : CTree → Bool} {t : CTree} (h : p t = false) : t.wrapIf p = t := by
  simp [CTree.wrapIf, h]

theorem deadStrip_copy (cs : CForest) : deadStrip (.copy cs) = false := by
  unfold deadStrip CTree.stripMarks
  simp only [CTree.substAt, CTree.ghostStripRoot]

theorem CTree.wrapIf_wrapIf_dead (t : CTree) :
    (t.wrapIf deadStrip).wrapIf deadStrip = t.wrapIf deadStrip := by
  by_cases hd : deadStrip t = true
  · have h : t.wrapIf deadStrip = .copy (.cons t .nil) := by simp [CTree.wrapIf, hd]
    rw [h, CTree.wrapIf_of_not (deadStrip_copy _)]
  · have hd' : deadStrip t = false := by simpa using hd
    rw [CTree.wrapIf_of_not hd', CTree.wrapIf_of_not hd']

theorem VRec.wrapIf_wrapIf_dead (v : VRec D) :
    (v.wrapIf deadStrip).wrapIf deadStrip = v.wrapIf deadStrip := by
  simp only [VRec.wrapIf, CTree.wrapIf_wrapIf_dead]

theorem VRec.pullTo_wrapIf {E : Type} (f : E ↪ D) (p : CTree → Bool) (v : VRec D) :
    (v.wrapIf p).pullTo f = (v.pullTo f).map (VRec.wrapIf p) := by
  unfold VRec.pullTo VRec.wrapIf
  cases pullList f (v.root :: v.ds) with
  | nil => rfl
  | cons r rest => rfl

theorem filterMap_pullTo_wrapIf {E : Type} (f : E ↪ D) (p : CTree → Bool) (l : List (VRec D)) :
    (l.map (VRec.wrapIf p)).filterMap (VRec.pullTo f) = (l.filterMap (VRec.pullTo f)).map (VRec.wrapIf p) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
      rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, VRec.pullTo_wrapIf, ih]
      cases v.pullTo f <;> rfl

variable [Fintype D] [DecidableEq D]

theorem wrapIf_eq (p : CTree → Bool) (st : OState D) :
    st.wrapIf p = { st with verts := st.verts.map (VRec.wrapIf p) } := rfl

theorem wrapIf_with {E : Type} [Fintype E] [DecidableEq E] (p : CTree → Bool) (Y : OState E) (L : List (VRec E)) :
    ({ Y with verts := L } : OState E).wrapIf p = { Y with verts := L.map (VRec.wrapIf p) } := rfl

theorem wrapIf_verts_eq (p : CTree → Bool) (st : OState D) :
    (st.wrapIf p).verts = st.verts.map (VRec.wrapIf p) := rfl


section Merge

variable {st : OState D} {pl : MergePlan D}

/-- **The data of the merge, with the roots of the other vertices wrapped.** -/
theorem MergeData.wrapIf (p : CTree → Bool) (dat : MergeData st pl) (hx : p (st.mgX pl).tree = false)
    (hy : p (st.mgY pl).tree = false) : MergeData (st.wrapIf p) (pl.wrapV p) where
  verts := by
    rw [wrapIf_verts_eq, dat.verts, List.map_cons, List.map_cons]
    have ex : (st.mgX pl).wrapIf p = (st.wrapIf p).mgX (pl.wrapV p) := by
      show (⟨_, _, (st.mgX pl).tree.wrapIf p⟩ : VRec D) = _
      rw [CTree.wrapIf_of_not hx]; rfl
    have ey : (st.mgY pl).wrapIf p = (st.wrapIf p).mgY (pl.wrapV p) := by
      show (⟨_, _, (st.mgY pl).tree.wrapIf p⟩ : VRec D) = _
      rw [CTree.wrapIf_of_not hy]; rfl
    rw [ex, ey]; rfl
  blacks := dat.blacks
  whites := dat.whites
  fringe₁ := dat.fringe₁
  fringe₂ := dat.fringe₂
  shoreX := dat.shoreX

theorem mgX_tree_dead (st : OState D) (pl : MergePlan D) :
    deadStrip (st.mgY pl).tree = false := deadStrip_copy _

variable (Kt : OpenKit) (move : BigonAt st.S st.OuterP pl.d)

/-- **The merge of the wrapped state** is the merge, with the records of the other vertices wrapped. -/
theorem mgNext_wrapIf_verts (p : CTree → Bool) :
    ((st.wrapIf p).mgNext (pl := pl.wrapV p) Kt move) =
      { st.mgNext Kt move with
        verts := ((st.mgX' pl :: st.mgY' pl :: pl.restV.map (VRec.wrapIf p)).filterMap
          (VRec.pullTo (move.cut st.C).flag)) } := rfl

/-- **Wrapping commutes with the merge**: the merge, wrapped, is the merge of the wrapped state, wrapped. -/
theorem mgNext_wrapIf :
    ((st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move).wrapIf deadStrip =
      (st.mgNext Kt move).wrapIf deadStrip := by
  rw [mgNext_wrapIf_verts]
  refine (wrapIf_with deadStrip (st.mgNext Kt move) _).trans ?_
  refine Eq.trans ?_ (wrapIf_eq deadStrip (st.mgNext Kt move)).symm
  congr 1
  show ((st.mgX' pl :: st.mgY' pl :: pl.restV.map (VRec.wrapIf deadStrip)).filterMap _).map (VRec.wrapIf deadStrip) =
    ((st.mgX' pl :: st.mgY' pl :: pl.restV).filterMap _).map (VRec.wrapIf deadStrip)
  refine (filterMap_pullTo_wrapIf _ _ _).symm.trans (Eq.trans ?_ (filterMap_pullTo_wrapIf _ _ _))
  congr 1
  simp only [List.map_cons, List.map_map, Function.comp_def, VRec.wrapIf_wrapIf_dead]

/-- **The merge of the wrapped state is wrapped** when the record of `x` after the merge does not become a ghost
strip. -/
theorem mgNext_wrapIf_live (hx : deadStrip (st.mgX' pl).tree = false) :
    ((st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move).wrapIf deadStrip =
      (st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move := by
  rw [mgNext_wrapIf_verts]
  refine (wrapIf_with deadStrip (st.mgNext Kt move) _).trans ?_
  congr 1
  show ((st.mgX' pl :: st.mgY' pl :: pl.restV.map (VRec.wrapIf deadStrip)).filterMap _).map (VRec.wrapIf deadStrip) =
    ((st.mgX' pl :: st.mgY' pl :: pl.restV.map (VRec.wrapIf deadStrip)).filterMap _)
  refine (filterMap_pullTo_wrapIf _ _ _).symm.trans ?_
  congr 1
  have ex : (st.mgX' pl).wrapIf deadStrip = st.mgX' pl := by
    show (⟨_, _, (st.mgX' pl).tree.wrapIf deadStrip⟩ : VRec D) = _
    rw [CTree.wrapIf_of_not hx]
  have ey : (st.mgY' pl).wrapIf deadStrip = st.mgY' pl := by
    show (⟨_, _, (st.mgY' pl).tree.wrapIf deadStrip⟩ : VRec D) = _
    rw [CTree.wrapIf_of_not (show deadStrip (st.mgY' pl).tree = false from deadStrip_copy _)]
  simp only [List.map_cons, List.map_map, Function.comp_def, VRec.wrapIf_wrapIf_dead, ex, ey]

end Merge

end SymPlGH.Decision.Even.Open
