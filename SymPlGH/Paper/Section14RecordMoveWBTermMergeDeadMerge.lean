module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadDenotes
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeWrapped

/-!
# The unshaded bigon: the state after the merge with a dead root (Theorem 14.10)

After the merge of the state with the dead roots of the other vertices wrapped, the cleaned state (marks stripped,
every ghost removed at once) has no ghost, the strip of `x` over an empty COPY vertex as its first record when `x`
is dead, and no other root that becomes a ghost strip (`merge_dead_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem fringeClean_noGhost : ∀ fs : List (Bool × CTree), (fringeClean fs).any fringeHasGhost = false
  | [] => rfl
  | f :: fs => by
      unfold fringeClean
      split
      · exact fringeClean_noGhost fs
      · rename_i h
        simp only [List.any_cons, fringeHasGhost, Bool.or_eq_false_iff]
        exact ⟨⟨by simpa using h, CTree.hasGhost_gclean _⟩, fringeClean_noGhost fs⟩

/-- **The state with every ghost removed at once has no ghost.** -/
theorem noGhost_canonU {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit) (t : OState D) :
    NoGhost (t.canonU Kt) := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact CTree.hasGhost_gclean _
  · show (if e ∈ t.blacks.flatten then fringeClean (t.fringes e) else t.fringes e).any fringeHasGhost = false
    rw [if_pos (show e ∈ t.blacks.flatten from he)]
    exact fringeClean_noGhost _

theorem CTree.wrapGhost_gclean_of {t : CTree} (h : t.ghostStripRoot = false) : t.gclean.wrapGhost = t.gclean := by
  cases t with
  | strip W a b c =>
      have hc : c.gclean.isGhost = false := h
      simp [CTree.gclean, CTree.wrapGhost, hc]
  | copy cs => rfl
  | decoder _ _ => rfl
  | leaf _ => rfl

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section State

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The cleaned state after the merge of the wrapped state**: the record of `x` first, its tree the root strip over
the cleaned rest, and no other root becoming a ghost strip. -/
theorem merge_wrapped_state :
    ∃ (x : VRec (move.cut st.C).Dart) (post : List (VRec (move.cut st.C).Dart)),
      (((st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move).strip.canonU Kt).verts = [] ++ x :: post ∧
      (move.cut st.C).flag x.root = st.mgKz pl ∧
      x.tree = .strip pl.W pl.a pl.b (CTree.copy pl.Tr).stripMarks.gclean ∧
      ∀ u ∈ [] ++ post, u.tree.wrapGhost = u.tree := by
  set Z := (st.wrapIf deadStrip).mgNext (pl := pl.wrapV deadStrip) Kt move with hZ
  have dat' := dat.wrapIf deadStrip (by
      show deadStrip (CTree.strip pl.W pl.a pl.b (.copy (.cons (SymPlGH.Decision.Even.Open.stackOn pl.ps
        (.leaf (st.cname (st.mgKz pl)))) pl.Tr))) = false
      rw [stackOn_open]
      obtain ⟨hk₁, hk₂⟩ := inv.cname_mark _ (dat.black_kz inv)
      obtain ⟨hg, hng⟩ := gclean_stackOn_leaf (st.cname (st.mgKz pl)) pl.ps
      have e₁ := stripMarks_stackOn_leaf_of_ne hk₁ hk₂ pl.ps
      unfold deadStrip
      show (CTree.copy (CForest.cons (stackOn pl.ps (.leaf (st.cname (st.mgKz pl)))) pl.Tr)).stripMarks.gclean.isGhost
        = false
      simp only [CTree.stripMarks, CTree.substAt, CForest.substAt] at e₁ ⊢
      rw [e₁]
      simp [CTree.gclean, CForest.gclean, hg, hng, CTree.isGhost])
    (deadStrip_copy _)
  have inv' := StateInv.wrapIf deadStrip inv
  set toD : VRec (move.cut st.C).Dart → VRec D := fun v => ⟨(move.cut st.C).flag v.root, v.ds.map
    (move.cut st.C).flag, v.tree⟩ with htoD
  have hX : Z.verts.map toD = ⟨st.mgKz pl, pl.dsX, .strip pl.W pl.a pl.b (.copy pl.Tr)⟩ ::
      ⟨st.mgKb pl, pl.dsY, .copy pl.Ty⟩ :: pl.restV.map (VRec.wrapIf deadStrip) :=
    dat'.frameD_verts inv' move (Kt := Kt)
  obtain ⟨x₀, rest, hZv₁, hx₀, hrest⟩ := List.map_eq_cons_iff.mp hX
  obtain ⟨y₀, R₀, hrv, hy₀, hR₀⟩ := List.map_eq_cons_iff.mp hrest
  have hZv : Z.verts = x₀ :: y₀ :: R₀ := by rw [hZv₁, hrv]
  refine ⟨cleanV x₀, (y₀ :: R₀).map cleanV, ?_, ?_, ?_, ?_⟩
  · rw [canonU_strip_verts, hZv]; rfl
  · show (move.cut st.C).flag x₀.root = _
    exact congrArg VRec.root hx₀
  · have ht := congrArg VRec.tree hx₀
    change x₀.tree = _ at ht
    show x₀.tree.stripMarks.gclean = _
    rw [ht]; rfl
  · intro u hu
    simp only [List.nil_append, List.map_cons] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · have ht := congrArg VRec.tree hy₀
      change y₀.tree = _ at ht
      show y₀.tree.stripMarks.gclean.wrapGhost = y₀.tree.stripMarks.gclean
      rw [ht]; rfl
    · obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
      have hm : toD u₀ ∈ pl.restV.map (VRec.wrapIf deadStrip) := by rw [← hR₀]; exact List.mem_map_of_mem hu₀
      obtain ⟨w, -, hw⟩ := List.mem_map.mp hm
      have ht := (congrArg VRec.tree hw).symm
      change u₀.tree = w.tree.wrapIf deadStrip at ht
      show u₀.tree.stripMarks.gclean.wrapGhost = u₀.tree.stripMarks.gclean
      rw [ht]
      by_cases hd : deadStrip w.tree = true
      · simp only [CTree.wrapIf, hd, if_true]; rfl
      · have hd' : deadStrip w.tree = false := by simpa using hd
        rw [CTree.wrapIf_of_not hd']
        exact CTree.wrapGhost_gclean_of hd'

end State

end SymPlGH.Paper.Section14Record
