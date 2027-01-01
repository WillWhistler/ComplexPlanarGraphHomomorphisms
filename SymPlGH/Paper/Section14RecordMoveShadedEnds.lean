module

public import SymPlGH.Paper.Section14RecordMoveShadedTrees
public import SymPlGH.Paper.Section14RecordMoveM2DenotesRest
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape

/-!
# The ends of a shaded bigon in the normal form of the lift (Lemma 14.9, proof of Lemma 14.23)

A record of the normal form of the lift for a black bigon is an old record, lifted and re-rooted
(`mem_bbRerooted_verts`); its tree, with the marks made trivial, cleans like the old tree cleaned and re-rooted as
the record re-roots the matching vertex tree at the new root (`reroot_lift_strip_clean`, the tree `sbAx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **A record of the lift re-rooted for a black bigon is an old record, lifted and re-rooted.** -/
theorem mem_bbRerooted_verts {c e₀ : D} {w : VRec D} (hw : w ∈ ((st.liftAt c).bbRerooted e₀).verts) :
    ∃ v ∈ st.verts, w = (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).reroot st.cname
      (bbRoots st.S e₀ (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v)) := by
  obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv₁
  exact ⟨v, hv, rfl⟩

/-- **A lifted old record, re-rooted at a black corner, cleans like the old tree cleaned and re-rooted** as the
record re-roots a vertex tree rooted at the old root at the new root. -/
theorem reroot_lift_strip_clean (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {v : VRec D} (hv : v ∈ st.verts)
    (r'' : D) (t : RTree)
    (hbw : st.black ((if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).reroot st.cname
      r'').root = true) :
    ((if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).reroot st.cname r'').tree.stripMarks.clean =
      (sbAx r.graph v.tree ((e v.root).val, t)
        (e ((if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).reroot st.cname r'').root).val).clean := by
  set lv := (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) with hlv
  have hst := OState.stateInv_liftAt hu hp spot
  have hlvm : lv ∈ (st.liftAt c).verts := List.mem_map_of_mem hv
  have hlr : lv.root = v.root := by simp only [hlv]; split_ifs <;> rfl
  have hld : lv.ds = v.ds := by simp only [hlv]; split_ifs <;> rfl
  have hX := lift_strip_clean hu spot hv
  have hd' := hd
  obtain ⟨-, ⟨-, -, -, -, hN, -⟩, -⟩ := hd'
  by_cases h : r'' ∈ lv.ds
  · have hnd := hst.vert_nodup hlvm
    have hne : r'' ≠ v.root := fun h' => (List.nodup_cons.mp hnd).1 (hlr ▸ h' ▸ h)
    have hw : lv.reroot st.cname r'' = ⟨r'', lv.ds.drop (lv.ds.idxOf r'' + 1) ++ lv.root :: lv.ds.take (lv.ds.idxOf r''),
        lv.tree.rerootIn (st.cname r'') (.leaf (st.cname lv.root))⟩ := by
      unfold VRec.reroot; rw [if_pos h]
    rw [hw] at hbw ⊢
    have hbr : st.black r'' = true := hbw
    have hbv : st.black v.root = true := by rw [← hlr]; exact hst.root_black hlvm
    have hcr := hu.cname_mark r'' hbr
    have hcv := hu.cname_mark v.root hbv
    have hk : st.cname r'' ∈ lv.tree.leaves := by
      rw [CTree.leaves_eq_items, hst.items lv hlvm]
      refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname r''), List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h, ?_⟩, rfl⟩
      show Sum.inr (st.cname r'') ∈ (st.liftAt c).cornerItems r''
      unfold OState.cornerItems
      rw [if_pos (show (st.liftAt c).black r'' = true from hbr)]
      exact List.mem_singleton_self _
    have hne' : (e v.root).val ≠ (e r'').val := fun h' => hne (e.injective (Fin.ext h')).symm
    simp only [sbAx, if_neg hne', DartCode.sbCname]
    rw [← hN r'' hbr, ← hN v.root hbv, hlr]
    exact liftRoot_stripMarks_clean lv.tree v.tree _ _ hX hk (Ne.symm hcr.1) (Ne.symm hcr.2) hcv.1 hcv.2
  · rw [VRec.reroot_of_not_mem _ _ _ h, hlr]
    simp only [sbAx, if_true, CTree.clean_clean]
    exact hX

theorem pick_mem_of_ne_bb {α : Type} {vs : List α} {p : α → Bool} {d : α} (h : pick vs p d ≠ d) :
    pick vs p d ∈ vs := by
  unfold pick at h ⊢
  cases hf : vs.filter p with
  | nil => rw [hf] at h; exact absurd rfl h
  | cons x xs =>
    have : x ∈ vs.filter p := by rw [hf]; exact List.mem_cons_self
    simpa using (List.mem_filter.mp this).1

/-- **The record of `x` in the normal form of the lift for a black bigon**, when it lists a dart besides its root, is
a record of the lift re-rooted. -/
theorem bbVX_mem (st : OState D) (e₀ : D) (h : (st.bbVX e₀).ds ≠ []) : st.bbVX e₀ ∈ (st.bbRerooted e₀).verts :=
  pick_mem_of_ne_bb fun he => h (by unfold OState.bbVX; rw [he]; rfl)

/-- **The record of `y` in the normal form of the lift for a black bigon**, when it lists a dart besides its root, is
a record of the lift re-rooted. -/
theorem bbVY_mem (st : OState D) (e₀ : D) (h : (st.bbVY e₀).ds ≠ []) : st.bbVY e₀ ∈ (st.bbRerooted e₀).verts :=
  (List.mem_filter.mp (pick_mem_of_ne_bb fun he => h (by unfold OState.bbVY OState.bbVRest₁; rw [he]; rfl))).1

/-- **An end of a black bigon in the normal form of the lift, read on the record**: for a dart `z` of a re-rooted
record `w` with a black root, the entry of the vertex trees that the record finds at `z` is that of an old record
holding `z`, whose tree matches, and the tree of `w` with the marks made trivial cleans like the old tree cleaned and
re-rooted as the record re-roots the entry at the root of `w`. -/
theorem sb_end_data (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {e₀ z : D} {w : VRec D}
    (hw : w ∈ ((st.liftAt c).bbRerooted e₀).verts) (hz : z ∈ w.root :: w.ds) (hbw : st.black w.root = true) :
    r.vertexTrees.findIdx (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z))) < r.vertexTrees.length ∧
    ∃ v ∈ st.verts, z ∈ v.root :: v.ds ∧
      (e v.root).val = (r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))) (0, .equality .nil)).1 ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))) (0, .equality .nil)).2.toCTree r.program nm) ∧
      w.tree.stripMarks.clean = (sbAx r.graph v.tree (r.vertexTrees.getD (r.vertexTrees.findIdx
        (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))) (0, .equality .nil)) (e w.root).val).clean := by
  obtain ⟨v, hv, rfl⟩ := mem_bbRerooted_verts hw
  obtain ⟨hlt, v', hv', hz', hr', hM'⟩ := sb_findIdx_spec hd hu z
  have hzv : z ∈ v.root :: v.ds := by
    have h₁ := VRec.reroot_has st.cname
      (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v)
      (bbRoots st.S e₀ (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v)) z
    have h₂ : recordHas z (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v) = recordHas z v := by
      split_ifs <;> rfl
    have h₃ : recordHas z ((if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).reroot st.cname
        (bbRoots st.S e₀ (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v))) = true := by
      unfold recordHas; exact decide_eq_true hz
    rw [h₁, h₂] at h₃
    simpa [recordHas] using h₃
  have hvv := uinv_vert_unique hu hv' hv hz' hzv
  subst hvv
  refine ⟨hlt, v', hv', hz', hr', hM', ?_⟩
  rw [reroot_lift_strip_clean hd hu hp spot hv' _ (r.vertexTrees.getD (r.vertexTrees.findIdx
    (fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))) (0, .equality .nil)).2 hbw, hr']

end SymPlGH.Paper.Section14Record
