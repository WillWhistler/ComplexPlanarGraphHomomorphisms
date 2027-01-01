module

public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordMoveWLPMembers
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvItems
public import SymPlGH.Paper.Section14RecordMoveM2InvRotStage
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf

/-!
# The nodes of the move for one term at an unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

The move for one term at the unshaded doubled leaf at `d` with the emission of the kit (`leafEmission`) writes its
program and its expressions after those of the aligned form of the bigon (`Record.leafAligned`), of the emission
(`emitStep`) and of the last rotation of the emitted vector (`Record.leafRun`), each of which only appends
(`leafAligned_wlpExt`, `emitStep_wlpExt`, `leafRun_wlpExt`, `wlpStep_wlpExt_leafRun`). A rotation of a form by a
nonempty list of items writes the rotation of its node by the letters of the items (`wlpRotStep_rotate`). The faces
of the bigon and of the face beyond are found by their darts (`faceWith_eq_getD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists -/

theorem findIdx_lt_of_mem {α : Type} {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l) (hp : p x = true) :
    l.findIdx p < l.length := List.findIdx_lt_length_of_exists ⟨x, hx, hp⟩

theorem getD_findIdx_eq_find? {α : Type} (p : α → Bool) (a : α) : ∀ l : List α, (∃ x ∈ l, p x = true) →
    l.getD (l.findIdx p) a = (l.find? p).getD a
  | [], ⟨_, hx, _⟩ => absurd hx (List.not_mem_nil)
  | y :: l, ⟨x, hx, hp⟩ => by
    by_cases hy : p y = true
    · simp [List.findIdx_cons, List.find?_cons, hy]
    · have hy' : p y = false := by simpa using hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hp hy
      · simp only [List.findIdx_cons, hy', cond_false, List.find?_cons, List.getD_cons_succ]
        exact getD_findIdx_eq_find? p a l ⟨x, hx, hp⟩

/-- **The face of a record with a dart** is the face at the index of the first face with the dart. -/
theorem faceWith_eq_getD (r : Record) (i : ℕ) (h : ∃ f ∈ r.faces, i ∈ f.1) :
    r.faceWith i = r.faces.getD (r.faces.findIdx fun f => decide (i ∈ f.1)) ([], [], 0) := by
  obtain ⟨f, hf, hi⟩ := h
  exact (getD_findIdx_eq_find? _ _ r.faces ⟨f, hf, by simpa using hi⟩).symm

theorem faceWith_idx_lt (r : Record) (i : ℕ) (h : ∃ f ∈ r.faces, i ∈ f.1) :
    (r.faces.findIdx fun f => decide (i ∈ f.1)) < r.faces.length := by
  obtain ⟨f, hf, hi⟩ := h
  exact findIdx_lt_of_mem hf (by simpa using hi)

theorem getElem?_of_append {α : Type} {l l' m : List α} (h : l' = l ++ m) {i : ℕ} (hi : i < l.length) :
    l'[i]? = l[i]? := by
  rw [h, List.getElem?_append_left hi]

/-! ## Extensions -/

section Ext

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem WlpExt.refl' (s : Record) : WlpExt s s := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem emitStep_wlpExt (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    WlpExt s (emitStep ops cT side s f).1 := by
  unfold emitStep
  split
  · exact WlpExt.refl' s
  · exact ⟨⟨_, Record.pushExprs_program' _ _⟩, ⟨_, Record.pushExprs_exprs _ _⟩⟩

theorem leafAligned_wlpExt (r : Record) (d : ℕ) : WlpExt r (r.leafAligned ops d).1 :=
  wlpRotStep_ext ops r _ _

theorem leafRun_wlpExt (cT : ℕ → ℕ) (r : Record) (d : ℕ) :
    WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 (r.leafRun ops cT d).1 :=
  wlpRotStep_ext ops _ _ _

theorem leafRun_wlpExt_r (cT : ℕ → ℕ) (r : Record) (d : ℕ) : WlpExt r (r.leafRun ops cT d).1 :=
  ((leafAligned_wlpExt ops r d).trans (emitStep_wlpExt ops cT _ _ _)).trans (leafRun_wlpExt ops cT r d)

/-- The record with the program and the expressions of the emission of the kit written after those of `r` has the
program and the expressions of the run of the emission. -/
theorem leafEmission_s₀ (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) :
    r.program ++ (leafEmission ops cT dT).prog r d = (r.leafRun ops cT d).1.program ∧
      r.exprs ++ (leafEmission ops cT dT).exprs r d = (r.leafRun ops cT d).1.exprs := by
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := leafRun_wlpExt_r ops cT r d
  refine ⟨?_, ?_⟩
  · show r.program ++ (r.leafRun ops cT d).1.program.drop r.program.length = _
    rw [hmp, List.drop_left]
  · show r.exprs ++ (r.leafRun ops cT d).1.exprs.drop r.exprs.length = _
    rw [hme, List.drop_left]

/-- **The move for one term only appends**, after the program and the expressions of the run of the emission. -/
theorem wlpStep_wlpExt_leafRun (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r R : Record} {d : ℕ}
    (h : wlpStep ops (leafEmission ops cT dT) r d = some R) : WlpExt (r.leafRun ops cT d).1 R := by
  obtain ⟨hp, he⟩ := leafEmission_s₀ ops cT dT r d
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpContent_ext ops (leafEmission ops cT dT) r d U
      ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++
        readoutItems (((leafEmission ops cT dT).readout r d).map fun x => (r.freshKey, x.1, x.2)))
    refine ⟨⟨mp, ?_⟩, ⟨me, ?_⟩⟩
    · show (wlpContent ops (leafEmission ops cT dT) r d U _).1.program = _
      rw [hmp, ← hp]
    · show (wlpContent ops (leafEmission ops cT dT) r d U _).1.exprs = _
      rw [hme, ← he]

/-- The record after the move and its stretches dropped extends the run of the emission. -/
theorem wlpStepDead_wlpExt_leafRun (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : (wlpStep ops (leafEmission ops cT dT) r d).map (wlpDead r d) = some r') :
    WlpExt (r.leafRun ops cT d).1 r' := by
  rcases hR : wlpStep ops (leafEmission ops cT dT) r d with _ | R
  · rw [hR] at h; exact absurd h (by simp)
  · rw [hR, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpStep_wlpExt_leafRun ops cT dT hR
    exact ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩

/-- **The move for one term only appends**, after the program and the expressions of the rotation of the old content
of the face beyond. -/
theorem wlpStep_wlpExt_pre (lk : LeafEmission) {r R : Record} {d : ℕ} (h : wlpStep ops lk r d = some R) :
    WlpExt (wlpRotStep ops { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
      ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
        ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) ((r.wlpPre d).map r.wlpItemPair)).1 R := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    unfold wlpContent
    exact ((wlpJuxtStep_ext ops _ _ _).trans (wlpCloseStep_ext _ _ _ _)).trans (wlpRotStep_ext ops _ _ _)

theorem wlpStepDead_wlpExt_pre (lk : LeafEmission) {r r' : Record} {d : ℕ}
    (h : (wlpStep ops lk r d).map (wlpDead r d) = some r') :
    WlpExt (wlpRotStep ops { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
      ((r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
        ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩) ((r.wlpPre d).map r.wlpItemPair)).1 r' := by
  rcases hR : wlpStep ops lk r d with _ | R
  · rw [hR] at h; exact absurd h (by simp)
  · rw [hR, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpStep_wlpExt_pre ops lk hR
    exact ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩

/-! ## The rotation of a form -/

/-- **A rotation of a form by a nonempty list of items** writes, at the place of its new node, the rotation of the
node of the form by the letters of the items. -/
theorem wlpRotStep_rotate (s : Record) (fm : BVForm) (x : ℕ × Bool) (l : List (ℕ × Bool)) :
    (wlpRotStep ops s fm (x :: l)).2.node = s.exprs.length + 4 ∧
      (wlpRotStep ops s fm (x :: l)).1.exprs[s.exprs.length + 4]? =
        some (.rotate fm.node (itemsString s.program (x :: l)).length) := by
  refine ⟨rfl, ?_⟩
  show (Record.pushExprs _ _).exprs[_]? = _
  rw [Record.pushExprs_exprs]
  simp [rotateNodes]

end Ext

end SymPlGH.Paper.Section14Record
