module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSides
public import SymPlGH.Paper.Section14RecordMoveSizeLeafStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapIFacts
public import SymPlGH.Paper.Section14RecordMoveM2FacesMidRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTrees
public import SymPlGH.Paper.Section14RecordMoveWLPInvReading

/-!
# The faces after the move for one term at an unshaded doubled leaf (Lemma 14.11, proof of Lemma 14.23)

The move for one term at the unshaded doubled leaf at `d` drops the bigon, the one face with the dart `d`; the faces
after it are those of `r` without the bigon (`Record.wlpFaceMap`: the face `f` after the move is the face
`wlpFaceMap f` of `r`), with their darts renumbered, the face beyond the leg of `P_z` with new entries and a new
content, the others with their entries and contents (`wlpStep_faces_eq_merge`, `wlpStep_face_getD`). A list filtered by
dropping its one entry with a property is the list with that entry erased (`filterMap_eq_eraseIdx_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists -/

theorem filterMap_eq_eraseIdx_map {α β : Type} (P : α → Prop) [DecidablePred P] (h : α → β) :
    ∀ (l : List α) (i : ℕ), (∀ j (hj : j < l.length), P l[j] ↔ j = i) →
      l.filterMap (fun x => if P x then none else some (h x)) = (l.eraseIdx i).map h
  | [], _, _ => rfl
  | x :: l, i, hP => by
    cases i with
    | zero =>
      have hx : P x := (hP 0 (by simp)).mpr rfl
      have hl : ∀ y ∈ l, ¬ P y := by
        intro y hy hPy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have := (hP (j + 1) (by simp; omega)).mp (by simpa using hPy)
        omega
      simp only [List.filterMap_cons, hx, ite_true, List.eraseIdx_cons_zero]
      exact List.filterMap_eq_map_iff_forall_eq_some.mpr (fun y hy => by simp [hl y hy])
    | succ i =>
      have hx : ¬ P x := fun h' => by have := (hP 0 (by simp)).mp h'; omega
      simp only [List.filterMap_cons, hx, ite_false, List.eraseIdx_cons_succ, List.map_cons, List.cons.injEq,
        true_and]
      refine filterMap_eq_eraseIdx_map P h l i fun j hj => ?_
      have := hP (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega

theorem getElem_eraseIdx_shift {α : Type} (l : List α) (i j : ℕ) (hj : j < (l.eraseIdx i).length) :
    (l.eraseIdx i)[j] = l[if j < i then j else j + 1]'(by
      rw [List.length_eraseIdx] at hj; split <;> split at hj <;> omega) := by
  rw [List.getElem_eraseIdx]
  by_cases h : j < i <;> simp [h]

/-! ## The faces -/

namespace Record

variable (r : Record) (d : ℕ)

/-- **The face of `r` of the face `f` after the move**: the faces before the bigon keep their place, those after it
move down by one. -/
def wlpFaceMap (f : ℕ) : ℕ := if f < r.wlpBigonIdx d then f else f + 1

/-- **The face beyond after the move**: its index in `r` if it comes before the bigon, one less otherwise. -/
def wlpMergeIdx : ℕ := if r.wlpBeyondIdx d < r.wlpBigonIdx d then r.wlpBeyondIdx d else r.wlpBeyondIdx d - 1

end Record

variable {K : RecordKit} {letters : List ℕ}

/-- **The bigon is the one face with the dart `d`.** -/
theorem LeafFaces.bigon_iff {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    (hS : StageInv K letters r) : ∀ j (hj : j < r.faces.length), d ∈ (r.faces[j]).1 ↔ j = r.wlpBigonIdx d := by
  intro j hj
  constructor
  · intro hd
    by_contra hne
    have hb := hF.bigon_lt
    have hbd : d ∈ (r.faces[r.wlpBigonIdx d]'hb).1 := by
      have := hF.bigon_eq
      rw [List.getD_eq_getElem _ _ hb] at this
      rw [this]; exact hF.bigon.2
    exact hne (face_idx_unique hS.facesNodup.1 hj hb hd hbd)
  · rintro rfl
    have := hF.bigon_eq
    rw [List.getD_eq_getElem _ _ hj] at this
    rw [this]; exact hF.bigon.2

section Step

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {lk : LeafEmission}

namespace Record

variable (r : Record) (d : ℕ)

/-- **The face after the move of a face of `r` other than the bigon**: the darts renumbered; the face beyond with its
entries after the move (`Record.leafEntries`) and the content `c`. -/
def wlpFaceAfter (lk : LeafEmission) (U : Option (ℕ × ℕ × Bool)) (c : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    List ℕ × List (List RItem) × ℕ :=
  if r.graph.leafKi d ∈ f.1 then (f.1.map (r.graph.leafRank d), r.leafEntries lk d U f, c)
  else (f.1.map (r.graph.leafRank d), f.2.1, f.2.2)

end Record

/-- **The faces after the move**, written out. -/
theorem wlpStep_faces {r R : Record} {d : ℕ} (h : wlpStep ops lk r d = some R) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ}
    {th : RForest} (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    R.faces = r.faces.filterMap (fun f => if d ∈ f.1 then none else
      some (r.wlpFaceAfter d lk U (wlpContent ops lk r d U (r.leafNew lk d)).2.node f)) ∧
      R.program = (wlpContent ops lk r d U (r.leafNew lk d)).1.program ∧
      R.exprs = (wlpContent ops lk r d U (r.leafNew lk d)).1.exprs := by
  unfold wlpStep at h
  rw [hs] at h
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨?_, rfl, rfl⟩
  show List.filterMap _ r.faces = _
  congr 1
  funext f
  unfold Record.wlpFaceAfter Record.leafNew Record.leafEntries Record.leafReadout
  by_cases h1 : d ∈ f.1
  · simp [h1]
  · by_cases h2 : r.graph.leafKi d ∈ f.1 <;> simp [h1, h2, Record.leafNew, Record.leafReadout, List.append_assoc]

/-- **The faces after the move are those of `r` without the bigon**, each moved by `Record.wlpFaceAfter`. -/
theorem wlpStep_faces_eq_merge {r R : Record} {d : ℕ} (hS : StageInv K letters r) (h : wlpStep ops lk r d = some R)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    R.faces = (r.faces.eraseIdx (r.wlpBigonIdx d)).map
      (r.wlpFaceAfter d lk U (wlpContent ops lk r d U (r.leafNew lk d)).2.node) := by
  rw [(wlpStep_faces h hs).1]
  exact filterMap_eq_eraseIdx_map (fun f => d ∈ f.1) _ r.faces _ (hF.bigon_iff hS)

theorem wlpStep_faces_length {r R : Record} {d : ℕ} (hS : StageInv K letters r) (h : wlpStep ops lk r d = some R)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    R.faces.length + 1 = r.faces.length := by
  rw [wlpStep_faces_eq_merge hS h hs hF, List.length_map, List.length_eraseIdx]
  have := hF.bigon_lt
  split <;> omega

/-- **The face `f` after the move** is the face `wlpFaceMap f` of `r`, moved. -/
theorem wlpStep_face_getD {r R : Record} {d : ℕ} (hS : StageInv K letters r) (h : wlpStep ops lk r d = some R)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) {f : ℕ}
    (hf : f < R.faces.length) :
    R.faces.getD f ([], [], 0) = r.wlpFaceAfter d lk U (wlpContent ops lk r d U (r.leafNew lk d)).2.node
      (r.faces.getD (r.wlpFaceMap d f) ([], [], 0)) ∧ r.wlpFaceMap d f < r.faces.length := by
  have he := wlpStep_faces_eq_merge hS h hs hF
  have hl := wlpStep_faces_length hS h hs hF
  have hφ : r.wlpFaceMap d f < r.faces.length := by unfold Record.wlpFaceMap; split <;> omega
  refine ⟨?_, hφ⟩
  have hf' : f < (r.faces.eraseIdx (r.wlpBigonIdx d)).length := by
    rw [List.length_eraseIdx]; have := hF.bigon_lt; split <;> omega
  rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hφ]
  simp only [he, List.getElem_map]
  rw [getElem_eraseIdx_shift]
  rfl

end Step

section Track

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

namespace Record

variable (r : Record) (d : ℕ)

/-- The reading of the face beyond in the record with the emitted vector. -/
def wlpRunBeyondReading : List RItem := if r.wlpPre d = [] then r.wlpBeyondReading d else r.wlpPreReading d

/-- The content of the face beyond in the record with the emitted vector. -/
def wlpRunBeyondNode : ℕ :=
  if r.wlpPre d = [] then (r.faceWith (r.graph.leafKi d)).2.2 else r.wlpPreNode ops cT dT d

/-- The content of the bigon in the record with the emitted vector. -/
def wlpRunBigonNode : ℕ := if r.wlpMovedLen ops d = 0 then r.wlpEmitNode ops cT d else (r.leafRun ops cT d).2.node

end Record

theorem Record.rotWrap_getD_self {s : Record} {fi : ℕ} (R : List RItem) (c'' : ℕ) (h : fi < s.faces.length) :
    (s.rotWrap fi R c'').faces.getD fi ([], [], 0) = ((s.faces.getD fi ([], [], 0)).1, [R], c'') := by
  show (s.faces.set fi _).getD fi _ = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-- **The record with the emitted vector, face by face**: its program, expressions and trees, the faces other than
the bigon and the face beyond as in `r`, the bigon reading the string of the stretch, the readout and the near side
of `U` with the emitted vector, and the face beyond its rotated reading with the rotated old content. -/
theorem Record.wlpTrackRun_fields {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    (r.wlpTrackRun ops cT dT d F).program = F.program ∧ (r.wlpTrackRun ops cT dT d F).exprs = F.exprs ∧
      (r.wlpTrackRun ops cT dT d F).vertexTrees = r.vertexTrees.map (fun v =>
        if v.1 = r.graph.leafR₂ d then (v.1, hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) v.2) else v) ∧
      (r.wlpTrackRun ops cT dT d F).stretches = r.stretches ∧
      (r.wlpTrackRun ops cT dT d F).faces.length = r.faces.length ∧
      (∀ g, g ≠ r.wlpBigonIdx d → g ≠ r.wlpBeyondIdx d →
        (r.wlpTrackRun ops cT dT d F).faces.getD g ([], [], 0) = r.faces.getD g ([], [], 0)) ∧
      Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
        (if r.wlpMovedLen ops d = 0 then r.wlpEmitReading ops cT dT d else r.wlpRunReading ops cT dT d) ∧
      Record.faceContent (r.wlpTrackRun ops cT dT d F) (r.wlpBigonIdx d) = r.wlpRunBigonNode ops cT d ∧
      Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBeyondIdx d) ([], [], 0)) =
        r.wlpRunBeyondReading d ∧
      Record.faceContent (r.wlpTrackRun ops cT dT d F) (r.wlpBeyondIdx d) = r.wlpRunBeyondNode ops cT dT d := by
  have hne := hF.bigon_ne_beyond
  have hb := hF.bigon_lt
  have hy := hF.beyond_lt
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Record.wlpTrackAlign_fields ops r F d
  -- the record with the rotated face beyond
  have p6 : ∀ g, g ≠ r.wlpBeyondIdx d → (r.wlpTrackPre ops cT dT d F).faces.getD g ([], [], 0) =
      (r.wlpTrackAlign ops d F).faces.getD g ([], [], 0) := by
    intro g hg; unfold Record.wlpTrackPre; split
    · rfl
    · exact Record.rotWrap_getD_ne _ _ _ hg
  have p7 : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBeyondIdx d) ([], [], 0)) =
      r.wlpRunBeyondReading d ∧
      ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBeyondIdx d) ([], [], 0)).2.2 = r.wlpRunBeyondNode ops cT dT d := by
    unfold Record.wlpTrackPre Record.wlpRunBeyondReading Record.wlpRunBeyondNode
    by_cases hp : r.wlpPre d = []
    · simp only [hp, ite_true]
      rw [a6 _ (Ne.symm hne)]; unfold Record.wlpBeyondReading; rw [hF.beyond_eq]; exact ⟨rfl, rfl⟩
    · simp only [hp, ite_false]
      rw [Record.rotWrap_getD_self _ _ (by rw [a5]; exact hy), faceReading_single]; exact ⟨rfl, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  -- the record with the emitted vector before its last rotation
  have e5 : (r.wlpTrackEmit ops cT dT d F).faces.length = r.faces.length := by
    show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).length = _; rw [List.length_set, b5]
  have e6 : ∀ g, g ≠ r.wlpBigonIdx d → (r.wlpTrackEmit ops cT dT d F).faces.getD g ([], [], 0) =
      (r.wlpTrackPre ops cT dT d F).faces.getD g ([], [], 0) := by
    intro g hg
    show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD g _ = _
    simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (Ne.symm hg)]
  have e7 : (r.wlpTrackEmit ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0) =
      (((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).1, [r.wlpEmitReading ops cT dT d],
        r.wlpEmitNode ops cT d) := by
    show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD _ _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [b5]; exact hb)]; rfl
  -- the record with the emitted vector
  have r6 : ∀ g, g ≠ r.wlpBigonIdx d → (r.wlpTrackRun ops cT dT d F).faces.getD g ([], [], 0) =
      (r.wlpTrackEmit ops cT dT d F).faces.getD g ([], [], 0) := by
    intro g hg; unfold Record.wlpTrackRun; split
    · rfl
    · exact Record.rotWrap_getD_ne _ _ _ hg
  have r7 : Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      (if r.wlpMovedLen ops d = 0 then r.wlpEmitReading ops cT dT d else r.wlpRunReading ops cT dT d) ∧
      ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).2.2 = r.wlpRunBigonNode ops cT d := by
    unfold Record.wlpTrackRun Record.wlpRunBigonNode
    by_cases hm : r.wlpMovedLen ops d = 0
    · simp only [hm, ite_true]
      rw [e7, faceReading_single]; exact ⟨rfl, rfl⟩
    · simp only [hm, ite_false]
      rw [Record.rotWrap_getD_self _ _ (by rw [e5]; exact hb), faceReading_single]; exact ⟨rfl, rfl⟩
  have rf : (r.wlpTrackRun ops cT dT d F).program = F.program ∧ (r.wlpTrackRun ops cT dT d F).exprs = F.exprs ∧
      (r.wlpTrackRun ops cT dT d F).vertexTrees = (r.wlpTrackEmit ops cT dT d F).vertexTrees ∧
      (r.wlpTrackRun ops cT dT d F).stretches = r.stretches ∧
      (r.wlpTrackRun ops cT dT d F).faces.length = r.faces.length := by
    unfold Record.wlpTrackRun; split
    · exact ⟨b1, b2, rfl, b4, e5⟩
    · exact ⟨b1, b2, rfl, b4, by rw [← e5]; exact List.length_set ..⟩
  refine ⟨rf.1, rf.2.1, ?_, rf.2.2.2.1, rf.2.2.2.2, fun g hg1 hg2 => ?_, r7.1, ?_, ?_, ?_⟩
  · rw [rf.2.2.1]; show (r.wlpTrackPre ops cT dT d F).vertexTrees.map _ = _; rw [b3]
  · rw [r6 g hg1, e6 g hg1, p6 g hg2, a6 g hg1]
  · unfold Record.faceContent; exact r7.2
  · rw [r6 _ (Ne.symm hne), e6 _ (Ne.symm hne)]; exact p7.1
  · unfold Record.faceContent; rw [r6 _ (Ne.symm hne), e6 _ (Ne.symm hne)]; exact p7.2

end Track

/-- **The face beyond is the one face with the dart `leafKi d`.** -/
theorem LeafFaces.beyond_iff {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    (hS : StageInv K letters r) :
    ∀ j (hj : j < r.faces.length), r.graph.leafKi d ∈ (r.faces[j]).1 ↔ j = r.wlpBeyondIdx d := by
  intro j hj
  have hb := hF.beyond_lt
  have hbd : r.graph.leafKi d ∈ (r.faces[r.wlpBeyondIdx d]'hb).1 := by
    have := hF.beyond_eq
    rw [List.getD_eq_getElem _ _ hb] at this
    rw [this]; exact hF.beyond.2.1
  constructor
  · intro hd
    exact face_idx_unique hS.facesNodup.1 hj hb hd hbd
  · rintro rfl; exact hbd

theorem Record.wlpFaceMap_mergeIdx {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    r.wlpFaceMap d (r.wlpMergeIdx d) = r.wlpBeyondIdx d := by
  have hne := hF.bigon_ne_beyond
  unfold Record.wlpFaceMap Record.wlpMergeIdx
  split_ifs <;> omega

theorem Record.wlpFaceMap_ne_bigon (r : Record) (d f : ℕ) : r.wlpFaceMap d f ≠ r.wlpBigonIdx d := by
  unfold Record.wlpFaceMap; split <;> omega

theorem Record.wlpFaceMap_inj (r : Record) (d : ℕ) {f f' : ℕ} (h : r.wlpFaceMap d f = r.wlpFaceMap d f') : f = f' := by
  unfold Record.wlpFaceMap at h; split at h <;> split at h <;> omega

section Facts

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {lk : LeafEmission}

/-- **The face beyond after the move**: its darts renumbered, its entries after the move and its new content. -/
theorem Record.wlpMerge_beyond_face {r R : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops lk r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    r.wlpMergeIdx d < R.faces.length ∧ R.faces.getD (r.wlpMergeIdx d) ([], [], 0) =
      ((r.faceWith (r.graph.leafKi d)).1.map (r.graph.leafRank d), r.leafEntries lk d U (r.faceWith (r.graph.leafKi d)),
        (wlpContent ops lk r d U (r.leafNew lk d)).2.node) := by
  have hl := wlpStep_faces_length hS hR hs hF
  have hne := hF.bigon_ne_beyond
  have hy := hF.beyond_lt
  have hb := hF.bigon_lt
  have hlt : r.wlpMergeIdx d < R.faces.length := by unfold Record.wlpMergeIdx; split <;> omega
  refine ⟨hlt, ?_⟩
  obtain ⟨h1, -⟩ := wlpStep_face_getD hS hR hs hF hlt
  rw [h1, Record.wlpFaceMap_mergeIdx hF, hF.beyond_eq]
  unfold Record.wlpFaceAfter
  rw [if_pos hF.beyond.2.1]

/-- **A face after the move other than the face beyond** has the reading and the content of its face of `r`. -/
theorem Record.wlpMerge_other_r {r R : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops lk r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    ∀ f < R.faces.length, f ≠ r.wlpMergeIdx d →
      r.wlpFaceMap d f < r.faces.length ∧ r.wlpFaceMap d f ≠ r.wlpBigonIdx d ∧ r.wlpFaceMap d f ≠ r.wlpBeyondIdx d ∧
      (R.faces.getD f ([], [], 0)).2 = (r.faces.getD (r.wlpFaceMap d f) ([], [], 0)).2 := by
  intro f hf hfm
  obtain ⟨h1, hφ⟩ := wlpStep_face_getD hS hR hs hF hf
  have hnb := Record.wlpFaceMap_ne_bigon r d f
  have hny : r.wlpFaceMap d f ≠ r.wlpBeyondIdx d := by
    intro h
    rw [← Record.wlpFaceMap_mergeIdx hF] at h
    exact hfm (Record.wlpFaceMap_inj r d h)
  refine ⟨hφ, hnb, hny, ?_⟩
  rw [h1]
  unfold Record.wlpFaceAfter
  rw [if_neg]
  intro hk
  rw [List.getD_eq_getElem _ _ hφ] at hk
  exact hny ((hF.beyond_iff hS _ hφ).mp hk)

end Facts

section OtherFace

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- **A face after the move other than the face beyond** has the reading and the content of its face in the record
with the emitted vector, which is neither the bigon nor the face beyond. -/
theorem Record.wlpMerge_other_face {r R F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    ∀ f < R.faces.length, f ≠ r.wlpMergeIdx d →
      r.wlpFaceMap d f < r.faces.length ∧ r.wlpFaceMap d f ≠ r.wlpBigonIdx d ∧ r.wlpFaceMap d f ≠ r.wlpBeyondIdx d ∧
      Record.faceReading (R.faces.getD f ([], [], 0)) =
        Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpFaceMap d f) ([], [], 0)) ∧
      Record.faceContent R f = Record.faceContent (r.wlpTrackRun ops cT dT d F) (r.wlpFaceMap d f) := by
  intro f hf hfm
  obtain ⟨hφ, hnb, hny, he⟩ := Record.wlpMerge_other_r hS hR hs hF f hf hfm
  obtain ⟨-, -, -, -, -, h6, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  have hg := h6 _ hnb hny
  refine ⟨hφ, hnb, hny, ?_, ?_⟩
  · unfold Record.faceReading; rw [he, hg]
  · unfold Record.faceContent; rw [he, hg]

end OtherFace

section Keys

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {lk : LeafEmission}

/-- **The crossing by `U` is a crossing of the trees of `r`.** -/
theorem leafU_crossing {r : Record} {d : ℕ} {k p : ℕ} {inv : Bool} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (some (k, p, inv), cz, th)) :
    (k, p) ∈ Record.crossingItems r := by
  have hmem : r.vertexTreeAt (r.graph.leafR₂ d) ∈ r.rtrees := by
    rcases vertexTreeAt_mem_rtrees r (r.graph.leafR₂ d) with h | h
    · exact h
    · rw [h] at hs; simp [hubSplit] at hs
  have hit : (⟨k, some false, p⟩ : RItem) ∈ (r.vertexTreeAt (r.graph.leafR₂ d)).ritems := by
    rw [(hubSplit_keys_items hs).2.2]; simp [leafNear]
  have := (RTree.ritems_kn _ _ hit).1 false rfl
  exact List.mem_flatMap.mpr ⟨_, hmem, this⟩

/-- **No item of a face other than the bigon and the face beyond has the key of `U`.** -/
theorem leafOther_key_not_U {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th))
    (hF : LeafFaces r d U) {it : RItem} (hit : it ∈ r.leafOther d) : it.key ∉ leafUKey U := by
  cases hsd : it.side with
  | some b => exact leafOther_not_U hS hF hit (by rw [hsd]; rfl)
  | none =>
    intro hk
    rcases U with _ | ⟨k, p, inv⟩
    · simp [leafUKey] at hk
    simp only [leafUKey, List.mem_singleton] at hk
    have hall : it ∈ r.allItems := by
      unfold Record.leafOther at hit
      rw [Record.allItems_eq]
      obtain ⟨f, hf, hf'⟩ := List.mem_flatMap.mp hit
      refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
      split at hf'
      · simp at hf'
      · split at hf'
        · simp at hf'
        · exact hf'
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
    obtain ⟨e, he⟩ := (RTree.ritems_kn t it hit').2 hsd
    have hr : (it.key, it.node, e) ∈ Record.readoutItems r := List.mem_flatMap.mpr ⟨t, ht, he⟩
    rw [hk] at hr
    exact cross_read_disjoint hS.keysNodup (leafU_crossing hs) hr

/-- **A face after the move other than the face beyond reads no side of `U`.** -/
theorem Record.wlpMerge_other_keys {Pd : PlusData} {Cat : PlusCatalogue Pd} {r R : Record} {d : ℕ}
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops lk r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (_hSh : LeafShape r d) :
    ∀ f < R.faces.length, f ≠ r.wlpMergeIdx d → ∀ x ∈ Record.readingSlots Cat R f, x.1 ∉ leafUKey U := by
  intro f hf hfm x hx
  obtain ⟨hφ, hnb, hny, he⟩ := Record.wlpMerge_other_r hS hR hs hF f hf hfm
  rw [readingSlots_eq_itemSlots] at hx
  unfold Record.itemSlots at hx
  obtain ⟨it, hit, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx'
  show it.key ∉ leafUKey U
  have hit' : it ∈ (r.faces.getD (r.wlpFaceMap d f) ([], [], 0)).2.1.flatten := by
    rw [← he]; exact (faceReading_mem_iff _ _).mp hit
  apply leafOther_key_not_U hS hs hF
  unfold Record.leafOther
  refine List.mem_flatMap.mpr ⟨r.faces.getD (r.wlpFaceMap d f) ([], [], 0), ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hφ]; exact List.getElem_mem hφ
  · have h1 : ¬ r.graph.leafKi d ∈ (r.faces.getD (r.wlpFaceMap d f) ([], [], 0)).1 := by
      rw [List.getD_eq_getElem _ _ hφ]; exact fun h => hny ((hF.beyond_iff hS _ hφ).mp h)
    have h2 : ¬ d ∈ (r.faces.getD (r.wlpFaceMap d f) ([], [], 0)).1 := by
      rw [List.getD_eq_getElem _ _ hφ]; exact fun h => hnb ((hF.bigon_iff hS _ hφ).mp h)
    simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]
    exact hit'

end Keys

section Sides

/-- The crossing by `U` with its key and node, if any. -/
def leafUKN : Option (ℕ × ℕ × Bool) → List (ℕ × ℕ)
  | some (k, p, _) => [(k, p)]
  | none => []

/-- The crossing by `U` with its key and orientation, if any. -/
def leafUKI : Option (ℕ × ℕ × Bool) → List (ℕ × Bool)
  | some (k, _, inv) => [(k, inv)]
  | none => []

/-- The readout leaf of (B2) with its key, node and depth, if any. -/
def readoutKND : Option (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | some (key, _, p) => [(key, p, 0)]
  | none => []

/-- **The tree of the hub with the readout of (B2), against the tree of the hub after the move**: the crossing by
`U` besides, the same readout leaves. -/
theorem hubAddReadout_vs_hubAfter {T : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit T = some (U, cz, th)) (ro : Option (ℕ × ℕ × ℕ)) :
    (∀ x, x ∈ (hubAddReadout ro T).crossingsKN ↔ x ∈ leafUKN U ∨ x ∈ (hubAfter ro th).crossingsKN) ∧
      (∀ x, x ∈ (hubAddReadout ro T).crossingsKI ↔ x ∈ leafUKI U ∨ x ∈ (hubAfter ro th).crossingsKI) ∧
      (∀ x, x ∈ (hubAddReadout ro T).readoutsKND ↔ x ∈ (hubAfter ro th).readoutsKND) := by
  rcases hubAfter_cases ro th with ⟨key, kk, pp, rfl, rfl, e⟩ | ⟨key, kk, pp, rfl, e⟩ | ⟨rfl, t, rfl, e⟩ | ⟨rfl, e⟩ <;>
    rw [e] <;>
    rcases leafHub_cases hs with ⟨k, p, inv, rfl, rfl | ⟨rfl, h0⟩⟩ | ⟨rfl, rfl | ⟨rfl, h0⟩⟩ <;>
    (try cases h0) <;>
    simp [hubAddReadout, hubSplit, RTree.crossingsKN, RForest.crossingsKN, RTree.crossingsKI, RForest.crossingsKI,
      RTree.readoutsKND, RForest.readoutsKND, leafUKN, leafUKI]

/-- Lookups agree in two lists with the same entries of the key, when the key has one value in the first. -/
theorem lookup_eq_of_mem_iff_uniq {β : Type} {A B : List (ℕ × β)} {κ : ℕ} (h : ∀ v, (κ, v) ∈ A ↔ (κ, v) ∈ B)
    (hu : ∀ v v', (κ, v) ∈ A → (κ, v') ∈ A → v = v') : A.lookup κ = B.lookup κ := by
  have mem_of : ∀ {L : List (ℕ × β)} {v : β}, L.lookup κ = some v → (κ, v) ∈ L := by
    intro L v hl
    induction L with
    | nil => simp at hl
    | cons a L ih =>
      obtain ⟨a₁, a₂⟩ := a
      rw [List.lookup_cons] at hl
      by_cases hk : κ = a₁
      · subst hk; simp at hl; subst hl; simp
      · have : (κ == a₁) = false := by simpa using hk
        rw [this] at hl
        exact List.mem_cons_of_mem _ (ih hl)
  have none_of : ∀ {L : List (ℕ × β)}, L.lookup κ = none → ∀ v, (κ, v) ∉ L := by
    intro L hl v hv
    induction L with
    | nil => simp at hv
    | cons a L ih =>
      obtain ⟨a₁, a₂⟩ := a
      rw [List.lookup_cons] at hl
      by_cases hk : κ = a₁
      · subst hk; simp at hl
      · have : (κ == a₁) = false := by simpa using hk
        rw [this] at hl
        rcases List.mem_cons.mp hv with e | hv
        · simp only [Prod.mk.injEq] at e; exact hk e.1
        · exact ih hl hv
  cases ha : A.lookup κ with
  | none =>
    cases hb : B.lookup κ with
    | none => rfl
    | some w => exact absurd ((h w).mpr (mem_of hb)) (none_of ha w)
  | some v =>
    have hvB := (h v).mp (mem_of ha)
    cases hb : B.lookup κ with
    | none => exact absurd hvB (none_of hb v)
    | some w => rw [hu v w (mem_of ha) ((h w).mpr (mem_of hb))]

end Sides

section SideAgree

/-- The readout of (B2) keeps the orientations of the crossings of every tree. -/
theorem hubAddReadout_crossingsKI (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) :
    (hubAddReadout ro T).crossingsKI = T.crossingsKI := by
  rcases ro with _ | ⟨key, k, p⟩
  · rfl
  · rcases hs : hubSplit T with _ | ⟨U, cz, th⟩
    · simp [hubAddReadout, hs]
    · rcases leafHub_cases hs with ⟨k', p', inv, rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ <;>
        simp [hubAddReadout, hubSplit, RTree.crossingsKI, RForest.crossingsKI]

theorem perm_flatMap_mem {α β : Type} {A B : List α} (h : A.Perm B) (f : α → List β) (x : β) :
    x ∈ A.flatMap f ↔ x ∈ B.flatMap f := (h.flatMap_right f).mem_iff

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {cT : ℕ → ℕ} {dT : Bool → ℕ → ℕ}

/-- **The trees of the record with the emitted vector**: the tree of the hub with the readout of (B2), and the trees
that remain after the move besides the tree of the hub. -/
theorem Record.wlpTrackRun_rtrees_perm {r R F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hT : LeafTrees r d) :
    (r.wlpTrackRun ops cT dT d F).rtrees.Perm
      (hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) (r.vertexTreeAt (r.graph.leafR₂ d)) ::
        ((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
          (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd))) := by
  set ro := r.leafReadout (leafEmission ops cT dT) d
  set x := r.graph.leafR₂ d
  set hub := r.vertexTreeAt x
  obtain ⟨-, -, hv, hst, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  have hp := hT.perm hS hR hs
  -- the hub in the trees of the vertices
  have hlk : r.vertexTrees.lookup x = some hub := by
    cases h : r.vertexTrees.lookup x with
    | none => exfalso; have : hub = .equality .nil := by simp [hub, Record.vertexTreeAt, h]
              rw [this] at hs; simp [hubSplit] at hs
    | some t => simp [hub, Record.vertexTreeAt, h]
  have hmem : (x, hub) ∈ r.vertexTrees := mem_of_lookup_eq x hub _ hlk
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
  set others := l₁ ++ l₂
  have hvp : r.vertexTrees.Perm ((x, hub) :: others) := by rw [hsplit]; exact List.perm_middle
  have hothers : ∀ v ∈ others, v.1 ≠ x := by
    intro v hv' he
    have hnd := hT.vertexKeys
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
    rcases List.mem_append.1 hv' with h | h
    · exact hnd.2.2 _ (List.mem_map_of_mem h) _ List.mem_cons_self he
    · exact (List.nodup_cons.1 hnd.2.1).1 (by rw [← he]; exact List.mem_map.2 ⟨v, h, rfl⟩)
  -- the trees of the record and of the record with the emitted vector
  have hr : r.rtrees.Perm (hub :: (others.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd)) := by
    unfold Record.rtrees
    exact ((hvp.map Prod.snd).append_right _)
  have hrun : (r.wlpTrackRun ops cT dT d F).rtrees.Perm (hubAddReadout ro hub ::
      (others.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd)) := by
    unfold Record.rtrees
    rw [hv, hst]
    have := (hvp.map (fun v => if v.1 = x then (v.1, hubAddReadout ro v.2) else v)).map Prod.snd
    refine (this.append_right _).trans ?_
    simp only [List.map_cons, ite_true, List.cons_append, List.map_map]
    refine List.Perm.cons _ (List.Perm.append_right _ (List.Perm.of_eq ?_))
    refine List.map_congr_left fun v hv' => ?_
    simp [Function.comp, hothers v hv']
  exact hrun.trans (List.Perm.cons _ (List.Perm.cons_inv (hr.symm.trans hp)))

/-- **The sides of a key other than that of `U` agree** in the record with the emitted vector and the record after
the move. -/
theorem Record.wlpMerge_sideAgree {r R F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hS : StageInv K letters r) (hR : wlpStep ops (leafEmission ops cT dT) r d = some R)
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U)
    (hSh : LeafShape r d) (hFR : F.program = R.program) :
    ∀ κ, κ ∉ leafUKey U → Record.SideAgree (r.wlpTrackRun ops cT dT d F) R κ := by
  intro κ hκ
  have hpRun := Record.wlpTrackRun_rtrees_perm (F := F) hS hR hs hF hSh.trees
  have hRt := wlpStep_rtrees hR hs
  obtain ⟨hKN, hKI, hKND⟩ := hubAddReadout_vs_hubAfter hs (r.leafReadout (leafEmission ops cT dT) d)
  obtain ⟨h1, -, hv, hst, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  set rest := (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
    (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)
  have hUκ : ∀ p, (κ, p) ∉ leafUKN U := by
    intro p hp; rcases U with _ | ⟨k, p', inv⟩
    · simp [leafUKN] at hp
    · simp only [leafUKN, List.mem_singleton, Prod.mk.injEq] at hp
      exact hκ (by simp [leafUKey, hp.1])
  have hUκ' : ∀ v, (κ, v) ∉ leafUKI U := by
    intro v hp; rcases U with _ | ⟨k, p', inv⟩
    · simp [leafUKI] at hp
    · simp only [leafUKI, List.mem_singleton, Prod.mk.injEq] at hp
      exact hκ (by simp [leafUKey, hp.1])
  -- the crossings of the record with the emitted vector are those of `r`
  have hInvRun : Record.crossingInvs (r.wlpTrackRun ops cT dT d F) = Record.crossingInvs r := by
    simp only [Record.crossingInvs, Record.trees_eq, hv, hst, List.flatMap_append, List.flatMap_map, List.map_map]
    congr 1
    refine List.flatMap_congr fun v _ => ?_
    simp only [Function.comp]
    split
    · exact hubAddReadout_crossingsKI _ _
    · rfl
  have huniq : ∀ v v', (κ, v) ∈ Record.crossingInvs (r.wlpTrackRun ops cT dT d F) →
      (κ, v') ∈ Record.crossingInvs (r.wlpTrackRun ops cT dT d F) → v = v' := by
    rw [hInvRun]
    intro v v' h₁ h₂
    have hnd : ((Record.crossingInvs r).map Prod.fst).Nodup := by
      exact crossingInvs_keys_nodup hS.keysNodup
    have e := List.inj_on_of_nodup_map hnd h₁ h₂ rfl
    exact (Prod.mk.inj e).2
  refine ⟨by rw [h1, hFR], fun p => ?_, fun p e => ?_, fun c => ?_⟩
  · show (κ, p) ∈ R.trees.flatMap _ ↔ (κ, p) ∈ (r.wlpTrackRun ops cT dT d F).trees.flatMap _
    rw [show R.trees = R.rtrees from rfl, show (r.wlpTrackRun ops cT dT d F).trees =
      (r.wlpTrackRun ops cT dT d F).rtrees from rfl, perm_flatMap_mem hpRun, hRt]
    simp only [List.flatMap_cons, List.mem_append, hKN, hUκ, false_or]
  · show (κ, p, e) ∈ R.trees.flatMap _ ↔ (κ, p, e) ∈ (r.wlpTrackRun ops cT dT d F).trees.flatMap _
    rw [show R.trees = R.rtrees from rfl, show (r.wlpTrackRun ops cT dT d F).trees =
      (r.wlpTrackRun ops cT dT d F).rtrees from rfl, perm_flatMap_mem hpRun, hRt]
    simp only [List.flatMap_cons, List.mem_append, hKND]
  · unfold Record.sideDual
    have hl : (Record.crossingInvs R).lookup κ = (Record.crossingInvs (r.wlpTrackRun ops cT dT d F)).lookup κ := by
      refine (lookup_eq_of_mem_iff_uniq (fun v => ?_) huniq).symm
      show (κ, v) ∈ (r.wlpTrackRun ops cT dT d F).trees.flatMap _ ↔ (κ, v) ∈ R.trees.flatMap _
      rw [show R.trees = R.rtrees from rfl, show (r.wlpTrackRun ops cT dT d F).trees =
        (r.wlpTrackRun ops cT dT d F).rtrees from rfl, perm_flatMap_mem hpRun, hRt]
      simp only [List.flatMap_cons, List.mem_append, hKI, hUκ', false_or]
    rw [hl]

end SideAgree

section Readings

variable {Kt : OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)
  (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The aligned bigon reads the near side of `U`, then the hanging trees of the leaf.** -/
theorem Record.wlpAligned_eq {r : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    (hal : ∃ A, Record.faceReading (r.faceWith d) = r.bigonPre d ++ A ∧
      A ++ r.bigonPre d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems)) :
    r.wlpAlignedReading d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems) := by
  obtain ⟨A, h1, h2⟩ := hal
  unfold Record.wlpAlignedReading Record.wlpBigonReading
  rw [hF.bigon_eq, h1, List.drop_left, List.take_left, h2]

/-- **The bigon of the record with the emitted vector reads the new items, then the near side of `U`.** -/
theorem Record.wlpRun_bigon_reading {r F : Record} {d : ℕ} (hF : LeafFaces r d (r.leafU d))
    (hal : ∃ A, Record.faceReading (r.faceWith d) = r.bigonPre d ++ A ∧
      A ++ r.bigonPre d = leafNear (r.leafU d) ++ (r.leafInterval d).flatMap (fun t => t.2.ritems)) :
    Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.leafNew (leafEmission ops cT dT) d ++ leafNear (r.leafU d) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  rw [h7]
  have hA := Record.wlpAligned_eq hF hal
  unfold Record.wlpRunReading Record.wlpEmitReading Record.wlpMovedLen Record.emitMoved Record.leafNew
    Record.leafReadout
  rw [hA]
  simp only [leafEmission]
  rcases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m <;>
    rcases hs : r.hubSide d with _ | _ <;>
    rcases hU : r.leafU d with _ | ⟨k, p, inv⟩ <;>
    simp [leafNear, _root_.SymPlGH.Paper.Section14Record.readoutItems]

/-- **The face beyond of the record with the emitted vector reads the far side of `U`, the items after it, and the
items before it.** -/
theorem Record.wlpRun_beyond_reading {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hS : StageInv K letters r)
    (hF : LeafFaces r d U) :
    Record.faceReading ((r.wlpTrackRun ops cT dT d F).faces.getD (r.wlpBeyondIdx d) ([], [], 0)) =
      leafFar U ++ r.wlpSuf d U ++ r.wlpPre d := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := Record.wlpTrackRun_fields ops cT dT (F := F) hF
  rw [h9]
  have hsp := (beyond_split (lk := leafEmission ops cT dT) hS hF).1
  unfold Record.wlpRunBeyondReading Record.wlpPreReading Record.wlpBeyondReading
  rw [hF.beyond_eq, hsp]
  by_cases hp : r.wlpPre d = []
  · simp [hp]
  · simp only [hp, ite_false, List.append_assoc, List.drop_left, List.take_left]

end Readings

end SymPlGH.Paper.Section14Record
