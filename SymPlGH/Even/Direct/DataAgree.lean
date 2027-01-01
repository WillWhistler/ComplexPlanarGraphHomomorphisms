module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten
public import SymPlGH.Even.Direct.StemFaces

/-!
# Drawing data that agree at the black darts and the vertices

Lemma 14.23: the clauses of a written state read its drawing data at the black
darts of the live map (the host ribbon read by a corner, its root, its stem and its fringe leaves) and at its vertices
(the COPY legs), and nowhere else. So data that agree with them there (`LiveMap.DataAgree`) write the state as well:
the shape (`Shape.of_agree`, with its physical material `PhysicalData.of_agree`), its written data
(`WrittenData.of_agree`) and the face assignment of its stems (`StemFaces.of_agree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Drawing data that agree with others at the black darts and the vertices** of a live map: the host ribbons read
by the corners, the roots, the stems and the fringe leaves at every black dart, and the COPY legs at every vertex. -/
structure LiveMap.DataAgree (M : LiveMap) (hostIn hostIn' : ℕ → ℕ) (legs legs' : ℕ → List ℕ) (root root' : ℕ → ℕ)
    (stem stem' : ℕ → List StripLink) (fringe fringe' : ℕ → List FringeLeaf) : Prop where
  hostIn : ∀ i ∈ M.blackDarts, hostIn' i = hostIn i
  legs : ∀ v ∈ M.vertexReps, legs' v = legs v
  root : ∀ i ∈ M.blackDarts, root' i = root i
  stem : ∀ i ∈ M.blackDarts, stem' i = stem i
  fringe : ∀ i ∈ M.blackDarts, fringe' i = fringe i

namespace LiveMap

variable {M : LiveMap}

/-- The dart after a black dart in its face is black. -/
theorem Coloured.face_mem_blackDarts (col : M.Coloured) {i : ℕ} (hi : i ∈ M.blackDarts) :
    M.face i ∈ M.blackDarts := by
  obtain ⟨hlt, hb⟩ := (M.mem_blackDarts i).mp hi
  exact (M.mem_blackDarts _).mpr ⟨col.face_lt i hlt, by rw [col.blackFace i hlt, hb]⟩

/-- The corners of host ribbons that agree at the black darts. -/
theorem corners_congr (L : PhysicalLabels) {hostIn hostIn' : ℕ → ℕ} (h : ∀ i ∈ M.blackDarts, hostIn' i = hostIn i) :
    M.corners L hostIn' = M.corners L hostIn := by
  unfold corners
  exact List.map_congr_left fun i hi => by rw [h i hi]

/-- The COPY nodes of legs that agree at the vertices. -/
theorem copies_congr (L : PhysicalLabels) {legs legs' : ℕ → List ℕ} (h : ∀ v ∈ M.vertexReps, legs' v = legs v) :
    M.copies L legs' = M.copies L legs := by
  unfold copies
  exact List.map_congr_left fun v hv => by rw [h v hv]

/-- The roots of the black darts at a vertex, for roots that agree at the black darts. -/
theorem filter_map_root_congr {root root' : ℕ → ℕ} (h : ∀ i ∈ M.blackDarts, root' i = root i) (v : ℕ) :
    (M.blackDarts.filter fun i => M.vertex i = v).map root' =
      (M.blackDarts.filter fun i => M.vertex i = v).map root :=
  List.map_congr_left fun i hi => h i (List.mem_of_mem_filter hi)

/-- The legs of a COPY node read off the rotation at the vertex, for legs and roots that agree there. -/
theorem copyRot_congr {legs legs' : ℕ → List ℕ} {root root' : ℕ → ℕ} {v : ℕ} (hl : legs' v = legs v)
    (hr : ∀ i ∈ M.blackDarts, root' i = root i)
    (h : ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧ legs v = bs.map root ∧
      ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i)) :
    ∃ bs : List ℕ, bs.Perm (M.blackDarts.filter fun i => M.vertex i = v) ∧ legs' v = bs.map root' ∧
      ∀ i ∈ bs, bs.formPerm i = M.rot (M.rot i) := by
  obtain ⟨bs, hp, hb, hf⟩ := h
  refine ⟨bs, hp, ?_, hf⟩
  rw [hl, hb]
  exact List.map_congr_left fun i hi => (hr i (List.mem_of_mem_filter (hp.subset hi))).symm

end LiveMap

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap}

/-- **The physical material of a state, at host ribbons and COPY legs that agree at the black darts and the
vertices.** -/
theorem PhysicalData.of_agree {m : MacroState} {hostIn hostIn' : ℕ → ℕ} {legs legs' : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem} {grafts : List GraftedDecoder} {ribbonFace : ℕ → ℕ}
    (col : M.Coloured)
    (P : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace)
    (hI : ∀ i ∈ M.blackDarts, hostIn' i = hostIn i) (hL : ∀ v ∈ M.vertexReps, legs' v = legs v) :
    PhysicalData T M m hostIn' legs' detached physical old root stem fringe items grafts ribbonFace :=
  { P with
    copyLegs := fun v hv => by rw [hL v hv]; exact P.copyLegs v hv
    copy_rot := fun v hv => LiveMap.copyRot_congr (hL v hv) (fun _ _ => rfl) (P.copy_rot v hv)
    paths := fun i hi => by rw [hI _ (col.face_mem_blackDarts hi)]; exact P.paths i hi }

/-- **A shape at host ribbons and COPY legs that agree at the black darts and the vertices.** -/
theorem Shape.of_agree {entrance m : MacroState} {hostIn hostIn' : ℕ → ℕ} {legs legs' : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex} (col : M.Coloured)
    (shape : Shape T entrance M m hostIn legs detached physical old)
    (hI : ∀ i ∈ M.blackDarts, hostIn' i = hostIn i) (hL : ∀ v ∈ M.vertexReps, legs' v = legs v) :
    Shape T entrance M m hostIn' legs' detached physical old :=
  { shape with
    nodes := by rw [LiveMap.corners_congr T.L hI, LiveMap.copies_congr T.L hL]; exact shape.nodes
    physicalClause := by
      obtain ⟨root, stem, fringe, items, grafts, ribbonFace, P⟩ := shape.physicalClause
      exact ⟨root, stem, fringe, items, grafts, ribbonFace, P.of_agree col hI hL⟩ }

/-- **Written data at drawing data that agree at the black darts and the vertices.** -/
theorem WrittenData.of_agree {m : Macro} {hostIn hostIn' : ℕ → ℕ} {legs legs' : ℕ → List ℕ}
    {physical old : List MacroVertex} {root root' : ℕ → ℕ} {stem stem' : ℕ → List StripLink}
    {fringe fringe' : ℕ → List FringeLeaf} (W : WrittenData T M m hostIn legs physical old root stem fringe)
    (A : M.DataAgree hostIn hostIn' legs legs' root root' stem stem' fringe fringe') :
    WrittenData T M m hostIn' legs' physical old root' stem' fringe' where
  wf := W.wf
  coloured := W.coloured
  shored := W.shored
  nodes := by rw [LiveMap.corners_congr T.L A.hostIn, LiveMap.copies_congr T.L A.legs]; exact W.nodes
  phys := by
    have e : (M.blackDarts.flatMap fun i => linkNodes (T.strip (M.shore i)) (root' i) (stem' i) ++
        (fringe' i).flatMap (FringeLeaf.nodes T)) = M.blackDarts.flatMap fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T) :=
      List.flatMap_congr fun i hi => by rw [A.root i hi, A.stem i hi, A.fringe i hi]
    rw [e]
    exact W.phys
  ends i hi := by rw [A.root i hi, A.stem i hi]; exact W.ends i hi
  copyLegs v hv := by rw [A.legs v hv, LiveMap.filter_map_root_congr A.root]; exact W.copyLegs v hv
  copy_rot v hv := LiveMap.copyRot_congr (A.legs v hv) A.root (W.copy_rot v hv)
  paths i hi := by rw [A.fringe i hi, A.hostIn _ (W.coloured.face_mem_blackDarts hi)]; exact W.paths i hi
  chains i hi := by rw [A.root i hi, A.stem i hi]; exact W.chains i hi
  leaves i hi := by rw [A.fringe i hi]; exact W.leaves i hi
  hostWord := W.hostWord
  hostOutWord i hi := by rw [A.fringe i hi]; exact W.hostOutWord i hi
  stemOld i hi j hj := by rw [A.stem i hi, A.fringe j hj]; exact W.stemOld i hi j hj
  stemYs i hi := by rw [A.stem i hi]; exact W.stemYs i hi
  stemsApart i hi j hj := by rw [A.stem i hi, A.stem j hj]; exact W.stemsApart i hi j hj
  leafOlds := by
    have e : (M.blackDarts.flatMap fun i =>
        (fringe' i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1, l.2.1]) =
        M.blackDarts.flatMap fun i => (fringe i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1, l.2.1] :=
      List.flatMap_congr fun i hi => by rw [A.fringe i hi]
    rw [e]
    exact W.leafOlds

/-- **The face assignment of the stems, at stems and fringe leaves that agree at the black darts.** -/
theorem StemFaces.of_agree {m : Macro} {old : List MacroVertex} {stem stem' : ℕ → List StripLink}
    {fringe fringe' : ℕ → List FringeLeaf} {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf)
    (hs : ∀ i ∈ M.blackDarts, stem' i = stem i) (hf : ∀ i ∈ M.blackDarts, fringe' i = fringe i) :
    StemFaces T M m old stem' fringe' rf where
  darts := F.darts
  olds := F.olds
  leaves i hi := by rw [hf i hi]; exact F.leaves i hi
  stems i hi := by rw [hs i hi]; exact F.stems i hi

end SymPlGH.Record.Direct
