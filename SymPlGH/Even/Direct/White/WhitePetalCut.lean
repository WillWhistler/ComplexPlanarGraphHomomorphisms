module

public import SymPlGH.Even.Direct.White.WhitePetalAt

/-!
# The live map after the cut of a white leaf petal

See Section 14. The cut of a white leaf petal at `d` is the
vertex cut: it erases the two darts `d`, `rot d` of the leaf and their two mates `a = pair d`, `pair (rot d) = rot a`
at the hub, consecutive in the star of the hub. The star of the hub is spliced (`vertexSplice_skips`, the one cut lemma
of the leaf petals): the leaf disappears and the other vertices keep their surviving darts (`whitePetal_cut_vertex`);
when the hub keeps a dart, which it does exactly at degree at least four (`whitePetal_hub_survives`), the vertex
representatives after the cut are those before it other than the leaf (`whitePetal_cut_reps`). The black darts after
the cut are the black darts other than `a` and `rot d` (`whitePetal_survivors`). A surviving black dart keeps its
face successor, except the dart `p` before `a` in the black face, whose face successor becomes `b = face (rot d)`
(`whitePetal_cut_face`): the corner `P_i` and the corner of the leaf leave the black face and `p` is followed by the
surviving hub occurrence `P_j`. When the hub has degree two the petal is the black leaf at `rot d` of the terminal case
Lemma 14.11, with the same cut (`LiveMap.WhitePetalAt.terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

variable {M : LiveMap}

/-- The darts at the leaf of a white leaf petal are `d` and `rot d`. -/
theorem LiveMap.WhitePetalAt.atLeaf (col : M.Coloured) {d : ℕ} (w : M.WhitePetalAt d) {t : ℕ} (ht : t < M.count)
    (v : M.vertex t = M.vertex d) : t = d ∨ t = M.rot d :=
  vertex_of_rotRot col w.lt w.rotRot ht v

/-- **The vertices after the cut of a white leaf petal** (Lemma 14.11): two surviving darts lie at
one vertex of the live
map after the cut exactly when they lay at one vertex before. -/
theorem whitePetal_cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    {d : ℕ} (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o o' : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (ho' : o' ∈ dartCrosswalk M.count (M.vertexErased d)) :
    M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
        M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o') ↔
      M.vertex o = M.vertex o' :=
  skip_cut_vertex col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (vertexSplice_skips col w.lt w.fold) ho ho'

/-- **At a hub of degree at least four the second hub occurrence survives the cut** (Lemma 14.11). -/
theorem whitePetal_hub_survives (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) :
    M.face (M.rot d) ∈ dartCrosswalk M.count (M.vertexErased d) := by
  obtain ⟨alt,dvlt,blt,ba,bdv,bb,-,-,-,-,-,bp,vdv,vb,va,-,-⟩ := w.facts col sh
  refine mem_dartCrosswalk.mpr ⟨blt,fun e => ?_⟩
  rw [mem_vertexErased] at e
  rcases e with e | e | e | e
  · rw [e,w.white] at bb; cases bb
  · exact va (by rw [← vb,e,vdv])
  · exact hub e
  · rw [e,bp] at bb; cases bb

/-- **The vertices after the cut of a white leaf petal, listed** (Lemma 14.11): when the hub keeps a dart, the vertex
representatives after the cut, read back through a surviving dart, are those before it other than the leaf, each once. -/
theorem whitePetal_cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (hub : ∃ t ∈ dartCrosswalk M.count (M.vertexErased d), M.vertex t = M.vertex (M.pair d)) :
    (M'.vertexReps.map fun v' => M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)).Perm
      (M.vertexReps.filter fun c => decide (c ≠ M.vertex d)) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨alt,dvlt,-,-,-,-,-,-,fold,-,-,-,vdv,-,-,-,-⟩ := w.facts col sh
  have notLeaf : ∀ o ∈ S, M.vertex o ≠ M.vertex d := by
    intro o ho v
    obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
    rcases w.atLeaf col olt v with h | h
    · exact oe ((mem_vertexErased M d o).mpr (Or.inl h))
    · exact oe ((mem_vertexErased M d o).mpr (Or.inr (Or.inl h)))
  have keep : ∀ c ∈ M.vertexReps, decide (c ≠ M.vertex d) = true ↔ ∃ o ∈ S, M.vertex o = c := by
    intro c hc
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hc
    rw [decide_eq_true_eq]
    constructor
    · intro hcd
      by_cases cS : c ∈ S
      · exact ⟨c,cS,hc.2⟩
      · have ce : c ∈ M.vertexErased d := by
          by_contra h; exact cS (mem_dartCrosswalk.mpr ⟨hc.1,h⟩)
        rcases (mem_vertexErased M d c).mp ce with h | h | h | h
        · exact absurd (by rw [← hc.2,h]) hcd
        · exact absurd (by rw [← hc.2,h,vdv]) hcd
        · obtain ⟨t,tS,vt⟩ := hub
          exact ⟨t,tS,by rw [vt,← h,hc.2]⟩
        · obtain ⟨t,tS,vt⟩ := hub
          refine ⟨t,tS,?_⟩
          rw [vt,← hc.2,h,← fold,col.vertex_rot _ alt]
    · rintro ⟨o,oS,rfl⟩
      exact notLeaf o oS
  exact skip_cut_reps col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (dartCrosswalk_nodup _ _)
    (vertexSplice_skips col w.lt w.fold) (fun c => decide (c ≠ M.vertex d)) keep

/-- **The black darts after the cut of a white leaf petal** (Lemma 14.11): the black survivors are the black darts other
than `pair d` and `rot d`. -/
theorem whitePetal_blackSurvivors {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) :
    (dartCrosswalk M.count (M.vertexErased d)).filter (fun o => M.black o) =
      M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d]) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,bp,-,-,-,-,-⟩ := w.facts col sh
  refine dartCrosswalk_filter_black fun i _ bi => ?_
  rw [mem_vertexErased M d i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h | h | h)
    · rw [h,w.white] at bi; cases bi
    · exact Or.inr h
    · exact Or.inl h
    · rw [h,bp] at bi; cases bi
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)

/-- The black darts after the cut, read back, are the black darts other than `pair d` and `rot d`. -/
theorem whitePetal_survivors {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.vertexErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [M.pair d,M.rot d]) := by
  rw [step.blackDarts_map,whitePetal_blackSurvivors col sh w]

/-- **The face successor of a surviving black dart after the cut of a white leaf petal** (Lemma 14.11): it is the face
successor before the cut, except that the dart before `pair d` in the black face is followed by `face (rot d)`. -/
theorem whitePetal_cut_face {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (ob : M.black o = true) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf
        (if M.face o = M.pair d then M.face (M.rot d) else M.face o) := by
  obtain ⟨olt,-⟩ := mem_dartCrosswalk.mp ho
  obtain ⟨-,dvlt,-,-,-,-,-,-,-,-,-,bp,-,-,-,-,-⟩ := w.facts col sh
  have fb : M.black (M.face o) = true := by rw [col.blackFace o olt,ob]
  have spl : M.vertexSplice d (M.face o) = if M.face o = M.pair d then M.face (M.rot d) else M.face o := by
    unfold vertexSplice
    by_cases e : M.face o = M.pair d
    · simp only [e,↓reduceIte]; rfl
    · have e' : M.face o ≠ M.pair (M.rot d) := fun h => by rw [h,bp] at fb; cases fb
      simp only [e,e',↓reduceIte]
  exact (step.face_idxOf ho (pair_mem_dartCrosswalk col (x := d) (y := M.rot d) w.lt dvlt ho)).trans
    (congrArg (fun x => (dartCrosswalk M.count (M.vertexErased d)).idxOf x) spl)

/-- **The terminal petal is a black leaf at `rot d` with a hub of degree two** (Lemma 14.11): when
the hub has degree two
the component is a digon; the dart `rot d` of the leaf is a black leaf petal whose two endpoints have degree two, and
its cut erases the same darts as the cut at `d`. -/
theorem LiveMap.WhitePetalAt.terminal (col : M.Coloured) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.rot (M.rot (M.pair d)) = M.pair d) :
    M.BlackLeafAt (M.rot d) ∧ M.rot (M.rot (M.rot d)) = M.rot d ∧
      M.rot (M.rot (M.pair (M.rot d))) = M.pair (M.rot d) ∧
      dartCrosswalk M.count (M.vertexErased (M.rot d)) = dartCrosswalk M.count (M.vertexErased d) := by
  refine ⟨w.blackLeafAt_rot col hub,by rw [w.rotRot],?_,?_⟩
  · rw [← w.fold,hub]
  · unfold dartCrosswalk vertexErased
    refine List.filter_congr fun x _ => ?_
    simp only [w.rotRot,List.mem_cons,List.not_mem_nil,or_false,decide_eq_decide]
    tauto

end SymPlGH.Record.Direct
