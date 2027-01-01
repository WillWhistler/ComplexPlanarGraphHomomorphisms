module

public import SymPlGH.Even.Direct.BlackLeafAt
public import SymPlGH.Even.Direct.Cut.CutVertices
public import SymPlGH.Even.Direct.Cut.CutDarts
public import SymPlGH.Even.Direct.White.WhiteBigonAt
public import SymPlGH.Even.Direct.SplicedStars

/-!
# The live map after the cut of a black leaf petal

Lemma 14.9 (the black leaf petal) and Theorem 42.1 (Section 14). The cut of a
black leaf petal at `d` is the vertex cut: it erases the two darts `d`, `rot d` of the leaf `v` and their two mates at
the hub `x`, which are consecutive in the star of the hub (`rot (pair d) = pair (rot d) = e`). The star of the hub is
spliced (`vertexSplice_skips`): the dart before `pair d` is followed by the dart after `e`. The leaf disappears; the
other vertices keep their surviving darts (`blackLeaf_cut_vertex`, from `skip_cut_vertex`), and when the hub keeps a
dart the vertex representatives after the cut are those before it other than the leaf (`blackLeaf_cut_reps`, from
`skip_cut_reps`); the black darts after the cut are the black darts other than `d` and `e` (`blackLeaf_survivors`),
and every surviving black dart keeps its face successor (`blackLeaf_cut_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

variable {M : LiveMap}

/-- The darts erased with the vertex of `d` are `d`, its rotation, and their pairs. -/
theorem mem_vertexErased (M : LiveMap) (d t : ℕ) :
    t ∈ M.vertexErased d ↔ t = d ∨ t = M.rot d ∨ t = M.pair d ∨ t = M.pair (M.rot d) := by
  simp [vertexErased]

/-- The darts at a vertex whose star is the two-cycle of `x` are `x` and `rot x`. -/
theorem vertex_of_rotRot (col : M.Coloured) {x t : ℕ} (hx : x < M.count) (rr : M.rot (M.rot x) = x) (ht : t < M.count)
    (v : M.vertex t = M.vertex x) : t = x ∨ t = M.rot x := by
  obtain ⟨n,hn⟩ := (col.vertex_eq_iff x t hx ht).mp v.symm
  have orbit : ∀ n, M.rot^[n] x = x ∨ M.rot^[n] x = M.rot x := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h <;> rw [h]
        · exact Or.inr rfl
        · exact Or.inl rr
  rw [← hn]; exact orbit n

/-- The darts at the leaf of a black leaf petal are `d` and `rot d`. -/
theorem LiveMap.BlackLeafAt.atLeaf (col : M.Coloured) {d : ℕ} (b : M.BlackLeafAt d) {t : ℕ} (ht : t < M.count)
    (v : M.vertex t = M.vertex d) : t = d ∨ t = M.rot d :=
  vertex_of_rotRot col b.lt b.rotRot ht v

/-- **The vertices after the cut of a black leaf petal** (Lemma 14.9): two surviving darts lie at
one vertex of the live map
after the cut exactly when they lay at one vertex before. -/
theorem blackLeaf_cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (_sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o o' : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (ho' : o' ∈ dartCrosswalk M.count (M.vertexErased d)) :
    M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
        M'.vertex ((dartCrosswalk M.count (M.vertexErased d)).idxOf o') ↔
      M.vertex o = M.vertex o' :=
  skip_cut_vertex col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (vertexSplice_skips col b.lt b.fold) ho ho'

/-- **The vertices after the cut of a black leaf petal, listed** (Lemma 14.9): when the hub keeps a dart, the vertex
representatives after the cut, read back through a surviving dart, are those before it other than the leaf, each once. -/
theorem blackLeaf_cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (hub : ∃ t ∈ dartCrosswalk M.count (M.vertexErased d), M.vertex t = M.vertex (M.face d)) :
    (M'.vertexReps.map fun v' => M.vertex ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0)).Perm
      (M.vertexReps.filter fun c => decide (c ≠ M.vertex d)) := by
  set S := dartCrosswalk M.count (M.vertexErased d) with hS
  obtain ⟨ee,elt,eb,fe,ed,rlt,rw',ve,vr⟩ := b.facts col sh
  have vRot : ∀ t, t < M.count → M.vertex (M.rot t) = M.vertex t := fun t ht => col.vertex_rot t ht
  have notLeaf : ∀ o ∈ S, M.vertex o ≠ M.vertex d := by
    intro o ho v
    obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
    rcases b.atLeaf col olt v with h | h
    · exact oe ((mem_vertexErased M d o).mpr (Or.inl h))
    · exact oe ((mem_vertexErased M d o).mpr (Or.inr (Or.inl h)))
  -- the vertices other than the leaf keep a surviving dart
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
        · exact absurd (by rw [← hc.2,h,vr]) hcd
        · obtain ⟨t,tS,vt⟩ := hub
          refine ⟨t,tS,?_⟩
          rw [vt,ee,← hc.2,h,← b.fold,vRot _ (col.pairLt d b.lt)]
        · obtain ⟨t,tS,vt⟩ := hub
          exact ⟨t,tS,by rw [vt,ee,← h,hc.2]⟩
    · rintro ⟨o,oS,rfl⟩
      exact notLeaf o oS
  exact skip_cut_reps col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (dartCrosswalk_nodup _ _)
    (vertexSplice_skips col b.lt b.fold) (fun c => decide (c ≠ M.vertex d)) keep

/-- **The black darts after the cut of a black leaf petal** (Lemma 14.9): the black survivors are the black darts other
than `d` and `face d`. -/
theorem blackLeaf_blackSurvivors {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (b : M.BlackLeafAt d) :
    (dartCrosswalk M.count (M.vertexErased d)).filter (fun o => M.black o) =
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
  obtain ⟨ee,elt,eb,fe,ed,rlt,rw',ve,vr⟩ := b.facts col sh
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d b.lt,b.black]; rfl
  refine dartCrosswalk_filter_black fun i _ bi => ?_
  rw [mem_vertexErased M d i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · rw [h,rw'] at bi; cases bi
    · rw [h,pdw] at bi; cases bi
    · exact Or.inr (h.trans ee.symm)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (h.trans ee)))

/-- The black darts after the cut, read back, are the black darts other than `d` and `face d`. -/
theorem blackLeaf_survivors {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (b : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.vertexErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
  rw [step.blackDarts_map,blackLeaf_blackSurvivors col sh b]

/-- **The face successor of a surviving black dart after the cut of a black leaf petal** (Lemma 14.9): it is the face
successor before the cut. -/
theorem blackLeaf_cut_face {M M' : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (b : M.BlackLeafAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.vertexErased d)) (ob : M.black o = true) :
    M'.face ((dartCrosswalk M.count (M.vertexErased d)).idxOf o) =
      (dartCrosswalk M.count (M.vertexErased d)).idxOf (M.face o) := by
  obtain ⟨olt,oe⟩ := mem_dartCrosswalk.mp ho
  obtain ⟨ee,elt,eb,fe,ed,rlt,rw',ve,vr⟩ := b.facts col sh
  have pdw : M.black (M.pair d) = false := by rw [col.blackPair d b.lt,b.black]; rfl
  have od : o ≠ d := fun h => oe ((mem_vertexErased M d o).mpr (Or.inl h))
  have fb : M.black (M.face o) = true := by rw [col.blackFace o olt,ob]
  have spl : M.vertexSplice d (M.face o) = M.face o := by
    refine vertexSplice_of_ne M d _ (fun h => ?_) (fun h => ?_)
    · rw [h,pdw] at fb; cases fb
    · exact od (col.face_inj _ olt _ b.lt (by rw [h,← ee]))
  exact (step.face_idxOf ho (pair_mem_dartCrosswalk col (x := d) (y := M.rot d) b.lt rlt ho)).trans
    (congrArg (fun x => (dartCrosswalk M.count (M.vertexErased d)).idxOf x) spl)

end SymPlGH.Record.Direct
