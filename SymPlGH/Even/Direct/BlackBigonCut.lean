module

public import SymPlGH.Even.Direct.White.WhiteBigonCut
public import SymPlGH.Even.Direct.BlackBigonAt
public import SymPlGH.Even.Direct.Bigon.BigonSeparation

/-!
# The live map after the cut of a black bigon

See Section 14. The cut of a black
bigon at `d` erases the two black darts `d`, `e = face d` of the bigon and their two white mates. At the vertex `x` of
`d` the darts `pair e` and `d` are consecutive in the star, at the vertex `y` of `e` the darts `pair d` and `e`, and
both stars are spliced (`bigonSplice_skips`): the black dart `bx` before `pair e` is followed by the dart after `d`, and
`by` before `pair d` by the dart after `e`. No vertex disappears and no two vertices merge (`blackBigon_cut_vertex`,
`blackBigon_cut_reps`, from `skip_cut_vertex` and `skip_cut_reps`); the black darts after the cut are the black darts
other than `d` and `e` (`blackBigon_survivors`), and every surviving black dart keeps its face successor
(`blackBigon_cut_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Record.Direct.LiveMap

variable {M : LiveMap}

/-- **The vertices after the cut of a black bigon** (Lemma 14.9): two surviving darts lie at one vertex of the live map
after the cut exactly when they lay at one vertex before. -/
theorem blackBigon_cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (_sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o o' : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) (ho' : o' ∈ dartCrosswalk M.count (M.bigonErased d)) :
    M'.vertex ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
        M'.vertex ((dartCrosswalk M.count (M.bigonErased d)).idxOf o') ↔
      M.vertex o = M.vertex o' :=
  skip_cut_vertex col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (bigonSplice_skips col b.lt b.two) ho ho'

/-- **The vertices after the cut of a black bigon, listed** (Lemma 14.9): read through a surviving dart, the vertex
representatives after the cut are the vertex representatives before it, each once. -/
theorem blackBigon_cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (M'.vertexReps.map fun v' => M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0)).Perm M.vertexReps := by
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  obtain ⟨elt,eb,fe,alt,blt,pdw,pew,rpe,rpd,ed⟩ := b.facts col
  obtain ⟨bxlt,rbx,bxb,bxE,bylt,rby,byb,byE,vbx,vby⟩ := b.others col sh
  have vRot : ∀ t, t < M.count → M.vertex (M.rot t) = M.vertex t := fun t ht => col.vertex_rot t ht
  have bxS : M.rotBefore (M.pair (M.face d)) ∈ S := mem_dartCrosswalk.mpr ⟨bxlt,bxE⟩
  have byS : M.rotBefore (M.pair d) ∈ S := mem_dartCrosswalk.mpr ⟨bylt,byE⟩
  -- every vertex keeps a surviving dart
  have pick : ∀ c ∈ M.vertexReps, ∃ o ∈ S, M.vertex o = c := by
    intro c hc
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hc
    by_cases cS : c ∈ S
    · exact ⟨c,cS,hc.2⟩
    · have ce : c ∈ M.bigonErased d := by
        by_contra h; exact cS (mem_dartCrosswalk.mpr ⟨hc.1,h⟩)
      rcases (M.mem_bigonErased d c).mp ce with h | h | h | h
      · exact ⟨_,bxS,by rw [vbx,← h,hc.2]⟩
      · exact ⟨_,byS,by rw [vby,← h,hc.2]⟩
      · refine ⟨_,byS,?_⟩
        calc M.vertex (M.rotBefore (M.pair d)) = M.vertex (M.face d) := vby
          _ = M.vertex (M.rot (M.pair d)) := by rw [rpd]
          _ = M.vertex (M.pair d) := vRot _ alt
          _ = M.vertex c := by rw [h]
          _ = c := hc.2
      · refine ⟨_,bxS,?_⟩
        calc M.vertex (M.rotBefore (M.pair (M.face d))) = M.vertex d := vbx
          _ = M.vertex (M.rot (M.pair (M.face d))) := by rw [rpe]
          _ = M.vertex (M.pair (M.face d)) := vRot _ blt
          _ = M.vertex c := by rw [h]
          _ = c := hc.2
  have reps := skip_cut_reps col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (dartCrosswalk_nodup _ _)
    (bigonSplice_skips col b.lt b.two) (fun _ => true) (fun c hc => ⟨fun _ => pick c hc,fun _ => rfl⟩)
  rwa [List.filter_true] at reps

/-- **The black darts after the cut of a black bigon** (Lemma 14.9): the black survivors are the black darts other
than the two darts of the bigon. -/
theorem blackBigon_blackSurvivors {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d) :
    (dartCrosswalk M.count (M.bigonErased d)).filter (fun o => M.black o) =
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
  obtain ⟨elt,eb,fe,alt,blt,pdw,pew,-⟩ := b.facts col
  refine dartCrosswalk_filter_black fun i _ bi => ?_
  rw [M.mem_bigonErased d i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · rw [h,pdw] at bi; cases bi
    · rw [h,pew] at bi; cases bi
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- The black darts after the cut, read back, are the black darts other than `d` and `face d`. -/
theorem blackBigon_survivors {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.bigonErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
  rw [step.blackDarts_map,blackBigon_blackSurvivors col b]

/-- A black dart after the cut reads back to a black dart other than `d` and `face d`. -/
theorem blackBigon_survivor {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    k < M'.count ∧ (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ≠ d ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ≠ M.face d := by
  refine ⟨((M'.mem_blackDarts k).mp hk).1,?_⟩
  have : (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ∈
      M.blackDarts.filter fun i => decide (i ∉ [d,M.face d]) := by
    rw [← blackBigon_survivors col b step]; exact List.mem_map_of_mem hk
  simpa using this

/-- **The face successor of a surviving black dart after the cut of a black bigon** (Lemma 14.9): it is the face
successor before the cut. -/
theorem blackBigon_cut_face {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.BlackBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) (ob : M.black o = true) :
    M'.face ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
      (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.face o) := by
  obtain ⟨olt,-⟩ := mem_dartCrosswalk.mp ho
  obtain ⟨elt,eb,fe,alt,blt,pdw,pew,-⟩ := b.facts col
  have fb : M.black (M.face o) = true := by rw [col.blackFace o olt,ob]
  have spl : M.bigonSplice d (M.face o) = M.face o := by
    refine M.bigonSplice_of_ne d _ (fun h => ?_) (fun h => ?_)
    · rw [h,pdw] at fb; cases fb
    · rw [h,pew] at fb; cases fb
  exact (step.face_idxOf ho (pair_mem_dartCrosswalk col (x := d) (y := M.face d) b.lt elt ho)).trans
    (congrArg (fun x => (dartCrosswalk M.count (M.bigonErased d)).idxOf x) spl)

end SymPlGH.Record.Direct
