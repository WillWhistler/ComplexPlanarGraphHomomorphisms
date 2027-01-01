module

public import SymPlGH.Even.Direct.White.WhiteBigonLayout
public import SymPlGH.Even.Direct.LiveBigon
public import SymPlGH.Even.Direct.Cut.CutVertices
public import SymPlGH.Even.Direct.Cut.CutDarts
public import SymPlGH.Even.Direct.SplicedStars

/-!
# The live map after the cut of a white bigon

Theorem 14.10 (deleting the two edges retains one incidence per endpoint at the
merged host) and Lemma 14.5 (the first bigon deletion merges two faces). The cut of a white
bigon at `d` erases the two white darts `d`, `face d` and their mates, the two deleted corners `pD`, `qD`. At each of
the two vertices `x`, `y` of the bigon the two erased darts are consecutive in the star and the star is spliced
(`bigonSplice_skips`); no vertex disappears and no two vertices merge (`bigon_cut_vertex`, `bigon_cut_reps`, from
`skip_cut_vertex` and `skip_cut_reps`). The black darts after the cut are the black darts other than `pD` and `qD`
(`bigon_blackSurvivors`); in the merged face the dart before `pD` is followed by the surviving corner `pS = face qD`,
the dart before `qD` by `qS = face pD`, and every other face successor is kept (`bigon_cut_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

namespace LiveMap

variable {M : LiveMap}

/-- The bigon splice fixes darts other than the two paired darts. -/
theorem bigonSplice_of_ne (M : LiveMap) (d t : ℕ) (ha : t ≠ M.pair d) (hb : t ≠ M.pair (M.face d)) :
    M.bigonSplice d t = t := by
  simp [bigonSplice,ha,hb]

/-- The erased darts of a bigon are its two darts and their pairs. -/
theorem mem_bigonErased (M : LiveMap) (d t : ℕ) :
    t ∈ M.bigonErased d ↔ t = d ∨ t = M.face d ∨ t = M.pair d ∨ t = M.pair (M.face d) := by
  simp [bigonErased]

/-- The two deleted corners of a white bigon by shore are its two black erased darts. -/
theorem bigonPQ_iff (M : LiveMap) (d t : ℕ) :
    (t = M.bigonP d ∨ t = M.bigonQ d) ↔ (t = M.pair d ∨ t = M.pair (M.face d)) := by
  unfold bigonP bigonQ
  split_ifs <;> tauto

/-- **The splice at the deleted corners** (Theorem 14.10): the face successor `pD` continues to `pS = face qD`
and `qD` to `qS = face pD`. -/
theorem WhiteBigonAt.splice (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    M.bigonSplice d (M.bigonP d) = M.face (M.bigonQ d) ∧ M.bigonSplice d (M.bigonQ d) = M.face (M.bigonP d) ∧
      ∀ t, t ≠ M.bigonP d → t ≠ M.bigonQ d → M.bigonSplice d t = t := by
  obtain ⟨nd,-⟩ := b.distinct h sh
  have ab : M.pair (M.face d) ≠ M.pair d := by
    intro e; simp [e] at nd
  refine ⟨?_,?_,fun t tp tq => ?_⟩
  · unfold bigonP bigonQ bigonSplice
    cases M.shore (M.pair d) <;> simp [ab]
  · unfold bigonP bigonQ bigonSplice
    cases M.shore (M.pair d) <;> simp [ab]
  · have := (M.bigonPQ_iff d t).not.mp (by tauto)
    exact M.bigonSplice_of_ne d t (fun e => this (Or.inl e)) (fun e => this (Or.inr e))

end LiveMap

open SymPlGH.Record.Direct.LiveMap

/-- **The vertices after the cut of a white bigon** (Theorem 14.10): two surviving darts lie at one vertex of the
live map after the cut exactly when they lay at one vertex before. -/
theorem bigon_cut_vertex {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (_sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o o' : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) (ho' : o' ∈ dartCrosswalk M.count (M.bigonErased d)) :
    M'.vertex ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
        M'.vertex ((dartCrosswalk M.count (M.bigonErased d)).idxOf o') ↔
      M.vertex o = M.vertex o' :=
  skip_cut_vertex col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (bigonSplice_skips col b.lt b.two) ho ho'

/-- **The vertices after the cut of a white bigon, listed** (Theorem 14.10): read through a surviving dart, the vertex
representatives after the cut are the vertex representatives before it, each once. -/
theorem bigon_cut_reps {M M' : LiveMap} (col : M.Coloured) (col' : M'.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (M'.vertexReps.map fun v' => M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0)).Perm M.vertexReps := by
  set S := dartCrosswalk M.count (M.bigonErased d) with hS
  obtain ⟨elt,ewh,fe,alt,r₁lt,blt,r₂lt,ab₁,br₁,bb,br₂,fp₁,fp₂⟩ := b.facts col
  obtain ⟨nd4,-⟩ := b.distinct col sh
  obtain ⟨vr₂,vb,vab⟩ := b.vertices col sh
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd4
  obtain ⟨⟨ar₁,ab',ar₂⟩,⟨r₁b,r₁r₂⟩,br₂',-⟩ := nd4
  have vRot : ∀ t, t < M.count → M.vertex (M.rot t) = M.vertex t := fun t ht => col.vertex_rot t ht
  -- the surviving corners at the two vertices of the bigon
  have blackS : ∀ t, t < M.count → M.black t = true → t ≠ M.pair d → t ≠ M.pair (M.face d) → t ∈ S := by
    intro t tlt tb ta tb'
    refine mem_dartCrosswalk.mpr ⟨tlt,fun eq => ?_⟩
    rcases (M.mem_bigonErased d t).mp eq with h | h | h | h
    · rw [h,b.white] at tb; cases tb
    · rw [h,ewh] at tb; cases tb
    · exact ta h
    · exact tb' h
  have r₁S : M.rot d ∈ S := blackS _ r₁lt br₁ (Ne.symm ar₁) r₁b
  have r₂S : M.rot (M.face d) ∈ S := blackS _ r₂lt br₂ (Ne.symm ar₂) (Ne.symm br₂')
  -- every vertex keeps a surviving dart
  have pick : ∀ c ∈ M.vertexReps, ∃ o ∈ S, M.vertex o = c := by
    intro c hc
    simp only [LiveMap.vertexReps,LiveMap.darts,List.mem_filter,List.mem_range,decide_eq_true_eq] at hc
    by_cases cS : c ∈ S
    · exact ⟨c,cS,hc.2⟩
    · have ce : c ∈ M.bigonErased d := by
        by_contra h; exact cS (mem_dartCrosswalk.mpr ⟨hc.1,h⟩)
      rcases (M.mem_bigonErased d c).mp ce with h | h | h | h
      · exact ⟨_,r₁S,by rw [vRot d b.lt,← h,hc.2]⟩
      · refine ⟨_,r₂S,?_⟩
        rw [vr₂,← hc.2,h]
        exact (vRot _ alt).symm
      · exact ⟨_,r₂S,by rw [vr₂,← h,hc.2]⟩
      · exact ⟨_,r₁S,by rw [← vb,← h,hc.2]⟩
  have reps := skip_cut_reps col col' step (fun _ ht => (mem_dartCrosswalk.mp ht).1) (dartCrosswalk_nodup _ _)
    (bigonSplice_skips col b.lt b.two) (fun _ => true) (fun c hc => ⟨fun _ => pick c hc,fun _ => rfl⟩)
  rwa [List.filter_true] at reps

/-- **The black darts after the cut of a white bigon** (Theorem 14.10): the black survivors are the black darts other
than the two deleted corners. -/
theorem bigon_blackSurvivors {M : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    (dartCrosswalk M.count (M.bigonErased d)).filter (fun o => M.black o) =
      M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d]) := by
  obtain ⟨elt,ewh,-⟩ := b.facts col
  refine dartCrosswalk_filter_black fun i _ bi => ?_
  rw [M.mem_bigonErased d i]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rw [M.bigonPQ_iff d i]
  constructor
  · rintro (h | h | h | h)
    · rw [h,b.white] at bi; cases bi
    · rw [h,ewh] at bi; cases bi
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The black darts after the cut, read back, are the black darts other than `pD` and `qD`. -/
theorem bigon_survivors {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.bigonErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d]) := by
  rw [step.blackDarts_map,bigon_blackSurvivors col b]

/-- A black dart after the cut reads back to a black dart other than `pD` and `qD`. -/
theorem bigon_survivor {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {k : ℕ} (hk : k ∈ M'.blackDarts) :
    k < M'.count ∧ (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ∈ M.blackDarts ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ≠ M.bigonP d ∧
      (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ≠ M.bigonQ d := by
  refine ⟨((M'.mem_blackDarts k).mp hk).1,?_⟩
  have : (dartCrosswalk M.count (M.bigonErased d)).getD k 0 ∈
      M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d]) := by
    rw [← bigon_survivors col b step]; exact List.mem_map_of_mem hk
  simpa using this

/-- **The face successor after the cut of a white bigon** (Theorem 14.10): a surviving dart whose face successor was
a deleted corner continues to the surviving corner after the other deleted corner. -/
theorem bigon_cut_face {M M' : LiveMap} (col : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    {o : ℕ} (ho : o ∈ dartCrosswalk M.count (M.bigonErased d)) :
    M'.face ((dartCrosswalk M.count (M.bigonErased d)).idxOf o) =
      (dartCrosswalk M.count (M.bigonErased d)).idxOf (M.bigonSplice d (M.face o)) :=
  step.face_idxOf ho (pair_mem_dartCrosswalk col (x := d) (y := M.face d) b.lt (col.face_lt d b.lt) ho)

end SymPlGH.Record.Direct
