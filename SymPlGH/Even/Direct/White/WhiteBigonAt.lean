module

public import SymPlGH.Even.Direct.LiveVertex

/-!
# The darts of an unfolded white bigon of the live map

Theorems 14.10 and 42.1 (WB) (Section 42). A white face
`W = {d, e}` of length two (`e = face d`, `face e = d`) whose two opposite black faces are distinct has
four black corners: `p₁ = pair d` and `r₁ = rot d = face p₁` in the black face `F₁`, `p₂ = pair e` and
`r₂ = rot e = face p₂` in `F₂`. The darts `p₁`, `r₂` lie at one vertex `x`, the darts `r₁`, `p₂` at the
other vertex `y`, on the other shore; the move deletes `d`, `e`, `p₁`, `p₂` and keeps `r₁`, `r₂`. The four
corners are distinct black darts, so both endpoints keep a black dart after the move (Theorem 42.1: an
endpoint of degree two would make the opposite faces equal).

* `LiveMap.WhiteBigonAt`, `LiveMap.WhiteBigonAt.facts`, `LiveMap.WhiteBigonAt.distinct`,
  `LiveMap.WhiteBigonAt.vertices`, `LiveMap.WhiteBigonAt.shores`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace LiveMap

variable {M : LiveMap}

/-- **An unfolded white bigon at the dart `d`** (Theorems 14.10 and 42.1 (WB)): `d` lies in a white face of
length two, and no power of the face successor joins the two mates `pair d` and `pair (face d)`, so the
two opposite black faces are distinct. -/
structure WhiteBigonAt (M : LiveMap) (d : ℕ) : Prop where
  lt : d < M.count
  white : M.black d = false
  two : M.face (M.face d) = d
  apart : ∀ n, M.face^[n] (M.pair d) ≠ M.pair (M.face d) ∧ M.face^[n] (M.pair (M.face d)) ≠ M.pair d

/-- In a coloured map the face of a dart is a dart. -/
theorem Coloured.face_lt (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.face i < M.count :=
  h.rotLt _ (h.pairLt i hi)

/-- In a coloured map the pair map is injective on darts. -/
theorem Coloured.pair_inj (h : M.Coloured) (i : ℕ) (hi : i < M.count) (j : ℕ) (hj : j < M.count)
    (e : M.pair i = M.pair j) : i = j := by
  rw [← h.pairPair i hi,← h.pairPair j hj,e]

/-- In a coloured map the face map is injective on darts. -/
theorem Coloured.face_inj (h : M.Coloured) (i : ℕ) (hi : i < M.count) (j : ℕ) (hj : j < M.count)
    (e : M.face i = M.face j) : i = j :=
  h.pair_inj i hi j hj (h.rotInj _ (h.pairLt i hi) _ (h.pairLt j hj) e)

/-- The face successor changes the shore. -/
theorem shore_face (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (h : M.Coloured) (i : ℕ) (hi : i < M.count) : M.shore (M.face i) = !M.shore i := by
  unfold face
  rw [(sh _ (h.pairLt i hi)).1,(sh i hi).2]

/-- **The six darts of a white bigon** (Theorem 14.10): with `e = face d`, the corners `p₁ = pair d`,
`r₁ = rot d`, `p₂ = pair e`, `r₂ = rot e` are black darts of the map, `face p₁ = r₁`, `face p₂ = r₂`,
`face e = d`, and `e ≠ d` is white. -/
theorem WhiteBigonAt.facts (h : M.Coloured) {d : ℕ} (b : M.WhiteBigonAt d) :
    let e := M.face d
    e < M.count ∧ M.black e = false ∧ M.face e = d ∧
      M.pair d < M.count ∧ M.rot d < M.count ∧ M.pair e < M.count ∧ M.rot e < M.count ∧
      M.black (M.pair d) = true ∧ M.black (M.rot d) = true ∧ M.black (M.pair e) = true ∧
      M.black (M.rot e) = true ∧ M.face (M.pair d) = M.rot d ∧ M.face (M.pair e) = M.rot e := by
  intro e
  have elt : e < M.count := h.face_lt d b.lt
  have pd := h.pairLt d b.lt
  have pe := h.pairLt e elt
  refine ⟨elt,?_,b.two,pd,h.rotLt d b.lt,pe,h.rotLt e elt,?_,?_,?_,?_,?_,?_⟩
  · rw [h.blackFace d b.lt]; exact b.white
  · rw [h.blackPair d b.lt,b.white]; rfl
  · rw [h.black_rot d b.lt,b.white]; rfl
  · rw [h.blackPair e elt,h.blackFace d b.lt,b.white]; rfl
  · rw [h.black_rot e elt,h.blackFace d b.lt,b.white]; rfl
  · simp only [face,h.pairPair d b.lt]
  · simp only [face,h.pairPair e elt]

/-- **The four corners of a white bigon are distinct** (Theorem 14.10: the two black faces are distinct, and
in a bipartite map no face has length one). -/
theorem WhiteBigonAt.distinct (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    [M.pair d,M.rot d,M.pair (M.face d),M.rot (M.face d)].Nodup ∧ M.face d ≠ d := by
  obtain ⟨elt,-,-,pd,rd,pe,re,-,-,-,-,fp₁,fp₂⟩ := b.facts h
  have ed : M.face d ≠ d := by
    intro e
    have := shore_face sh h d b.lt
    rw [e] at this
    cases hs : M.shore d <;> simp [hs] at this
  have faceNe : ∀ i < M.count, M.face i ≠ i := by
    intro i hi e
    have := shore_face sh h i hi
    rw [e] at this
    cases hs : M.shore i <;> simp [hs] at this
  have p₁p₂ : M.pair d ≠ M.pair (M.face d) := fun e => ed (h.pair_inj _ b.lt _ elt e).symm
  have p₁r₁ : M.pair d ≠ M.rot d := fun e => faceNe _ pd (by rw [fp₁,e])
  have p₂r₂ : M.pair (M.face d) ≠ M.rot (M.face d) := fun e => faceNe _ pe (by rw [fp₂,e])
  have r₁p₂ : M.rot d ≠ M.pair (M.face d) := by
    rw [← fp₁]; exact (b.apart 1).1
  have r₂p₁ : M.rot (M.face d) ≠ M.pair d := by
    rw [← fp₂]; exact (b.apart 1).2
  have r₁r₂ : M.rot d ≠ M.rot (M.face d) := by
    rw [← fp₁,← fp₂]; intro e; exact p₁p₂ (h.face_inj _ pd _ pe e)
  refine ⟨?_,ed⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true]
  exact ⟨⟨p₁r₁,p₁p₂,fun e => r₂p₁ e.symm⟩,⟨r₁p₂,r₁r₂⟩,p₂r₂⟩

/-- **The two vertices of a white bigon** (Theorem 14.10): `p₁` and `r₂` lie at the vertex `x`, `r₁` and `p₂`
at the vertex `y`, and `x ≠ y`. -/
theorem WhiteBigonAt.vertices (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    M.vertex (M.rot (M.face d)) = M.vertex (M.pair d) ∧ M.vertex (M.pair (M.face d)) = M.vertex (M.rot d) ∧
      M.vertex (M.pair d) ≠ M.vertex (M.rot d) := by
  obtain ⟨elt,-,fe,pd,rd,pe,re,-,-,-,-,fp₁,fp₂⟩ := b.facts h
  have rp₁ : M.rot (M.pair d) = M.face d := rfl
  have rp₂ : M.rot (M.pair (M.face d)) = d := fe
  refine ⟨?_,?_,?_⟩
  · rw [← rp₁,h.vertex_rot _ (h.rotLt _ pd),h.vertex_rot _ pd]
  · rw [← h.vertex_rot _ pe,rp₂,h.vertex_rot _ b.lt]
  · intro e
    -- the shore is constant on a vertex
    have shoreV : ∀ i < M.count, M.shore (M.vertex i) = M.shore i := by
      intro i hi
      obtain ⟨n,hn⟩ := h.vertex_reached i
      rw [← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply',(sh _ (h.iterate_lt i hi n)).1,ih]
    have := shoreV _ pd
    rw [e,shoreV _ rd,← fp₁,shore_face sh h _ pd] at this
    cases hs : M.shore (M.pair d) <;> simp [hs] at this

/-- **The shores of the corners of a white bigon**: `r₂` is on the shore of `p₁`, and `r₁`, `p₂` on the
other shore. -/
theorem WhiteBigonAt.shores (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    M.shore (M.rot d) = !M.shore (M.pair d) ∧ M.shore (M.pair (M.face d)) = !M.shore (M.pair d) ∧
      M.shore (M.rot (M.face d)) = M.shore (M.pair d) := by
  obtain ⟨elt,-,-,pd,rd,pe,re,-,-,-,-,fp₁,fp₂⟩ := b.facts h
  have s₁ : M.shore (M.rot d) = !M.shore (M.pair d) := by rw [← fp₁,shore_face sh h _ pd]
  have s₂ : M.shore (M.pair (M.face d)) = !M.shore (M.pair d) := by
    rw [(sh _ elt).2]
    rw [show M.face d = M.rot (M.pair d) from rfl,(sh _ pd).1]
  refine ⟨s₁,s₂,?_⟩
  rw [← fp₂,shore_face sh h _ pe,s₂,Bool.not_not]

end LiveMap

end SymPlGH.Record.Direct
