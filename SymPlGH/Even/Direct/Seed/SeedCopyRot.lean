module

public import SymPlGH.Even.Direct.Seed.SeedShapeClause
public import SymPlGH.Even.Direct.Seed.SeedShapeFaces

/-!
# The COPY legs of the seed follow the rotation

Lemma 14.23 (the legs of a core COPY follow the black darts at its
vertex, once each, with successor `rot^2`): at the clock `0` the legs of the COPY node of a site are the roots
of the
black darts of the site in the order of the site row, in which the black dart after a black dart `i` is `rot (rot i)`
(`seed_copyRot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

/-- The form permutation of a list with distinct entries, at an entry `p` of a rotation `p :: m` of the list, is the
head of `m` (`p` itself when `m` is empty). -/
theorem formPerm_of_rotated {α : Type} [DecidableEq α] {l m : List α} {p : α} (nd : l.Nodup)
    (h : l.IsRotated (p :: m)) : l.formPerm p = m.headD p := by
  rw [List.formPerm_eq_of_isRotated nd h]
  cases m with
  | nil => simp
  | cons a t => exact List.formPerm_apply_head p a t (h.nodup_iff.mp nd)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  (shoreBit : Input D → ℕ → Bool) (x : Input D) (well : (board D x).WellFormed)
  (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- **The COPY legs of a seed site follow the rotation** (for Lemma 14.13): the black darts of the
site, listed as the legs of
its COPY node, are the black darts at the vertex, and the dart after `i` in this list is `rot (rot i)`. -/
theorem seed_copyRot {v : ℕ} (hv : v ∈ (liveMapAt shoreBit x 0).vertexReps) :
    ∃ bs : List ℕ, bs.Perm ((liveMapAt shoreBit x 0).blackDarts.filter fun i => (liveMapAt shoreBit x 0).vertex i = v) ∧
      seedLegs x state v = bs.map (seedRoot x well state) ∧
      ∀ i ∈ bs, bs.formPerm i = (liveMapAt shoreBit x 0).rot ((liveMapAt shoreBit x 0).rot i) := by
  obtain ⟨hvlt,vrep⟩ := (zero_mem_vertexReps shoreBit x v).mp hv
  have dv : seedDartVert x state v = seedVertexOf x state (publicBlockFaceHost (seedGraph x) ⟨v,hvlt⟩) := by
    simp [seedDartVert,hvlt]
  have nd := seedPlanOf_darts_nodup x well seedName state (seed_live x)
  generalize hu : publicBlockFaceHost (seedGraph x) ⟨v,hvlt⟩ = u at dv
  have hw : seedVertexOf x state u ∈ (seedPlanOf x well seedName state).verts := List.mem_map_of_mem (mem_seedSites x u)
  have first := (seedPlanOf x well seedName state).isFirst_first _ hw
  have h1 : seedRoot x well state (seedVertexOf x state u).first = seedName 4 (seedVertexOf x state u).first := by
    simp [seedRoot,first]
  have h2 : (seedVertexOf x state u).rest.map (seedRoot x well state) = (seedVertexOf x state u).rest.map (seedName 3) :=
    List.map_congr_left fun e he => by
      have := (seedPlanOf x well seedName state).isFirst_rest nd _ hw e he
      simp [seedRoot,this]
  have legsEq : seedLegs x state v = (seedVertexOf x state u).darts.map (seedRoot x well state) := by
    simp only [seedLegs,dv,SeedVertex.darts,List.map_cons,h1,h2]
  have darts : (seedVertexOf x state u).darts = siteBlacks x u := seedVertexOf_darts x state u (seed_live x u)
  refine ⟨(seedVertexOf x state u).darts,?_,legsEq,?_⟩
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_flatMap.mp nd).1 _ hw)
      ((zero_blackDarts_nodup shoreBit x).filter _)).mpr fun i => ?_
    rw [List.mem_filter,zero_mem_blackDarts]
    rw [darts,mem_siteBlacks]
    constructor
    · rintro ⟨h,black,host⟩
      refine ⟨⟨h,black⟩,?_⟩
      have := zero_vertex_eq shoreBit x well ⟨v,hvlt⟩ ⟨i,h⟩ (host.trans hu.symm)
      simp only at this
      rw [this,vrep]
      simp
    · rintro ⟨⟨h,black⟩,hvx⟩
      refine ⟨h,black,?_⟩
      have hv' : (liveMapAt shoreBit x 0).vertex i = v := by simpa using hvx
      have := zero_vertex_host shoreBit x well ⟨i,h⟩
      have e : (⟨(liveMapAt shoreBit x 0).vertex (⟨i,h⟩ : Fin _).val,zero_vertex_lt shoreBit x well ⟨i,h⟩⟩ :
          Fin (board D x).dartCount) = ⟨v,hvlt⟩ := Fin.ext hv'
      rw [e,hu] at this
      exact this.symm
  · intro i hi
    rw [darts] at hi ⊢
    obtain ⟨h,black,host⟩ := (mem_siteBlacks x u i).mp hi
    obtain ⟨m,hm,hhead⟩ := filter_next (computedCheckerboardBit (board D x)) (black_rotation x)
      (boardRow_nodup x well u) (boardRow_follows x well u) ((mem_boardRow x u ⟨i,h⟩).mpr host) black
    have r1 : (siteBlacks x u).IsRotated (i :: m.map Fin.val) := by
      rw [siteBlacks_eq]
      simpa using hm.map Fin.val
    rw [formPerm_of_rotated (siteBlacks_nodup x u) r1,
      liveMapAt_zero_rot shoreBit x ⟨i,h⟩,liveMapAt_zero_rot shoreBit x ((board D x).rotation ⟨i,h⟩),← hhead]
    cases m with
    | nil => rfl
    | cons a t => rfl

end SymPlGH.Record.Direct
