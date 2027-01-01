module

public import SymPlGH.Even.Direct.Seed.SeedBoardPlanar
public import SymPlGH.Even.Direct.Seed.SeedClockZero
public import SymPlGH.Even.Direct.LiveVertex

/-!
# The live map at the clock `0` read on the sites

Lemma 14.23: at the clock `0` the live map is the public plane
map of the input. Its face colours are the computed checkerboard (`zero_black`), the
representative of the vertex of a dart is the least dart of its site (`zero_vertex`), the vertex
representatives are one per site (`zero_vertexReps_perm`), and two darts of one face are joined by
the face successor in both directions (`zero_sameFace_symm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  (shoreBit : Input D → ℕ → Bool) (x : Input D)

/-- The colour of a dart of the live map at clock zero is its checkerboard colour. -/
theorem zero_black {i : ℕ} (h : i < (board D x).dartCount) :
    (liveMapAt shoreBit x 0).black i = computedCheckerboardBit (board D x) ⟨i,h⟩ := by
  have name := liveMapAt_zero_name shoreBit x i h
  change originalFaceBit x ((liveMapAt shoreBit x 0).name i) = _
  rw [name,originalFaceBit,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp [h]

/-- The shore of a dart of the live map at clock zero is its shore bit. -/
theorem zero_shore {i : ℕ} (h : i < (board D x).dartCount) : (liveMapAt shoreBit x 0).shore i = shoreBit x i := by
  have name := liveMapAt_zero_name shoreBit x i h
  change shoreBit x ((liveMapAt shoreBit x 0).name i) = _
  rw [name]

/-- The darts of the live map at clock zero are those of the board. -/
theorem zero_darts : (liveMapAt shoreBit x 0).darts = List.range (board D x).dartCount := by
  rw [LiveMap.darts,liveMapAt_zero_count]

/-- The black darts of the live map at clock zero are the black darts of the board. -/
theorem zero_mem_blackDarts (i : ℕ) :
    i ∈ (liveMapAt shoreBit x 0).blackDarts ↔ ∃ h : i < (board D x).dartCount, computedCheckerboardBit (board D x) ⟨i,h⟩ = true := by
  simp only [LiveMap.blackDarts,zero_darts,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h,b⟩
    exact ⟨h,(zero_black shoreBit x h) ▸ b⟩
  · rintro ⟨h,b⟩
    exact ⟨h,(zero_black shoreBit x h).symm ▸ b⟩

/-- The black darts of the live map at clock zero have no repeats. -/
theorem zero_blackDarts_nodup : (liveMapAt shoreBit x 0).blackDarts.Nodup :=
  (List.nodup_range).filter _

/-- Iterating the rotation of the live map at clock zero follows the board. -/
theorem zero_rot_iter (d : Fin (board D x).dartCount) :
    ∀ k, (liveMapAt shoreBit x 0).rot^[k] d.val = ((board D x).rotation^[k] d).val
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',zero_rot_iter d k,liveMapAt_zero_rot]

/-- The face map of the live map at clock zero is the face rotation of the board. -/
theorem zero_face (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).face d.val = ((board D x).faceRotation d).val := by
  rw [LiveMap.face,liveMapAt_zero_pair,liveMapAt_zero_rot]
  rfl

/-- Iterating the face map of the live map at clock zero follows the board. -/
theorem zero_face_iter (d : Fin (board D x).dartCount) :
    ∀ k, (liveMapAt shoreBit x 0).face^[k] d.val = ((board D x).faceRotation^[k] d).val
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',zero_face_iter d k,zero_face]

/-- Two darts of one face are joined by the face successor in both directions. -/
theorem zero_sameFace_symm (well : (board D x).WellFormed) (d : Fin (board D x).dartCount) (n : ℕ) :
    (liveMapAt shoreBit x 0).SameFace ((board D x).faceRotation^[n] d).val d.val := by
  set σ := (board D x).facePermutation well
  have it : ∀ k (e : Fin (board D x).dartCount), (board D x).faceRotation^[k] e = (σ ^ k) e := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
        intro e
        rw [Function.iterate_succ_apply',ih,pow_succ',Equiv.Perm.mul_apply,MapCode.facePermutation_apply]
  set o := orderOf σ
  have opos : 0 < o := orderOf_pos σ
  refine ⟨o * (n + 1) - n,?_⟩
  have e : o * (n + 1) - n + n = o * (n + 1) := by
    have : n ≤ o * (n + 1) := by nlinarith
    omega
  rw [zero_face_iter shoreBit x]
  congr 1
  rw [it,it,← Equiv.Perm.mul_apply,← pow_add,e,pow_mul,pow_orderOf_eq_one,one_pow]
  rfl

/-- A dart and its face iterates lie on the same face. -/
theorem zero_sameFace (d : Fin (board D x).dartCount) (n : ℕ) :
    (liveMapAt shoreBit x 0).SameFace d.val ((board D x).faceRotation^[n] d).val :=
  ⟨n,zero_face_iter shoreBit x d n⟩

/-! ### Vertices -/

/-- Iterating the rotation keeps the face host. -/
theorem host_rot_iter (d : Fin (board D x).dartCount) :
    ∀ k, publicBlockFaceHost (seedGraph x) ((board D x).rotation^[k] d) = publicBlockFaceHost (seedGraph x) d
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply',host_rotation,host_rot_iter d k]

/-- The darts of the site of `d` are its rotation iterates below the dart count. -/
theorem site_iterate (well : (board D x).WellFormed) (d e : Fin (board D x).dartCount)
    (same : publicBlockFaceHost (seedGraph x) e = publicBlockFaceHost (seedGraph x) d) :
    ∃ k < (board D x).dartCount + 1, (board D x).rotation^[k] d = e := by
  set u := publicBlockFaceHost (seedGraph x) d
  have hd : d ∈ boardRow x u := (mem_boardRow x u d).mpr rfl
  have he : e ∈ boardRow x u := (mem_boardRow x u e).mpr same
  obtain ⟨t,hrot⟩ := rotated_of_mem hd
  have nd := boardRow_nodup x well u
  have fol := boardRow_follows x well u
  have nd' : (d :: t).Nodup := hrot.nodup_iff.mp nd
  have fp : (boardRow x u).formPerm = (d :: t).formPerm := List.formPerm_eq_of_isRotated nd hrot
  have he' : e ∈ d :: t := hrot.mem_iff.mp he
  obtain ⟨j,hj,hje⟩ := List.getElem_of_mem he'
  have len : (d :: t).length ≤ (board D x).dartCount := by
    have := nd'.length_le_card
    simpa using this
  refine ⟨j,by omega,?_⟩
  have iter : ∀ k, ((d :: t).formPerm ^ k) d = (board D x).rotation^[k] d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply']
        have mem : (board D x).rotation^[k] d ∈ boardRow x u := (mem_boardRow x u _).mpr (host_rot_iter x d k)
        rw [← fp]
        exact fol _ mem
  rw [← iter,List.formPerm_pow_apply_head d t nd' j]
  simp only [Nat.mod_eq_of_lt hj]
  exact hje

/-- **The representative of the vertex of a dart is the least dart of its site.** -/
theorem zero_vertex (well : (board D x).WellFormed) (d : Fin (board D x).dartCount) :
    (∃ e : Fin (board D x).dartCount, publicBlockFaceHost (seedGraph x) e = publicBlockFaceHost (seedGraph x) d ∧
      (liveMapAt shoreBit x 0).vertex d.val = e.val) ∧
    ∀ e : Fin (board D x).dartCount, publicBlockFaceHost (seedGraph x) e = publicBlockFaceHost (seedGraph x) d →
      (liveMapAt shoreBit x 0).vertex d.val ≤ e.val := by
  set M := liveMapAt shoreBit x 0
  have list : (List.range (M.count + 1)).map (fun k => M.rot^[k] d.val) =
      (List.range ((board D x).dartCount + 1)).map (fun k => ((board D x).rotation^[k] d).val) := by
    rw [liveMapAt_zero_count]
    exact List.map_congr_left fun k _ => zero_rot_iter shoreBit x d k
  have hv : M.vertex d.val = ((List.range ((board D x).dartCount + 1)).map
      (fun k => ((board D x).rotation^[k] d).val)).foldl min d.val := by
    rw [LiveMap.vertex,list]
  constructor
  · rcases foldl_min_mem ((List.range ((board D x).dartCount + 1)).map
      (fun k => ((board D x).rotation^[k] d).val)) d.val with h | h
    · exact ⟨d,rfl,hv.trans h⟩
    · obtain ⟨k,_,hk⟩ := List.mem_map.mp h
      exact ⟨(board D x).rotation^[k] d,host_rot_iter x d k,hv.trans hk.symm⟩
  · intro e he
    obtain ⟨k,hk,rfl⟩ := site_iterate x well d e he
    rw [hv]
    exact (foldl_min_le _ _).2 _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

/-- Two darts at the same site have the same vertex. -/
theorem zero_vertex_eq (well : (board D x).WellFormed) (d e : Fin (board D x).dartCount)
    (same : publicBlockFaceHost (seedGraph x) e = publicBlockFaceHost (seedGraph x) d) :
    (liveMapAt shoreBit x 0).vertex e.val = (liveMapAt shoreBit x 0).vertex d.val := by
  obtain ⟨⟨a,ha,va⟩,la⟩ := zero_vertex shoreBit x well d
  obtain ⟨⟨b,hb,vb⟩,lb⟩ := zero_vertex shoreBit x well e
  have h1 := la b (hb.trans same)
  have h2 := lb a (ha.trans same.symm)
  omega

/-- The vertex of a dart, read as a dart. -/
theorem zero_vertex_lt (well : (board D x).WellFormed) (d : Fin (board D x).dartCount) :
    (liveMapAt shoreBit x 0).vertex d.val < (board D x).dartCount := by
  obtain ⟨⟨a,_,va⟩,_⟩ := zero_vertex shoreBit x well d
  rw [va]; exact a.isLt

/-- The vertex of a dart has the face host of the dart. -/
theorem zero_vertex_host (well : (board D x).WellFormed) (d : Fin (board D x).dartCount) :
    publicBlockFaceHost (seedGraph x) ⟨(liveMapAt shoreBit x 0).vertex d.val,zero_vertex_lt shoreBit x well d⟩ =
      publicBlockFaceHost (seedGraph x) d := by
  obtain ⟨⟨a,ha,va⟩,_⟩ := zero_vertex shoreBit x well d
  have : (⟨(liveMapAt shoreBit x 0).vertex d.val,zero_vertex_lt shoreBit x well d⟩ : Fin (board D x).dartCount) = a :=
    Fin.ext va
  rw [this,ha]

/-- A dart is a vertex representative exactly when it is a dart and its own vertex. -/
theorem zero_mem_vertexReps (v : ℕ) :
    v ∈ (liveMapAt shoreBit x 0).vertexReps ↔ v < (board D x).dartCount ∧
      (liveMapAt shoreBit x 0).vertex v = v := by
  simp only [LiveMap.vertexReps,zero_darts,List.mem_filter,List.mem_range,decide_eq_true_eq]

/-- The site of a vertex representative. -/
def repSite (x : Input D) (v : ℕ) : Option (PublicExteriorSite (seedGraph x)) :=
  if h : v < (board D x).dartCount then some (publicBlockFaceHost (seedGraph x) ⟨v,h⟩) else none

/-- **The vertex representatives are one per site.** -/
theorem zero_vertexReps_perm (well : (board D x).WellFormed) :
    ((liveMapAt shoreBit x 0).vertexReps.map (repSite x)).Perm ((seedSites x).map some) := by
  set M := liveMapAt shoreBit x 0
  have ndR : M.vertexReps.Nodup := List.nodup_range.filter _
  refine (List.perm_ext_iff_of_nodup (ndR.map_on fun a ha b hb e => ?_) ((seedSites_nodup x).map
    (Option.some_injective _))).mpr fun o => ?_
  · obtain ⟨ha',va⟩ := (zero_mem_vertexReps shoreBit x a).mp ha
    obtain ⟨hb',vb⟩ := (zero_mem_vertexReps shoreBit x b).mp hb
    simp only [repSite,ha',hb',dite_true,Option.some.injEq] at e
    have := zero_vertex_eq shoreBit x well ⟨a,ha'⟩ ⟨b,hb'⟩ e.symm
    simp only at this
    omega
  · constructor
    · intro ho
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ho
      obtain ⟨h,_⟩ := (zero_mem_vertexReps shoreBit x v).mp hv
      simp only [repSite,h,dite_true]
      exact List.mem_map_of_mem (mem_seedSites x _)
    · intro ho
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ho
      obtain ⟨d,hd⟩ := x.val.property.2 u
      refine List.mem_map.mpr ⟨M.vertex d.val,(zero_mem_vertexReps shoreBit x _).mpr
        ⟨zero_vertex_lt shoreBit x well d,?_⟩,?_⟩
      · have := zero_vertex_eq shoreBit x well d ⟨_,zero_vertex_lt shoreBit x well d⟩ (zero_vertex_host shoreBit x well d)
        exact this
      · unfold repSite
        split
        · rw [zero_vertex_host shoreBit x well d,hd]
        · exact absurd (zero_vertex_lt shoreBit x well d) ‹_›

end SymPlGH.Record.Direct
