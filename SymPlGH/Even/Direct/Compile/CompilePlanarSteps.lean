module

public import SymPlGH.Even.Direct.Compile.CompilePlanar

/-!
# Caps and progress of the greedy elimination on a plane drawing

Lemma 14.23 and Section 14, through `PlanarElimination.exists_of_isPlanar`
(RecordHierarchy.lean): a cap of two adjacent ends is the deletion of an adjacent loop and keeps the
rows planar (`PlanarRows.cap`); while ports remain, a fusion or a cap applies (`PlanarRows.progress`):
without a fusion every edge of the map is a loop, and a planar map all of whose edges are loops has
an adjacent loop.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows

variable {S' : Type}

/-- **A cap is the deletion of an adjacent loop** and keeps the rows planar. -/
theorem PlanarRows.cap {nodes : List (List (ℕ × Bool) × S')} (h : PlanarRows (nodes.map Prod.fst))
    {p : ℕ × Bool} {x : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (hs : capSplit nodes = some (p,x,rest)) {R : List (ℕ × Bool)}
    (hR : x.1.rotate (x.1.idxOf p) = p :: mate p :: R) :
    PlanarRows (R :: rest.map Prod.fst) := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  have well : code.WellFormed := plane.1
  obtain ⟨perm,hp,_⟩ := capSplit_spec hs
  have permRows : (nodes.map Prod.fst).Perm (x.1 :: rest.map Prod.fst) := by
    simpa using perm.map Prod.fst
  have inX : ∀ q ∈ x.1, ∃ a, port a = q := inRange _ (permRows.symm.subset List.mem_cons_self)
  have inRest : ∀ r ∈ rest.map Prod.fst, ∀ q ∈ r, ∃ a, port a = q :=
    fun r hr' => inRange r (permRows.symm.subset (List.mem_cons_of_mem _ hr'))
  obtain ⟨a,rfl⟩ := inX p hp
  obtain ⟨dt,hdt,mt⟩ := rotate_darts inj inX hR
  rcases dt with _ | ⟨c,dR⟩
  · simp at mt
  simp only [List.map_cons, List.cons.injEq] at mt
  have hc : c = code.pairing a := inj (mt.1.trans (pair a).symm)
  subst hc
  have hr1 := hr.perm (permRows.map (dartsOf port))
  simp only [List.map_cons] at hr1
  have hr3 : VertexRows code.rotation ((a :: code.pairing a :: dR) :: (rest.map Prod.fst).map (dartsOf port)) :=
    hr1.rotate_head ⟨_,hdt⟩
  have adjacent : code.rotation a = code.pairing a := by
    have f := hr3.follows _ List.mem_cons_self a List.mem_cons_self
    have nd := (List.nodup_flatten.mp hr3.nodup).1 _ List.mem_cons_self
    rw [List.formPerm_apply_head _ _ _ nd] at f
    exact f.symm
  obtain ⟨raw,hraw,hrRaw⟩ := deleteLoop_vertexRows code well a (between := []) (after := dR) hr3
  rcases raw with _ | ⟨r0,rawRest⟩
  · simp at hraw
  simp only [List.map_cons, List.cons.injEq, List.nil_append] at hraw
  let embed := code.deleteEdgeDart well a
  let port' := port ∘ embed
  have inj' : Function.Injective port' := inj.comp embed.injective
  have h0 : r0.map port' = R := by
    have := congrArg (List.map port) hraw.1
    simp only [List.map_map, mt.2] at this
    exact this
  have hdr : ((rest.map Prod.fst).map (dartsOf port)).map (List.map port) = rest.map Prod.fst := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (rest.map Prod.fst)]
    exact List.map_congr_left fun r hr' => by
      simp only [Function.comp_apply, id]
      exact map_dartsOf inj (inRest r hr')
  have hRest : rawRest.map (List.map port') = rest.map Prod.fst := by
    rw [← hdr, ← hraw.2, List.map_map]
    congr 1
    funext l
    simp only [port', List.map_map, Function.comp_def]
    rfl
  refine ⟨code.deleteEdge well a,port',(code.deleteEdge_isPlanar_iff_adjacent well a adjacent).mpr plane,inj',
    fun b => ?_,?_,?_⟩
  · show port (embed _) = mate (port (embed b))
    rw [code.deleteEdge_pairing well a b]
    exact pair _
  · intro r hr' q hq''
    rcases List.mem_cons.mp hr' with rfl | hr'
    · rw [← h0] at hq''
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq''
      exact ⟨c,rfl⟩
    · rw [← hRest] at hr'
      obtain ⟨r',_,rfl⟩ := List.mem_map.mp hr'
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq''
      exact ⟨c,rfl⟩
  · have e1 : dartsOf port' R = r0 := by rw [← h0, dartsOf_map inj']
    have e2 : (rest.map Prod.fst).map (dartsOf port') = rawRest := by
      rw [← hRest, List.map_map]
      conv_rhs => rw [← List.map_id rawRest]
      exact List.map_congr_left fun r _ => dartsOf_map inj' r
    simp only [List.map_cons, e1, e2]
    exact hrRaw

/-- **While ports remain a move applies** (Lemma 14.23 and Section 14). -/
theorem PlanarRows.progress {nodes : List (List (ℕ × Bool) × S')} (h : PlanarRows (nodes.map Prod.fst))
    (nd : (nodes.flatMap Prod.fst).Nodup) (hf : fuseSplit nodes = none) (hc : capSplit nodes = none) :
    nodes.flatMap Prod.fst = [] := by
  classical
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  have well : code.WellFormed := plane.1
  by_contra hne
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨z0,hz0,hqz0⟩ := List.mem_flatMap.mp hq
  obtain ⟨d0,-⟩ := inRange z0.1 (List.mem_map_of_mem hz0) q hqz0
  -- every dart lies in the row of some node
  have rowOf : ∀ d : Fin code.dartCount, ∃ z ∈ nodes, d ∈ dartsOf port z.1 := by
    intro d
    obtain ⟨row,hrow,hd⟩ := List.mem_flatten.mp (hr.covers d)
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hrow
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr'
    exact ⟨z,hz,hd⟩
  have port_in : ∀ z ∈ nodes, ∀ d, d ∈ dartsOf port z.1 ↔ port d ∈ z.1 := by
    intro z hz d
    have hm := map_dartsOf inj (inRange z.1 (List.mem_map_of_mem hz))
    constructor
    · intro hd
      rw [← hm]
      exact List.mem_map_of_mem hd
    · intro hd
      rw [← hm] at hd
      obtain ⟨c,hc,e⟩ := List.mem_map.mp hd
      rwa [← inj e]
  have rowMem : ∀ z ∈ nodes, dartsOf port z.1 ∈ (nodes.map Prod.fst).map (dartsOf port) :=
    fun z hz => List.mem_map_of_mem (List.mem_map_of_mem hz)
  have loops : ∀ d, (code.rotationPermutation well).SameCycle d (code.pairing d) := by
    intro d
    obtain ⟨z,hz,hd⟩ := rowOf d
    by_cases hin : code.pairing d ∈ dartsOf port z.1
    · exact sameCycle_of_mem_vertexRow (r := code.rotationPermutation well) hr (rowMem z hz) hd hin
    · exfalso
      obtain ⟨z',hz',hd'⟩ := rowOf (code.pairing d)
      have permZ := List.perm_cons_erase hz
      have notInZ : mate (port d) ∉ z.1 := by
        rw [← pair d, ← port_in z hz]
        exact hin
      have inFlat : mate (port d) ∈ (nodes.erase z).flatMap Prod.fst := by
        have m : mate (port d) ∈ nodes.flatMap Prod.fst := List.mem_flatMap.mpr ⟨z',hz',by
          rw [← pair d]; exact (port_in z' hz' _).mp hd'⟩
        rw [(List.Perm.flatMap_right Prod.fst permZ).mem_iff, List.flatMap_cons] at m
        exact (List.mem_append.mp m).resolve_left notInZ
      obtain ⟨y,hy,hyq⟩ := List.mem_flatMap.mp inFlat
      exact fuseSplit_none hf nd (permZ.trans ((List.perm_cons_erase hy).cons z))
        ((port_in z hz d).mp hd) hyq
  obtain ⟨d,hdadj⟩ := code.exists_adjacent_pair_of_planar_of_all_loops plane d0 loops
  obtain ⟨z,hz,hd⟩ := rowOf d
  set l := dartsOf port z.1
  have ndl : l.Nodup := (List.nodup_flatten.mp hr.nodup).1 _ (rowMem z hz)
  have hm := map_dartsOf inj (inRange z.1 (List.mem_map_of_mem hz))
  have rot := rotate_idxOf hd
  set t := l.drop (l.idxOf d + 1) ++ l.take (l.idxOf d)
  have fl : l.formPerm d = code.pairing d := (hr.follows l (rowMem z hz) d hd).trans hdadj
  rw [← List.formPerm_rotate l ndl (l.idxOf d), rot] at fl
  have ndr : (d :: t).Nodup := by rw [← rot]; exact (List.nodup_rotate).mpr ndl
  rcases ht : t with _ | ⟨c,t'⟩
  · rw [ht] at fl
    simp at fl
    exact well.2.2 d fl.symm
  rw [ht] at fl ndr
  rw [List.formPerm_apply_head _ _ _ ndr] at fl
  subst fl
  have adj : adjacentIn z.1 (port d) = true := by
    have k : z.1.idxOf (port d) = l.idxOf d := by rw [← hm, idxOf_map_inj inj]
    have hz1 : z.1.rotate (z.1.idxOf (port d)) = port d :: port (code.pairing d) :: t'.map port := by
      rw [k, ← hm, ← List.map_rotate, rot, ht]
      rfl
    unfold adjacentIn
    rw [hz1, pair d]
    simp
  exact capSplit_none hc nd (List.perm_cons_erase hz) ((port_in z hz d).mp hd) adj

end SymPlGH.Record.Direct
