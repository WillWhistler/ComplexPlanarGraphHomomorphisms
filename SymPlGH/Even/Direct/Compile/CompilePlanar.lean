module

public import SymPlGH.Even.Direct.Compile.CompileNetwork
public import SymPlGH.Even.Direct.RecordHierarchy
public import SymPlGH.Source.VertexRows

/-!
# The greedy elimination succeeds on a plane drawing

Lemmas 14.23 and 14.34 with Section 14, read
through the proof of `PlanarElimination.exists_of_isPlanar` (RecordHierarchy.lean): the rows of the
nodes are the vertex rows of a planar map whose darts are labelled by the ports (`PlanarRows`); a
fusion is a contraction of an edge between two vertices (`MapCode.contractEdge`), a cap a deletion
of an adjacent loop (`MapCode.deleteEdge`), and both keep the map planar
(`contractEdge_isPlanar_iff`, `deleteEdge_isPlanar_iff_adjacent`). While a port remains one of the
two moves applies: without a fusion every edge is a loop, and a planar map all of whose edges are
loops has an adjacent loop (`exists_adjacent_pair_of_planar_of_all_loops`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows

section Labels

variable {N : ℕ} (port : Fin N → ℕ × Bool)

open Classical in
/-- The dart with a given port label. -/
def invPort (q : ℕ × Bool) : Option (Fin N) := if h : ∃ a, port a = q then some (Classical.choose h) else none

/-- The darts of a row of ports. -/
def dartsOf (r : List (ℕ × Bool)) : List (Fin N) := r.filterMap (invPort port)

variable {port}

/-- The inverse port map inverts the port map. -/
theorem invPort_port (inj : Function.Injective port) (a : Fin N) : invPort port (port a) = some a := by
  have h : ∃ b, port b = port a := ⟨a,rfl⟩
  unfold invPort
  simp only [h, ↓reduceDIte]
  exact congrArg some (inj (Classical.choose_spec h))

/-- The darts of a mapped list of darts are the list. -/
theorem dartsOf_map (inj : Function.Injective port) (l : List (Fin N)) : dartsOf port (l.map port) = l := by
  unfold dartsOf
  rw [List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := l)]
  exact List.filterMap_congr rfl fun a _ => invPort_port inj a

/-- A row whose entries are all ports is the image of a list of darts. -/
theorem exists_map_of_mem (r : List (ℕ × Bool)) (h : ∀ q ∈ r, ∃ a, port a = q) :
    ∃ l : List (Fin N), l.map port = r := by
  induction r with
  | nil => exact ⟨[],rfl⟩
  | cons q r ih =>
    obtain ⟨a,ha⟩ := h q List.mem_cons_self
    obtain ⟨l,hl⟩ := ih fun q' hq' => h q' (List.mem_cons_of_mem q hq')
    exact ⟨a :: l,by simp [ha, hl]⟩

end Labels

/-- In a vertex row of a permutation, a row containing a dart contains its rotation cycle. -/
theorem mem_row_of_sameCycle {N : ℕ} {r : Equiv.Perm (Fin N)} {rows : List (List (Fin N))}
    (hr : VertexRows r rows) {row : List (Fin N)} (hrow : row ∈ rows) {a b : Fin N} (ha : a ∈ row)
    (same : r.SameCycle a b) : b ∈ row := by
  obtain ⟨k,hk⟩ := same.exists_nat_pow_eq
  subst hk
  clear same
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← hr.follows row hrow _ ih]
    exact List.formPerm_apply_mem_of_mem ih

/-- **The rows of the nodes are the vertex rows of a planar map labelled by the ports**: the
labels are injective, the two ends of an edge carry the two ends of a ribbon, every port is a
label, and the darts of the rows are the vertex rows of the map. -/
def PlanarRows (rows : List (List (ℕ × Bool))) : Prop :=
  ∃ (code : MapCode) (port : Fin code.dartCount → ℕ × Bool), code.IsPlanar ∧ Function.Injective port ∧
    (∀ a, port (code.pairing a) = mate (port a)) ∧ (∀ r ∈ rows, ∀ q ∈ r, ∃ a, port a = q) ∧
    VertexRows code.rotation (rows.map (dartsOf port))

/-- The index of an image under an injective map is the index of the original. -/
theorem idxOf_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β} (inj : Function.Injective f)
    (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | b :: l => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_inj inj a l, beq_iff_eq, inj.eq_iff]

section Moves

variable {S' : Type}

/-- The darts of a row of a planar labelled map: the row is the image of its darts. -/
theorem map_dartsOf {N : ℕ} {port : Fin N → ℕ × Bool} (inj : Function.Injective port) {r : List (ℕ × Bool)}
    (h : ∀ q ∈ r, ∃ a, port a = q) : (dartsOf port r).map port = r := by
  obtain ⟨l,rfl⟩ := exists_map_of_mem r h
  rw [dartsOf_map inj]

/-- Rotating a row of ports rotates the underlying darts. -/
theorem rotate_darts {N : ℕ} {port : Fin N → ℕ × Bool} (inj : Function.Injective port) {r : List (ℕ × Bool)}
    (h : ∀ q ∈ r, ∃ a, port a = q) {a : Fin N} {t : List (ℕ × Bool)} (hrot : r.rotate (r.idxOf (port a)) = port a :: t) :
    ∃ dt : List (Fin N), (dartsOf port r).rotate ((dartsOf port r).idxOf a) = a :: dt ∧ dt.map port = t := by
  have hm := map_dartsOf inj h
  set l := dartsOf port r
  have k : r.idxOf (port a) = l.idxOf a := by rw [← hm, idxOf_map_inj inj]
  have hr' : (l.rotate (l.idxOf a)).map port = port a :: t := by rw [List.map_rotate, hm, ← k, hrot]
  rcases hl : l.rotate (l.idxOf a) with _ | ⟨c,dt⟩
  · rw [hl] at hr'; simp at hr'
  · rw [hl] at hr'
    simp only [List.map_cons, List.cons.injEq] at hr'
    exact ⟨dt,by rw [inj hr'.1],hr'.2⟩

/-- **A fusion is a contraction of the map** and keeps the rows planar. -/
theorem PlanarRows.fuse {nodes : List (List (ℕ × Bool) × S')} (h : PlanarRows (nodes.map Prod.fst))
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (hs : fuseSplit nodes = some (p,x,y,rest)) :
    PlanarRows (((y.1.drop (y.1.idxOf (mate p) + 1) ++ y.1.take (y.1.idxOf (mate p))) ++
      (x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p))) :: rest.map Prod.fst) := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  have well : code.WellFormed := plane.1
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  have permRows : (nodes.map Prod.fst).Perm (x.1 :: y.1 :: rest.map Prod.fst) := by
    simpa using perm.map Prod.fst
  have inX : ∀ q ∈ x.1, ∃ a, port a = q := inRange _ (permRows.symm.subset List.mem_cons_self)
  have inY : ∀ q ∈ y.1, ∃ a, port a = q :=
    inRange _ (permRows.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  have inRest : ∀ r ∈ rest.map Prod.fst, ∀ q ∈ r, ∃ a, port a = q :=
    fun r hr' => inRange r (permRows.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')))
  obtain ⟨a,rfl⟩ := inX p hp
  have hb : port (code.pairing a) = mate (port a) := pair a
  have hq' : port (code.pairing a) ∈ y.1 := hb ▸ hq
  obtain ⟨dL,hdL,mL⟩ := rotate_darts inj inX (rotate_idxOf hp)
  obtain ⟨dR,hdR,mR⟩ := rotate_darts inj inY (rotate_idxOf hq')
  rw [← hb]
  set L := x.1.drop (x.1.idxOf (port a) + 1) ++ x.1.take (x.1.idxOf (port a)) with hL
  set Rr := y.1.drop (y.1.idxOf (port (code.pairing a)) + 1) ++ y.1.take (y.1.idxOf (port (code.pairing a))) with hR
  have hr1 := hr.perm (permRows.map (dartsOf port))
  simp only [List.map_cons] at hr1
  have hr3 : VertexRows code.rotation ((a :: dL) :: (code.pairing a :: dR) :: (rest.map Prod.fst).map (dartsOf port)) :=
    (hr1.rotate_head ⟨_,hdL⟩).rotate_second ⟨_,hdR⟩
  have distinct : ¬(code.rotationPermutation well).SameCycle a (code.pairing a) := by
    intro same
    have hr3' : VertexRows (code.rotationPermutation well) ((a :: dL) :: (code.pairing a :: dR) ::
        (rest.map Prod.fst).map (dartsOf port)) := hr3
    have inRow := mem_row_of_sameCycle hr3' List.mem_cons_self List.mem_cons_self same
    have nd := hr3.nodup
    simp only [List.flatten_cons] at nd
    exact List.disjoint_of_nodup_append nd inRow (List.mem_append_left _ List.mem_cons_self)
  obtain ⟨raw,hraw,hrRaw⟩ := contractEdge_vertexRows code well a hr3
  rcases raw with _ | ⟨r0,rawRest⟩
  · simp at hraw
  simp only [List.map_cons, List.cons.injEq] at hraw
  let embed := code.contractEdgeDart well a
  let port' := port ∘ embed
  have inj' : Function.Injective port' := inj.comp embed.injective
  have h0 : r0.map port' = L ++ Rr := by
    have := congrArg (List.map port) hraw.1
    simp only [List.map_map, List.map_append, mL, mR] at this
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
  have lenL : L.length = dL.length := by rw [← mL, List.length_map]
  have hrot : (r0.rotate dL.length).map port' = Rr ++ L := by
    rw [List.map_rotate, h0, ← lenL, List.rotate_append_length_eq]
  refine ⟨code.contractEdge well a,port',(code.contractEdge_isPlanar_iff well a distinct).mpr plane,inj',
    fun b => ?_,?_,?_⟩
  · show port (embed _) = mate (port (embed b))
    rw [code.contractEdge_pairing well a b]
    exact pair _
  · intro r hr' q hq''
    rcases List.mem_cons.mp hr' with rfl | hr'
    · rw [← hrot] at hq''
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq''
      exact ⟨c,rfl⟩
    · rw [← hRest] at hr'
      obtain ⟨r',_,rfl⟩ := List.mem_map.mp hr'
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq''
      exact ⟨c,rfl⟩
  · have e1 : dartsOf port' (Rr ++ L) = r0.rotate dL.length := by rw [← hrot, dartsOf_map inj']
    have e2 : (rest.map Prod.fst).map (dartsOf port') = rawRest := by
      rw [← hRest, List.map_map]
      conv_rhs => rw [← List.map_id rawRest]
      exact List.map_congr_left fun r _ => dartsOf_map inj' r
    simp only [List.map_cons, e1, e2]
    exact hrRaw.rotate_head ⟨_,rfl⟩

end Moves

end SymPlGH.Record.Direct
