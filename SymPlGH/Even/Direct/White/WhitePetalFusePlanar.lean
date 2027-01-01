module

public import SymPlGH.Even.Direct.Compile.CompilePlanarSteps

@[expose] public section

attribute [local simp] Function.swap

/-!
# The greedy elimination of a plane disk with one boundary port

Section 14: the rows of the nodes of a disk with one boundary port
`b`, closed by an outer row reading the other end of `b`, are the vertex rows of a plane map (`PlanarRows`). A fusion
and a cap of the greedy elimination keep this (`PlanarRows.fuse_open`, `PlanarRows.cap_open`), and while an internal
ribbon remains one of them applies (`PlanarRows.openProgress`). Contracting the boundary ribbon closes the disk; in the
closed rows an adjacent loop is either adjacent in the disk too or the loop around the boundary port, and that loop is
deleted and the argument repeated (`peel_rows`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Rows

/-- The mate of the mate of a port is the port. -/
theorem mate_mate_port (q : ℕ × Bool) : Direct.mate (Direct.mate q) = q := by
  simp [Direct.mate]

section Rotations

/-- A rotation of a list starting at `q` is the rotation at the index of `q`. -/
theorem rotate_idxOf_of_rotate {l : List (ℕ × Bool)} (nd : l.Nodup) {k : ℕ} {q : ℕ × Bool} {t : List (ℕ × Bool)}
    (h : l.rotate k = q :: t) : l.rotate (l.idxOf q) = q :: t := by
  have hq : q ∈ l := List.mem_rotate.mp (by rw [h]; exact List.mem_cons_self)
  have hk : k % l.length < l.length := Nat.mod_lt _ (List.length_pos_of_mem hq)
  have h1 : l[k % l.length]? = some q := by
    rw [← List.head?_rotate hk,List.rotate_mod,h,List.head?_cons]
  obtain ⟨hk',e⟩ := List.getElem?_eq_some_iff.mp h1
  have hidx : l.idxOf q = k % l.length := by rw [← e]; exact nd.idxOf_getElem _ hk'
  rw [hidx,List.rotate_mod,h]

/-- Two ends of a ribbon next to each other in some rotation of a row are adjacent in it. -/
theorem adjacentIn_of_rotate {l : List (ℕ × Bool)} (nd : l.Nodup) {k : ℕ} {q : ℕ × Bool} {t : List (ℕ × Bool)}
    (h : l.rotate k = q :: Direct.mate q :: t) : adjacentIn l q = true := by
  unfold adjacentIn
  rw [rotate_idxOf_of_rotate nd h]
  simp

/-- Consecutive mated ports in a rotation of a row are adjacent in the row. -/
theorem adjacentIn_of_consecutive {l : List (ℕ × Bool)} (nd : l.Nodup) {k : ℕ} {A B : List (ℕ × Bool)}
    {q : ℕ × Bool} (h : l.rotate k = A ++ q :: Direct.mate q :: B) : adjacentIn l q = true := by
  have h2 : l.rotate (k + A.length) = q :: Direct.mate q :: (B ++ A) := by
    rw [← List.rotate_rotate,h,List.rotate_append_length_eq]
    simp
  exact adjacentIn_of_rotate nd h2

end Rotations

section Rows

/-- Plane rows stay plane under a reordering. -/
theorem PlanarRows.perm' {rows rows' : List (List (ℕ × Bool))} (h : PlanarRows rows) (hp : rows.Perm rows') :
    PlanarRows rows' := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  exact ⟨code,port,plane,inj,pair,fun r hr' q hq => inRange r (hp.mem_iff.mpr hr') q hq,hr.perm (hp.map _)⟩

/-- Plane rows stay plane when the first row starts at another port. -/
theorem PlanarRows.rotateHead {r : List (ℕ × Bool)} {rows : List (List (ℕ × Bool))} (h : PlanarRows (r :: rows))
    (k : ℕ) : PlanarRows (r.rotate k :: rows) := by
  obtain ⟨code,port,plane,inj,pair,inRange,hr⟩ := h
  have hin : ∀ q ∈ r, ∃ a, port a = q := inRange r List.mem_cons_self
  have e : dartsOf port (r.rotate k) = (dartsOf port r).rotate k := by
    conv_lhs => rw [← map_dartsOf inj hin]
    rw [← List.map_rotate,dartsOf_map inj]
  refine ⟨code,port,plane,inj,pair,fun r' hr' q hq => ?_,?_⟩
  · rcases List.mem_cons.mp hr' with h1 | h1
    · rw [h1] at hq
      exact hin q (List.mem_rotate.mp hq)
    · exact inRange r' (List.mem_cons_of_mem _ h1) q hq
  · simp only [List.map_cons] at hr ⊢
    rw [e]
    exact hr.rotate_head ⟨k,rfl⟩

variable {S' : Type}

/-- The cap split of nodes whose first row starts with the two ends of a ribbon. -/
theorem capSplit_head (p : ℕ × Bool) (R : List (ℕ × Bool)) (s : S') (rest : List (List (ℕ × Bool) × S')) :
    capSplit ((p :: Direct.mate p :: R,s) :: rest) = some (p,(p :: Direct.mate p :: R,s),rest) := by
  have e1 : extractFirst (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1)) ((p :: Direct.mate p :: R,s) :: rest) =
      some ((p :: Direct.mate p :: R,s),rest) := by
    simp [extractFirst]
  have hpred : capPred ((p :: Direct.mate p :: R,s) :: rest) p = true := by
    unfold capPred
    rw [e1]
    unfold adjacentIn
    simp
  unfold capSplit
  rw [List.flatMap_cons,List.cons_append,List.find?_cons_of_pos hpred]
  simp only [e1]

/-- The fusion split of nodes whose first row starts with a port whose other end is in the second row. -/
theorem fuseSplit_head (p : ℕ × Bool) (W : List (ℕ × Bool)) (s : S') (y : List (ℕ × Bool) × S')
    (rest : List (List (ℕ × Bool) × S')) (hy : Direct.mate p ∈ y.1) :
    fuseSplit ((p :: W,s) :: y :: rest) = some (p,(p :: W,s),y,rest) := by
  have e1 : extractFirst (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1)) ((p :: W,s) :: y :: rest) =
      some ((p :: W,s),y :: rest) := by
    simp [extractFirst]
  have e2 : extractFirst (fun z : List (ℕ × Bool) × S' => decide (Direct.mate p ∈ z.1)) (y :: rest) =
      some (y,rest) := by
    simp [extractFirst,hy]
  have hpred : fusePred ((p :: W,s) :: y :: rest) p = true := by
    unfold fusePred
    rw [e1]
    simp [e2]
  unfold fuseSplit
  rw [List.flatMap_cons,List.cons_append,List.find?_cons_of_pos hpred]
  simp only [e1,e2]

/-- **A cap at two adjacent ends of a row keeps plane rows** (the deletion of an adjacent loop). -/
theorem PlanarRows.capAt {x : List (ℕ × Bool)} {rows : List (List (ℕ × Bool))} (h : PlanarRows (x :: rows))
    {p : ℕ × Bool} {R : List (ℕ × Bool)} (hR : x.rotate (x.idxOf p) = p :: Direct.mate p :: R) :
    PlanarRows (R :: rows) := by
  have h' := h.rotateHead (x.idxOf p)
  rw [hR] at h'
  have hs := capSplit_head p R () (rows.map fun r => (r,()))
  have h'' : PlanarRows ((((p :: Direct.mate p :: R),()) :: rows.map fun r => (r,())).map Prod.fst) := by
    simpa [Function.comp_def] using h'
  have := PlanarRows.cap (R := R) h'' hs (by simp)
  simpa [Function.comp_def] using this

/-- **A fusion along a ribbon between two rows keeps plane rows** (the contraction of an edge). -/
theorem PlanarRows.fuse_at {x y : List (ℕ × Bool)} {rows : List (List (ℕ × Bool))} (h : PlanarRows (x :: y :: rows))
    {p : ℕ × Bool} (hp : p ∈ x) (hq : Direct.mate p ∈ y) :
    PlanarRows (((y.drop (y.idxOf (Direct.mate p) + 1) ++ y.take (y.idxOf (Direct.mate p))) ++
      (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p))) :: rows) := by
  have h' := h.rotateHead (x.idxOf p)
  rw [rotate_idxOf hp] at h'
  have hs := fuseSplit_head p (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p)) () (y,()) (rows.map fun r => (r,())) hq
  have h'' : PlanarRows (((p :: (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p)),()) :: (y,()) ::
      rows.map fun r => (r,())).map Prod.fst) := by
    simpa [Function.comp_def] using h'
  have := PlanarRows.fuse h'' hs
  have e : (p :: (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p))).drop
      ((p :: (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p))).idxOf p + 1) ++
      (p :: (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p))).take
        ((p :: (x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p))).idxOf p) =
      x.drop (x.idxOf p + 1) ++ x.take (x.idxOf p) := by
    simp
  have e' : ((rows.map fun r => (r,())).map Prod.fst) = rows := by simp [Function.comp_def]
  simp only [e,e'] at this
  exact this

/-- **A fusion keeps the rows of a disk, closed by an outer row, plane.** -/
theorem PlanarRows.fuse_open {nodes : List (List (ℕ × Bool) × S')} {o : List (ℕ × Bool)}
    (h : PlanarRows (nodes.map Prod.fst ++ [o])) {p : ℕ × Bool} {x y : List (ℕ × Bool) × S'}
    {rest : List (List (ℕ × Bool) × S')} (hs : fuseSplit nodes = some (p,x,y,rest)) :
    PlanarRows (((y.1.drop (y.1.idxOf (Direct.mate p) + 1) ++ y.1.take (y.1.idxOf (Direct.mate p))) ++
      (x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p))) :: (rest.map Prod.fst ++ [o])) := by
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  have hperm : (nodes.map Prod.fst ++ [o]).Perm (x.1 :: y.1 :: (rest.map Prod.fst ++ [o])) := by
    have := (perm.map Prod.fst).append_right [o]
    simpa using this
  exact (h.perm' hperm).fuse_at hp hq

/-- **A cap keeps the rows of a disk, closed by an outer row, plane.** -/
theorem PlanarRows.cap_open {nodes : List (List (ℕ × Bool) × S')} {o : List (ℕ × Bool)}
    (h : PlanarRows (nodes.map Prod.fst ++ [o])) {p : ℕ × Bool} {x : List (ℕ × Bool) × S'}
    {rest : List (List (ℕ × Bool) × S')} (hs : capSplit nodes = some (p,x,rest)) {R : List (ℕ × Bool)}
    (hR : x.1.rotate (x.1.idxOf p) = p :: Direct.mate p :: R) :
    PlanarRows (R :: (rest.map Prod.fst ++ [o])) := by
  obtain ⟨perm,_,_⟩ := capSplit_spec hs
  have hperm : (nodes.map Prod.fst ++ [o]).Perm (x.1 :: (rest.map Prod.fst ++ [o])) := by
    have := (perm.map Prod.fst).append_right [o]
    simpa using this
  exact (h.perm' hperm).capAt hR

end Rows

section Peel

/-- No two ends of one ribbon are consecutive in the row read as a line. -/
def RowLineFree (W : List (ℕ × Bool)) : Prop := ∀ A B q, W ≠ A ++ q :: Direct.mate q :: B

end Peel

section Open

variable {S' : Type}

end Open

end SymPlGH.Record.Direct
