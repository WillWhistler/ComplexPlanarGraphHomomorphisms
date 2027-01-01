module

public import SymPlGH.Even.Direct.Compile.CompileMoves

/-!
# The greedy planar elimination of a drawing

Lemmas 14.23 and 14.34 with Section 14: the closed expression of
a terminal drawing is obtained by contracting edges between distinct nodes while there are any and
then deleting loops whose two ends are adjacent (the proof of `PlanarElimination.exists_of_isPlanar`,
RecordHierarchy.lean, read as an algorithm).

* `extractFirst`: the first element of a list with a property and the list without it.
* `fuseSplit`, `capSplit`: the first port whose other end lies at another node, and the first port
  whose other end follows it at its node.
* `elimStep`: one fusion if there is one, else one cap, else nothing; `eliminate`: `k` steps.
* `closeNodes`: the tensor product of the node states.
* `compileNodes`: the elimination of a list of nodes, closed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- The first element of a list with a property, and the list without it. -/
def extractFirst {α : Type} (P : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: l => if P a then some (a,l) else (extractFirst P l).map fun q => (q.1,a :: q.2)

/-- Extracting the first member satisfying `P` gives such a member and the rest, up to permutation. -/
theorem extractFirst_spec {α : Type} (P : α → Bool) :
    ∀ {l : List α} {a : α} {rest : List α}, extractFirst P l = some (a,rest) → l.Perm (a :: rest) ∧ P a = true
  | [], _, _, h => by simp [extractFirst] at h
  | b :: l, a, rest, h => by
    unfold extractFirst at h
    by_cases hb : P b = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.Perm.refl _,hb⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨a',rest'⟩,h',rfl,rfl⟩ := h
      obtain ⟨perm,pa⟩ := extractFirst_spec P h'
      exact ⟨(perm.cons b).trans (List.Perm.swap _ _ _),pa⟩

/-- Extraction succeeds when some member satisfies `P`. -/
theorem extractFirst_isSome {α : Type} (P : α → Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → P a = true → (extractFirst P l).isSome
  | [], _, h, _ => by simp at h
  | b :: l, a, h, pa => by
    unfold extractFirst
    by_cases hb : P b = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd pa hb
      · exact extractFirst_isSome P h pa

/-- The other end of a ribbon. -/
abbrev mate (p : ℕ × Bool) : ℕ × Bool := (p.1,!p.2)

/-- The two ends of a ribbon are cyclically adjacent in a row, `p` first. -/
def adjacentIn (row : List (ℕ × Bool)) (p : ℕ × Bool) : Bool :=
  match row.rotate (row.idxOf p) with
  | _ :: q :: _ => q == mate p
  | _ => false

/-- A port adjacent to its mate in a row can be rotated to the front followed by its mate. -/
theorem rotate_of_adjacentIn {row : List (ℕ × Bool)} {p : ℕ × Bool} (hp : p ∈ row) (h : adjacentIn row p = true) :
    ∃ rest, row.rotate (row.idxOf p) = p :: mate p :: rest := by
  unfold adjacentIn at h
  have hr := rotate_idxOf hp
  split at h
  · rename_i a q t heq
    simp only [beq_iff_eq] at h
    subst h
    rw [heq] at hr
    simp only [List.cons.injEq] at hr
    obtain ⟨rfl,_⟩ := hr
    exact ⟨t,heq⟩
  · exact absurd h (by simp)

variable {S' : Type}

/-- A port whose other end lies at another node. -/
def fusePred (nodes : List (List (ℕ × Bool) × S')) (p : ℕ × Bool) : Bool :=
  match extractFirst (fun x => decide (p ∈ x.1)) nodes with
  | some (_,rest) => (extractFirst (fun x => decide (mate p ∈ x.1)) rest).isSome
  | none => false

/-- The first port of the rows whose other end lies at another node: the port, its node, the node
of the other end and the remaining nodes. -/
def fuseSplit (nodes : List (List (ℕ × Bool) × S')) :
    Option ((ℕ × Bool) × (List (ℕ × Bool) × S') × (List (ℕ × Bool) × S') × List (List (ℕ × Bool) × S')) :=
  match (nodes.flatMap Prod.fst).find? (fusePred nodes) with
  | some p =>
    match extractFirst (fun x => decide (p ∈ x.1)) nodes with
    | some (x,rest) =>
      match extractFirst (fun x => decide (mate p ∈ x.1)) rest with
      | some (y,rest') => some (p,x,y,rest')
      | none => none
    | none => none
  | none => none

/-- A port whose other end follows it at its node. -/
def capPred (nodes : List (List (ℕ × Bool) × S')) (p : ℕ × Bool) : Bool :=
  match extractFirst (fun x => decide (p ∈ x.1)) nodes with
  | some (x,_) => adjacentIn x.1 p
  | none => false

/-- The first port of the rows whose other end follows it at its node: the port, its node and the
remaining nodes. -/
def capSplit (nodes : List (List (ℕ × Bool) × S')) :
    Option ((ℕ × Bool) × (List (ℕ × Bool) × S') × List (List (ℕ × Bool) × S')) :=
  match (nodes.flatMap Prod.fst).find? (capPred nodes) with
  | some p =>
    match extractFirst (fun x => decide (p ∈ x.1)) nodes with
    | some (x,rest) => some (p,x,rest)
    | none => none
  | none => none

/-- A fusion split gives two nodes holding a port and its mate, and the rest, up to permutation. -/
theorem fuseSplit_spec {nodes : List (List (ℕ × Bool) × S')} {p : ℕ × Bool}
    {x y : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (h : fuseSplit nodes = some (p,x,y,rest)) :
    nodes.Perm (x :: y :: rest) ∧ p ∈ x.1 ∧ mate p ∈ y.1 := by
  unfold fuseSplit at h
  split at h
  · split at h
    · rename_i x' rest' hx
      split at h
      · rename_i y' rest'' hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        obtain ⟨p1,m1⟩ := extractFirst_spec _ hx
        obtain ⟨p2,m2⟩ := extractFirst_spec _ hy
        exact ⟨p1.trans (p2.cons _),by simpa using m1,by simpa using m2⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A cap split gives a node holding two adjacent mates, and the rest, up to permutation. -/
theorem capSplit_spec {nodes : List (List (ℕ × Bool) × S')} {p : ℕ × Bool}
    {x : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (h : capSplit nodes = some (p,x,rest)) :
    nodes.Perm (x :: rest) ∧ p ∈ x.1 ∧ adjacentIn x.1 p = true := by
  unfold capSplit at h
  split at h
  · rename_i q hq
    split at h
    · rename_i x' rest' hx
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      obtain ⟨p1,m1⟩ := extractFirst_spec _ hx
      have found := List.find?_some hq
      simp only [capPred, hx] at found
      exact ⟨p1,by simpa using m1,found⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A port of one node lies in no other node. -/
theorem not_mem_rest {nodes : List (List (ℕ × Bool) × S')} (nd : (nodes.flatMap Prod.fst).Nodup)
    {x : List (ℕ × Bool) × S'} {l : List (List (ℕ × Bool) × S')} (perm : nodes.Perm (x :: l))
    {p : ℕ × Bool} (hp : p ∈ x.1) : ∀ z ∈ l, p ∉ z.1 := by
  have nd' := (List.Perm.flatMap_right Prod.fst perm).nodup_iff.mp nd
  rw [List.flatMap_cons] at nd'
  intro z hz hpz
  exact List.disjoint_of_nodup_append nd' hp (List.mem_flatMap.mpr ⟨z,hz,hpz⟩)

/-- Extracting two nodes holding the same port gives the same node and the same rest. -/
theorem extract_eq_of_mem {nodes : List (List (ℕ × Bool) × S')} (nd : (nodes.flatMap Prod.fst).Nodup)
    {x x' : List (ℕ × Bool) × S'} {l l' : List (List (ℕ × Bool) × S')}
    (perm : nodes.Perm (x :: l)) (perm' : nodes.Perm (x' :: l')) {p : ℕ × Bool} (hp : p ∈ x.1) (hp' : p ∈ x'.1) :
    x' = x ∧ l'.Perm l := by
  have mem : x' ∈ x :: l := perm.subset (perm'.symm.subset List.mem_cons_self)
  rcases List.mem_cons.mp mem with h | h
  · subst h
    exact ⟨rfl,(perm'.symm.trans perm).cons_inv⟩
  · exact absurd hp' (not_mem_rest nd perm hp x' h)

/-- Without a fusion, the two ends of every ribbon lie at one node. -/
theorem fuseSplit_none {nodes : List (List (ℕ × Bool) × S')} (h : fuseSplit nodes = none)
    (nd : (nodes.flatMap Prod.fst).Nodup)
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (perm : nodes.Perm (x :: y :: rest)) (hp : p ∈ x.1) (hq : mate p ∈ y.1) : False := by
  unfold fuseSplit at h
  split at h
  · rename_i q hq'
    have found := List.find?_some hq'
    split at h
    · rename_i x' rest' hx
      split at h
      · exact absurd h (by simp)
      · rename_i hy
        simp only [fusePred, hx] at found
        rw [hy] at found
        exact absurd found (by simp)
    · rename_i hx
      have qmem : q ∈ nodes.flatMap Prod.fst := List.mem_of_find?_eq_some hq'
      obtain ⟨z,hz,hqz⟩ := List.mem_flatMap.mp qmem
      have := extractFirst_isSome (fun x => decide (q ∈ x.1)) hz (by simpa using hqz)
      rw [hx] at this
      exact absurd this (by simp)
  · rename_i none'
    have pmem : p ∈ nodes.flatMap Prod.fst :=
      List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩
    have := List.find?_eq_none.mp none' p pmem
    have some' := extractFirst_isSome (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1))
      (perm.symm.subset List.mem_cons_self) (by simpa using hp)
    cases hx : extractFirst (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1)) nodes with
    | none => rw [hx] at some'; exact absurd some' (by simp)
    | some q =>
      obtain ⟨x',rest'⟩ := q
      obtain ⟨perm',hx'⟩ := extractFirst_spec _ hx
      obtain ⟨rfl,lperm⟩ := extract_eq_of_mem nd perm perm' hp (by simpa using hx')
      simp only [fusePred, hx] at this
      apply this
      exact extractFirst_isSome _ (lperm.symm.subset List.mem_cons_self) (by simpa using hq)

/-- Without a cap, no ribbon has adjacent ends at one node. -/
theorem capSplit_none {nodes : List (List (ℕ × Bool) × S')} (h : capSplit nodes = none)
    (nd : (nodes.flatMap Prod.fst).Nodup)
    {p : ℕ × Bool} {x : List (ℕ × Bool) × S'} {rest : List (List (ℕ × Bool) × S')}
    (perm : nodes.Perm (x :: rest)) (hp : p ∈ x.1) (adj : adjacentIn x.1 p = true) : False := by
  unfold capSplit at h
  split at h
  · rename_i q hq'
    split at h
    · exact absurd h (by simp)
    · rename_i hx
      have qmem : q ∈ nodes.flatMap Prod.fst := List.mem_of_find?_eq_some hq'
      obtain ⟨z,hz,hqz⟩ := List.mem_flatMap.mp qmem
      have := extractFirst_isSome (fun x => decide (q ∈ x.1)) hz (by simpa using hqz)
      rw [hx] at this
      exact absurd this (by simp)
  · rename_i none'
    have pmem : p ∈ nodes.flatMap Prod.fst :=
      List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩
    have := List.find?_eq_none.mp none' p pmem
    have some' := extractFirst_isSome (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1))
      (perm.symm.subset List.mem_cons_self) (by simpa using hp)
    cases hx : extractFirst (fun z : List (ℕ × Bool) × S' => decide (p ∈ z.1)) nodes with
    | none => rw [hx] at some'; exact absurd some' (by simp)
    | some q =>
      obtain ⟨x',rest'⟩ := q
      obtain ⟨perm',hx'⟩ := extractFirst_spec _ hx
      obtain ⟨rfl,_⟩ := extract_eq_of_mem nd perm perm' hp (by simpa using hx')
      simp only [capPred, hx] at this
      exact this adj

end SymPlGH.Record.Direct
