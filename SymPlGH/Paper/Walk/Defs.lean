module

public import SymPlGH.Hardness.Sorted.ThreadStart

/-!
# The walk on the plane map: the gadget, the states and the moves

A plane map is recorded by two permutations of its darts: the rotation
`σ = T.left`, whose cycles are the vertices, and the pairing `α = T.right`,
which exchanges the two darts of an edge. The faces are the cycles of
`φ = σ α` (`ThreadFace.phi`); the corner after a dart `z` is recorded by the
dart `σ z`.

A gadget (`Gadget`) is a connected plane bipartite map: the rows are the
left vertices, the column vertices the right ones, and every edge joins a
row and a column vertex. Every edge has a kind (`sg`: `true` an edge, `false`
a conjugate edge). Two darts `d₀`, `d₂` at two different rows `x₁`, `x₂`
have their corners on one face (the outer face of a drawing in which that
face is outside).

The walk (`State.move`) stands at the corner after its entering dart `d`,
at the row `a`. It leaves by the next solid dart `e` after `d` (inserted
equalities are drawn by dotted darts, which are skipped: `nextSolid`),
arrives at a column vertex by `t = α e`, and turns to the solid dart `f`
before `t` (`prevSolid`). If `f = t` the column vertex has no other edge
and the walk returns by the same edge (a pass): the new entering dart is
`e`. Otherwise the walk makes a step at the corner `(f, t)`: the map becomes
`ThreadMap.stage T d b₋` (the split of the column vertex with an inserted
equality, the new row `r'`, the edges of the last row `r` of the thread
and of `r'`, and the inserted equality from `r` to `a`), and the new
entering dart is `α f`, at the row `a'`. The walk ends when, after at least
one step, it stands at the corner of `d₀` or of `d₂` again (`State.Ended`).

The darts of the map after a step are the old darts (`Sum.inl`) and twelve
new ones (`Sum.inr`); every dart that the state records is carried along.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Walk

open SymPlGH.Source SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.ThreadMap (stage tOf fOf xOf nd)

/-! ### Solid darts -/

section Solid

variable {D : Type} [Fintype D] [DecidableEq D]

open Classical in
/-- The first solid dart after `z` at its vertex (the rotation with the
dotted darts skipped); `z` itself if the vertex has no solid dart. -/
def nextSolid (T : PermutationSystem D) (isK : D → Bool) (z : D) : D :=
  if h : ∃ k, 0 < k ∧ isK ((T.left ^ k) z) = true then (T.left ^ Nat.find h) z else z

open Classical in
/-- The last solid dart before `z` at its vertex. -/
def prevSolid (T : PermutationSystem D) (isK : D → Bool) (z : D) : D :=
  if h : ∃ k, 0 < k ∧ isK ((T.left.symm ^ k) z) = true then (T.left.symm ^ Nat.find h) z else z

/-- If the dart after `z` is solid, it is the next solid dart. -/
theorem nextSolid_eq {T : PermutationSystem D} {isK : D → Bool} {z : D}
    (h : isK (T.left z) = true) : nextSolid T isK z = T.left z := by
  classical
  have hex : ∃ k, 0 < k ∧ isK ((T.left ^ k) z) = true := ⟨1, by omega, by simpa using h⟩
  unfold nextSolid
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have h1 : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨by omega, by simpa using h⟩
  have h0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  rw [show Nat.find hex = 1 by omega, pow_one]

/-- If the dart before `z` is solid, it is the last solid dart before `z`. -/
theorem prevSolid_eq {T : PermutationSystem D} {isK : D → Bool} {z : D}
    (h : isK (T.left.symm z) = true) : prevSolid T isK z = T.left.symm z := by
  classical
  have hex : ∃ k, 0 < k ∧ isK ((T.left.symm ^ k) z) = true := ⟨1, by omega, by simpa using h⟩
  unfold prevSolid
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have h1 : Nat.find hex ≤ 1 := Nat.find_min' hex ⟨by omega, by simpa using h⟩
  have h0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  rw [show Nat.find hex = 1 by omega, pow_one]

end Solid

/-! ### The gadget -/

/-- **A plane connected gadget with two chosen corners**: a connected plane
bipartite map with the kinds of its edges, and two darts `d₀`, `d₂` at two
different rows `x₁`, `x₂` whose corners lie on one face. -/
structure Gadget where
  /-- The darts. -/
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  /-- The rotation (`left`) and the pairing (`right`). -/
  T : PermutationSystem D
  /-- The darts at rows. -/
  row : D → Bool
  /-- The kind of the edge of a dart: an edge (`true`) or a conjugate edge. -/
  sg : D → Bool
  plane : T.planarEulerMeasure = 0
  inv : Function.Involutive T.right
  fix : ∀ z, T.right z ≠ z
  hrow : ∀ z, row (T.left z) = row z
  hbip : ∀ z, row (T.right z) = !row z
  hsg : ∀ z, sg (T.right z) = sg z
  conn : ThreadConn.Conn T
  /-- The darts of the chosen corners of `x₁` and `x₂`. -/
  d0 : D
  d2 : D
  hd0 : row d0 = true
  hd2 : row d2 = true
  hx : ¬ T.left.SameCycle d0 d2
  hface : (ThreadFace.phi T).SameCycle (T.left d0) (T.left d2)

attribute [instance] Gadget.fin Gadget.dec

/-! ### The states of the walk -/

/-- The darts of one step at the column vertex `c` split at the corner
`(f, t)`: at the new column vertex `c*` the darts `t`, `A` (the edge to `r`)
and `A'` (the edge to `r'`), `f`, and the dotted dart `j` of the inserted
equality to `c`; at `c` the new darts `B` (the edge to `r`) and `B'` (the
edge to `r'`); `fz` records that `c` was itself a new column vertex. -/
structure Cst (D : Type) where
  t : D
  A : D
  A' : D
  f : D
  j : D
  B : D
  B' : D
  fz : Bool

/-- The darts of a step, carried to a larger map. -/
def Cst.map {D E : Type} (g : D → E) (c : Cst D) : Cst E :=
  ⟨g c.t, g c.A, g c.A', g c.f, g c.j, g c.B, g c.B', c.fz⟩

/-- **A state of the walk**: the current map with its rows, the origins of
its darts in the gadget, its solid darts and the kinds of its edges; the
last solid dart `b₋` of the last row of the thread (none before the first
step); the entering dart; the darts `d₀`, `d₂` of the chosen corners; the
number of steps made; the entering darts of the moves made so far (the last
first); whether a column vertex was passed before the first step; a dart of
the first row `r₀` of the thread and the dotted dart of the inserted
equality from `r₀` to `x₁`, at `x₁` (once the first step is made); the
entering darts of the steps made so far; and the darts of the steps, in the
order of the steps. -/
structure State (D₀ : Type) where
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  T : PermutationSystem D
  row : D → Bool
  o : D → D₀
  isK : D → Bool
  sg : D → Bool
  bm : Option D
  d : D
  d0 : D
  d2 : D
  steps : ℕ
  past : List D
  prePass : Bool
  r0 : Option D
  w21 : Option D
  staged : List D
  cst : List (Cst D)

attribute [instance] State.fin State.dec

namespace State

variable {D₀ : Type}

/-- The walk has ended: after at least one step it stands at the corner of
`d₀` or of `d₂`. -/
def Ended (s : State D₀) : Prop := 1 ≤ s.steps ∧ (s.d = s.d0 ∨ s.d = s.d2)

instance (s : State D₀) : Decidable s.Ended := by unfold Ended; infer_instance

/-- The next solid dart after the entering dart: the edge by which the walk
leaves the row. -/
def e (s : State D₀) : s.D := nextSolid s.T s.isK s.d

/-- The dart `t = α e` by which the walk arrives at the column vertex. -/
def t (s : State D₀) : s.D := s.T.right s.e

/-- The solid dart `f` before `t` at the column vertex. -/
def f (s : State D₀) : s.D := prevSolid s.T s.isK s.t

/-- The move is a pass: the column vertex has no solid dart but `t`. -/
def IsPass (s : State D₀) : Prop := s.f = s.t

instance (s : State D₀) : Decidable s.IsPass := by unfold IsPass; infer_instance

/-- The state after a pass. -/
def pass (s : State D₀) : State D₀ :=
  { s with d := s.e, past := s.d :: s.past, prePass := s.prePass || decide (s.steps = 0) }

/-- The darts of the step at the corner `(f, t)`, in the map after it. -/
def newCst (s : State D₀) : Cst (s.D ⊕ (Fin 6 × Bool)) :=
  ⟨.inl s.t, nd 2 false, nd 4 false, .inl s.f, nd 0 true, nd 1 false, nd 5 false,
    decide (∃ c ∈ s.cst, s.T.left.SameCycle s.t c.j)⟩

/-- The state after a step at the corner `(f, t)`. -/
def step (s : State D₀) : State D₀ where
  D := s.D ⊕ (Fin 6 × Bool)
  T := stage s.T s.d s.bm
  row := ThreadWalk.newRow s.row
  o := ThreadWalk.newO s.T s.d s.o
  isK := ThreadParts.newK s.isK
  sg := ThreadParts.newSg s.T s.d s.sg
  bm := some (nd 5 true)
  d := .inl (s.T.right s.f)
  d0 := .inl s.d0
  d2 := .inl s.d2
  steps := s.steps + 1
  past := (s.d :: s.past).map Sum.inl
  prePass := s.prePass
  r0 := some (s.r0.elim (nd 1 true) Sum.inl)
  w21 := some (s.w21.elim (nd 3 false) Sum.inl)
  staged := (s.d :: s.staged).map Sum.inl
  cst := s.cst.map (Cst.map Sum.inl) ++ [s.newCst]

/-- **One move of the walk**: nothing once it has ended; otherwise a pass
or a step. -/
def move (s : State D₀) : State D₀ :=
  if s.Ended then s else if s.IsPass then s.pass else s.step

end State

/-- The state at the start: the gadget, every dart its own origin and
solid, the walk entering `x₁` by `d₀`. -/
def start (G : Gadget) : State G.D where
  D := G.D
  T := G.T
  row := G.row
  o := id
  isK := fun _ => true
  sg := G.sg
  bm := none
  d := G.d0
  d0 := G.d0
  d2 := G.d2
  steps := 0
  past := []
  prePass := false
  r0 := none
  w21 := none
  staged := []
  cst := []

/-- The state of the walk after `n` moves. -/
def walk (G : Gadget) (n : ℕ) : State G.D := State.move^[n] (start G)

end SymPlGH.Paper.Walk
