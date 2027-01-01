module

public import PlanarHom.FisherIncidenceOrdering
public import SymPlGH.Source.AdjacentPortMatching

/-!
# Even port rows for charged curve routing

Add one boundary edge at each original vertex of odd degree.
The new internal endpoint is placed after its original ordered
row. Each original endpoint occurrence keeps its identity,
including both ends of a loop.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.IncidenceOrdering

open SymPlGH.Diagram SymPlGH.Source
open scoped Classical

variable {v : ℕ} {E : Type*} [Fintype E] {G : MultiGraph (Fin v) E}
  (ordering : G.IncidenceOrdering)

/-- The original vertices receiving one new boundary edge. -/
abbrev OddVertex := {x : Fin v // ordering.degree x % 2 = 1}

/-- Both ends of every original and added edge. -/
abbrev ExpandedDart := (E ⊕ ordering.OddVertex) × Bool

/-- Index original and added dart occurrences once. -/
def expandedDartNumber : ordering.ExpandedDart ≃ Fin (Fintype.card ordering.ExpandedDart) :=
  Fintype.equivFin _

/-- The new boundary positions are numbered by the corresponding
original odd vertices. -/
def oddVertexNumber : ordering.OddVertex ≃ Fin (Fintype.card ordering.OddVertex) :=
  Fintype.equivFin _

/-- The new port row is even, with at most one added slot. -/
def expandedArity (x : Fin v) : ℕ := ordering.degree x + ordering.degree x % 2

omit [Fintype E] in
/-- Every vertex has even arity in the odd boundary expansion. -/
theorem expandedArity_even (x : Fin v) : ordering.expandedArity x % 2 = 0 := by
  unfold expandedArity
  omega

def expandedAttach :
    ordering.ExpandedDart → Fin v ⊕ Fin (Fintype.card ordering.OddVertex)
  | (.inl e, side) => .inl (G.dartVertex (e,side))
  | (.inr odd, false) => .inl odd.val
  | (.inr odd, true) => .inr (ordering.oddVertexNumber odd)

def expandedPort (x : Fin v) (i : Fin (ordering.expandedArity x)) : ordering.ExpandedDart :=
  if old : i.val < ordering.degree x then
    let actual := ordering.atVertex x ⟨i.val,old⟩
    (.inl actual.val.1,actual.val.2)
  else
    let positive : ordering.degree x % 2 = 1 := by
      have bound : i.val < ordering.degree x + (ordering.degree x % 2) := i.isLt
      have modSmall : ordering.degree x % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    (.inr ⟨x,positive⟩,false)

set_option backward.isDefEq.respectTransparency false in
omit [Fintype E] in
private theorem expandedPort_old (x : Fin v) (i : Fin (ordering.degree x)) :
    ordering.expandedPort x (Fin.castAdd (ordering.degree x % 2) i) =
      (.inl (ordering.atVertex x i).val.1,(ordering.atVertex x i).val.2) := by
  have bound : (Fin.castAdd (ordering.degree x % 2) i).val < ordering.degree x := i.isLt
  unfold expandedPort
  rw [dite_eq_left bound]
  rfl

def addedPort (x : ordering.OddVertex) : Fin (ordering.expandedArity x.val) :=
  ⟨ordering.degree x.val,by
    unfold expandedArity
    rw [x.property]
    exact Nat.lt_succ_self _⟩

set_option backward.isDefEq.respectTransparency false in
omit [Fintype E] in
private theorem expandedPort_added (x : ordering.OddVertex) :
    ordering.expandedPort x.val (ordering.addedPort x) = (.inr x,false) := by
  have bound : ¬ (ordering.addedPort x).val < ordering.degree x.val := Nat.lt_irrefl _
  unfold expandedPort
  rw [dite_eq_right bound]

/-- The original shape with a literal new half-edge pair for
each odd vertex. The new external endpoint is an ordered boundary flag. -/
def oddBoundaryShape : ShapeCode where
  flag_count := Fintype.card ordering.ExpandedDart
  vertexCount := v
  boundaryCount := Fintype.card ordering.OddVertex
  attach i := ordering.expandedAttach (ordering.expandedDartNumber.symm i)
  pairing i := let dart := ordering.expandedDartNumber.symm i
               ordering.expandedDartNumber (dart.1,! dart.2)
  arity := ordering.expandedArity
  portFlag x i := ordering.expandedDartNumber (ordering.expandedPort x i)
  boundaryFlag i := ordering.expandedDartNumber (.inr (ordering.oddVertexNumber.symm i),true)
  circles := 0

/-- The old ordered interval contains its original incidences in place. -/
theorem oddBoundaryShape_portFlag_old (x : Fin v) (i : Fin (ordering.degree x)) :
    ordering.oddBoundaryShape.portFlag x (Fin.castAdd (ordering.degree x % 2) i) =
      ordering.expandedDartNumber (.inl (ordering.atVertex x i).val.1,(ordering.atVertex x i).val.2) :=
  congrArg ordering.expandedDartNumber (ordering.expandedPort_old x i)

/-- An odd row has one added incidence at its last port. -/
theorem oddBoundaryShape_portFlag_last (x : ordering.OddVertex) :
    ordering.oddBoundaryShape.portFlag x.val ⟨ordering.degree x.val,(ordering.addedPort x).isLt⟩ =
      ordering.expandedDartNumber (.inr x,false) :=
  congrArg ordering.expandedDartNumber (ordering.expandedPort_added x)

/-- The pairing of the odd boundary shape sends the number of an expanded dart to the number of the
    same dart with its flag negated. -/
theorem oddBoundaryShape_pairing_at (dart : ordering.ExpandedDart) :
    ordering.oddBoundaryShape.pairing (ordering.expandedDartNumber dart) =
      ordering.expandedDartNumber (dart.1,! dart.2) := by
  change ordering.expandedDartNumber
    ((ordering.expandedDartNumber.symm (ordering.expandedDartNumber dart)).1,
      !(ordering.expandedDartNumber.symm (ordering.expandedDartNumber dart)).2) = _
  rw [Equiv.symm_apply_apply]

/-- The boundary flag of the odd boundary shape at the number of an odd vertex `x` is the number of
    the expanded dart `(inr x, true)`. -/
theorem oddBoundaryShape_boundaryFlag_number (x : ordering.OddVertex) :
    ordering.oddBoundaryShape.boundaryFlag (ordering.oddVertexNumber x) =
      ordering.expandedDartNumber (.inr x,true) := by
  change ordering.expandedDartNumber (.inr (ordering.oddVertexNumber.symm (ordering.oddVertexNumber x)),true) = _
  rw [Equiv.symm_apply_apply]

/-- Consecutive pairs start the noncrossing routing in every
expanded local port row. -/
def initialOddBoundaryPairing : FixedPortPairing ordering.oddBoundaryShape :=
  FixedPortPairing.adjacent ordering.oddBoundaryShape ordering.expandedArity_even

end PlanarHom.MultiGraph.IncidenceOrdering
