module

public import SymPlGH.Problem.Counting.CountingExactThreeCNF

/-!
# The parsimonious positive one-in-three NOR-EQV gate

Barbanchon, Appendix B, uses three positive one-in-three clauses
`(x,i,n)`, `(y,j,n)`, and `(e,i,j)`. For each input pair `(x,y)` these
clauses have exactly one extension to `(e,n,i,j)`; the outputs compute
`e = (x = y)` and `n = ¬(x ∨ y)`. This small semantic component is a
prerequisite for the paper's parsimonious SAT-to-planar-one-in-three
conversion. Planar placement and public-word printing are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

/-- A positive clause with exactly one true literal occurrence. -/
def OneInThree (a b c : Bool) : Prop :=
  a.toNat + b.toNat + c.toNat = 1

instance (a b c : Bool) : Decidable (OneInThree a b c) := by
  unfold OneInThree
  infer_instance

/-- Auxiliary variables and outputs of the three-clause gadget. -/
structure NorEqvWitness where
  e : Bool
  n : Bool
  i : Bool
  j : Bool
deriving DecidableEq, Fintype

/-- The three positive one-in-three clauses in the exact order used by
the planar gadget. -/
def NorEqvValid (x y : Bool) (w : NorEqvWitness) : Prop :=
  OneInThree x w.i w.n ∧
    OneInThree y w.j w.n ∧
    OneInThree w.e w.i w.j

instance (x y : Bool) (w : NorEqvWitness) :
    Decidable (NorEqvValid x y w) := by
  unfold NorEqvValid
  infer_instance

/-- The only possible extension for a fixed input pair. -/
def norEqvWitness (x y : Bool) : NorEqvWitness where
  e := x == y
  n := !(x || y)
  i := !x && y
  j := x && !y

/-- The three one-in-three clauses force the canonical auxiliary and
output values, even for the two equal-input cases. -/
theorem norEqvValid_iff (x y : Bool) (w : NorEqvWitness) :
    NorEqvValid x y w ↔ w = norEqvWitness x y := by
  rcases w with ⟨e, n, i, j⟩
  cases x <;> cases y <;> cases e <;> cases n <;>
    cases i <;> cases j <;> decide

/-- A complete local state records its two inputs and witness values. -/
structure NorEqvState where
  x : Bool
  y : Bool
  witness : NorEqvWitness
deriving DecidableEq, Fintype

/-- The state satisfies the NOR-EQV gate. -/
def NorEqvState.Valid (state : NorEqvState) : Prop :=
  NorEqvValid state.x state.y state.witness

instance (state : NorEqvState) : Decidable state.Valid :=
  inferInstanceAs (Decidable (NorEqvValid state.x state.y state.witness))

end SymPlGH.Problem
