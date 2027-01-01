module

public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import SymPlGH.Reduction.FiniteInterpolation
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.RationalNaturalCast
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The spin polynomial of the named planar Potts source

Each undirected edge is represented by its numerically smaller dart.
For a rotation-invariant three-state assignment, a monochromatic edge
contributes `1 + X`; another edge contributes `1`. At `X = -1` the
polynomial counts proper three-colourings exactly.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Statement
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Polynomial

/-- Select one dart of each undirected edge. -/
def planarPottsEdgeRepresentatives (code : MapCode) :
    Finset (Fin code.dartCount) :=
  Finset.univ.filter (fun dart => dart < code.pairing dart)

/-- Recover the natural counting answer from the rational interpolation
machine. The rational result is an integer on correct oracle answers. -/
noncomputable def planarPottsNaturalRecovery :
    Program (List ℚ) ℕ
      (listBitEncoding ratBitEncoding) natBitEncoding :=
  rationalNumeratorToNatural.comp lagrangeNegOneRecovery

/-- The natural recovery is the numerator of the Lagrange recovery at `-1`. -/
@[simp] theorem planarPottsNaturalRecovery_run
    (answers : List ℚ) :
    planarPottsNaturalRecovery.run answers =
      (lagrangeNegOneRecovery.run answers).num.toNat :=
  rfl

/-- Convert a list of natural Potts-temperature answers to rational
coordinates and run the certified interpolation recovery. -/
noncomputable def planarPottsNaturalAnswerRecovery :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding) natBitEncoding :=
  planarPottsNaturalRecovery.comp
    (mapFramedList naturalToRational)

/-- The natural answer recovery casts the answers and recovers. -/
@[simp] theorem planarPottsNaturalAnswerRecovery_run
    (answers : List ℕ) :
    planarPottsNaturalAnswerRecovery.run answers =
      planarPottsNaturalRecovery.run
        (answers.map fun answer : ℕ => (answer : ℚ)) := by
  change planarPottsNaturalRecovery.run
      ((mapFramedList naturalToRational).run answers) = _
  rw [mapFramedList_run]
  rfl

/-- A denser sample schedule uses one sample per bit of the public map
word, plus one. It pays for every generated query by a physical input bit,
while still exceeding the polynomial's edge degree. -/
def planarPottsWordSampleCount (input : PlanarPottsInput) : ℕ :=
  3 * (encodePlanarPottsInput input).length + 1

end SymPlGH.Problem
