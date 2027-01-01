module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteBody
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLeaf

/-!
# Native local table at every positive even site degree

An actual charged root prepares the original fine colour and its
class vector. Repeated adjacent splits feed a fixed signed arm
and the two physical legs of each matrix leaf. The coefficient
of an original colour contains the root phase and all local scales
before the marked input weights are summed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open Matrix
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {site target : Bool} {grade p leaf : R.PortCurrent}

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

/-- The expanded physical pins of one signed-arm and leaf pair. -/
def checkerboardAtomPins (signed row col : Colour) : Fin 3 → Colour :=
  Fin.append one[signed] (Fin.append one[row] one[col])

/-- The fine-colour factor is a literal coordinate. The class
vector may have support on several physical colours. -/
def checkerboardWorkState (classVector : PortState P 1) (x : Colour) : PortState P 2 :=
  appendState classVector (portDelta one[x])

variable
  (arm : MarkedRectangularOperator R one[site] one[site] one[grade] one[grade])
  (unit : MarkedRectangularOperator R one[site] one[site] one[0] one[0])
  (primal : MarkedRectangularOperator R one[site] one[target] one[p] one[leaf])
  (dual : MarkedRectangularOperator R one[site] one[target] one[-p] one[-leaf])

/-- Place the existing primal/dual leaf next to the signed arm,
preserving the full native class input. -/
def nativeCheckerboardSiteHead : CheckerboardSiteHead (R := R) site target grade leaf :=
  arm.parallel (nativeCheckerboardLeaf unit primal dual)

/-- The checkerboard site head acts on a work state at a site colour `x` as the arm action at the
    signed colour times the unit scale times the primal and dual tables read at `x`. -/
theorem act_nativeCheckerboardSiteHead (scale : P.field.K)
    (unitRead : ∀ x z : Colour, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = site then scale else 0)
    (classVector : PortState P 1) (x signed row col : Colour) (typed : shoreSide x = site) :
    (nativeCheckerboardSiteHead arm unit primal dual).act (checkerboardWorkState classVector x)
      (checkerboardAtomPins signed row col) =
      arm.act classVector one[signed] *
        (scale * (primal.table one[row] one[x] * dual.table one[col] one[x])) := by
  change (arm.parallel (nativeCheckerboardLeaf unit primal dual)).act
    (appendState classVector (portDelta one[x]))
    (Fin.append one[signed] (Fin.append one[row] one[col])) = _
  rw [act_parallel,appendState_at,act_portDelta]
  exact congrArg (fun z => arm.act classVector one[signed] * z)
    (table_nativeCheckerboardLeaf unit primal dual scale unitRead x row col typed)

variable (steps : ∀ k, CheckerboardSiteSplit (R := R) site grade k) (n : ℕ)
variable (root : MarkedRectangularOperator R one[site] (checkerboardTailShore site)
  one[checkerboardWorkCurrent grade n] (checkerboardTailCurrent grade n))

end SymPlGH.TwoSorted.MarkedRectangularOperator
