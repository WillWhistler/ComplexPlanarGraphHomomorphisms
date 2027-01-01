module

public import SymPlGH.Problem.BlackFace.BlackFacePrintedLeftPairs
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteNamedSlots

/-!
# Match the native local read to the printed checkerboard slots

The right printed row pairs an arm and a leaf at one old dart.
The left printed row pairs an arm with its cyclic successor.
Both layouts pass their exact physical flags to the same
native class-vector table and preserve every scalar factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted

variable (input : PlaneInput)

/-- The printed arm corners of a site. -/
abbrev CheckerboardPrintedArms (v : PublicExteriorSite input) :=
  CheckerboardSiteCorners input v (shoreSide v)

/-- The printed leaf corners of a site. -/
abbrev CheckerboardPrintedLeaves (v : PublicExteriorSite input) :=
  CheckerboardSiteCorners input v true

variable (well : (publicBlockFaceMap input).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)

/-- Exact adjacency pairing of the printed signed arms and
the printed black leaves at a site on either shore. -/
def checkerboardPrintedArmLeafPair (v : PublicExteriorSite input) :
    CheckerboardPrintedArms input v ≃ CheckerboardPrintedLeaves input v := by
  cases v with
  | inl v => exact checkerboardSiteWhiteBlackNext input well success (.inl v)
  | inr v => exact Equiv.refl _

/-- In the printed site row of a left vertex, the cyclic successor of an arm is the leaf of its
    printed arm leaf pair. -/
theorem checkerboardPrintedArmLeafPair_left (v : Fin input.val.leftVertices)
    (d : CheckerboardPrintedArms input (.inl v)) :
    (checkerboardPrintedSiteRow input (.inl v)).formPerm (checkerboardArmAt input d.val) =
      checkerboardLeafAt input (checkerboardPrintedArmLeafPair input well success (.inl v) d).val :=
  checkerboardPrintedLeftSite_arm_next input well success v d

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {target : Bool} {grade p leaf : R.PortCurrent}
variable (v : PublicExteriorSite input)

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

variable
  (arm : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[grade] one[grade])
  (unit : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[0] one[0])
  (primal : MarkedRectangularOperator R one[shoreSide v] one[target] one[p] one[leaf])
  (dual : MarkedRectangularOperator R one[shoreSide v] one[target] one[-p] one[-leaf])
  (steps : ∀ k, CheckerboardSiteSplit (R := R) (shoreSide v) grade k) (n : ℕ)
  (root : MarkedRectangularOperator R one[shoreSide v] (checkerboardTailShore (shoreSide v))
    one[checkerboardWorkCurrent grade n] (checkerboardTailCurrent grade n))

end SymPlGH.Record
