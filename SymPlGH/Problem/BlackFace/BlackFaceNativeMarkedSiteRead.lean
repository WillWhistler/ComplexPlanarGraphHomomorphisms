module

public import SymPlGH.Problem.BlackFace.BlackFaceNativePrintedSlots
public import SymPlGH.Problem.BlackFace.BlackFacePhysicalValue

/-!
# Read a native marked site at its emitted arm and leaf slots

The root contributes the original marked weight once. The native
arm reads a class selector at each charged port. The two leaf
tables use the same fine colour at every original occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
variable (sigma : PublicBlockAssignment source.graph l r)

/-- The literal original assigned colour at the given shore site. -/
def checkerboardSiteColour (v : PublicExteriorSite source.graph) : Fin l ⊕ Fin r :=
  v.elim (Sum.inl ∘ sigma.1) (Sum.inr ∘ sigma.2)

/-- The colour of a site lies on the same shore as the site. -/
@[simp] theorem checkerboardSiteColour_shore (v : PublicExteriorSite source.graph) :
    shoreSide (checkerboardSiteColour source sigma v) = shoreSide v := by
  cases v <;> rfl

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (seed : PublicBlackDart source.graph)

end SymPlGH.Record

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.Source SymPlGH.Record
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable (source : FieldedInput P) (sigma : PublicBlockAssignment source.graph l r)
private abbrev input := source.graph
variable (well : (publicBlockFaceMap source.graph).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
variable (v : PublicExteriorSite source.graph)
variable {target : Bool} {grade p leaf : R.PortCurrent}

local notation "one[" b "]" => (fun _ : Fin 1 => b)
local notation "Colour" => Fin l ⊕ Fin r

variable (arm : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[grade] one[grade])
variable (unit : MarkedRectangularOperator R one[shoreSide v] one[shoreSide v] one[0] one[0])
variable (primal : MarkedRectangularOperator R one[shoreSide v] one[target] one[p] one[leaf])
variable (dual : MarkedRectangularOperator R one[shoreSide v] one[target] one[-p] one[-leaf])
variable (steps : ∀ k, CheckerboardSiteSplit (R := R) (shoreSide v) grade k) (n : ℕ)
variable (root : MarkedRectangularOperator R one[shoreSide v] (checkerboardTailShore (shoreSide v))
  one[checkerboardWorkCurrent grade n] (checkerboardTailCurrent grade n))

variable (rootScale unitScale armScale : P.field.K) (splitScale : ℕ → P.field.K) (work : ℕ → PortState P 1)
variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (primalColumn dualColumn : Fin l → Fin r → P.field.K)
variable (basis : Domain d ≃ Fin l × Fin l) (host : Fin l → Fin l ⊕ Fin r)
variable (decodeArm : Domain d → Fin l ⊕ Fin r) (code : Domain d)

private abbrev x := checkerboardSiteColour source sigma v
private abbrev moment := checkerboardPublicMoment source leftPhase rightPhase sigma v

end SymPlGH.TwoSorted.MarkedRectangularOperator
