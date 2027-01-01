module

public import SymPlGH.Problem.Marked.MarkedOrderedSiteWord
public import SymPlGH.Problem.Cyclic.CyclicSignedLeftDualReturn
public import SymPlGH.Problem.Cyclic.CyclicFramedSingletonSite

/-!
# The original marked left site in an oriented right word

The two types of slots retain their native opposite currents.
Their ordered union at the marked left colour produces the
independent left-site coefficient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FramedCyclicPresentation
open scoped Classical BigOperators

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "K" => P.field.K
local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- Each right position has the orientation of its expansion. -/
def orientedLeftSlotOutput (R : ResiduePalette P) (signed : Bool) : R.PortCurrent :=
  if signed then -(inverseSquareFundamentalCurrent R) else inverseSquareFundamentalCurrent R

variable (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ i x, P.leftFields.get (M.leftLabel i) x = conj (P.leftFields.get i x))
    (right : ∀ i y, P.rightFields.get (M.rightLabel i) y = conj (P.rightFields.get i y))

variable (signed : Fin n → Bool) (marks : List (ShoreMark P false))

end SymPlGH.TwoSorted.FieldReaderCycle
