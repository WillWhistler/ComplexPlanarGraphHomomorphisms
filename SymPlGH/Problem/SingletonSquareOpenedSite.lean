module

public import SymPlGH.Problem.BlackFace.BlackFaceFiniteCyclicSiteReads
public import SymPlGH.Problem.OpenedCheckerboardLeaf

/-!
# Open class ports on a marked checkerboard site

Each original arm and corner has its own live reader port. The
site still uses its original finite root and split menus, and the
marked closure attaches the original word just once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted FieldReaderCycle MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {side : Bool} {grade leaf : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- The signed label, signed arm, continuing host colour and
host label, in that order, at one original occurrence. -/
abbrev OpenSitePositions (A : Type) := (A × A) × (A × A)

/-- The selected site sees one position at all four ports. -/
def OpenSitePositions.matches {A : Type} (pins : OpenSitePositions A) (x : A) : Prop :=
  (pins.1.1 = x ∧ pins.1.2 = x) ∧ (pins.2.1 = x ∧ pins.2.2 = x)

variable (D : CheckerboardSiteCouponMenu R side false grade leaf)
    (reader : MarkedRectangularOperator R one[side] (Fin.append one[side] one[side])
      one[grade] (Fin.append one[0] one[grade]))
    (unit : MarkedRectangularOperator R one[side] one[side] 0 0)

variable (T : CyclicSiteWorkRead D)
    (number : Fin q ≃ Colour q q side)

private theorem pinWord (numbered : ∀ x, (number x).val = decoderOutput side x 0) (x : Fin q) :
    one[(number x).val] = decoderOutput side x := by
  ext i
  rw [Fin.eq_zero i]
  exact numbered x

variable (numbered : ∀ x, (number x).val = decoderOutput side x 0)
    (readerScale unitScale : P.field.K)
    (workSingleton : ∀ x, T.workAt (number x) 0 =
      (T.phase (number x))⁻¹ • portDelta (decoderOutput side x))
    (readerRead : ∀ x label wire : Fin q,
      reader.table (Fin.append (decoderOutput side label) (decoderOutput side wire)) (decoderOutput side x) =
        if label = x ∧ wire = x then readerScale else 0)
    (unitRead : ∀ x z : Fin q ⊕ Fin q, unit.table one[x] one[z] =
      if z = x ∧ shoreSide x = side then unitScale else 0)

end SymPlGH.Record.CheckerboardSiteCoupon
