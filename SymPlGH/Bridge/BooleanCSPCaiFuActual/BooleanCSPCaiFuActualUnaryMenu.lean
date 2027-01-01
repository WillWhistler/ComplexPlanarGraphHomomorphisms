module

public import SymPlGH.Bridge.Palette.PaletteOneNegativePortInversionTurn
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaBoundary
public import SymPlGH.Bridge.Palette.PaletteUnaryTail

/-!
# Physical Cai–Fu unary menu from CSP copy resources

A right unary source row exposes a negative boundary port. Joining
it to the left degree-two equality copy row turns it into the
positive boundary probe needed to close a port of another right
source row. The left degree-one copy row provides `[1,1]`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- The planar one-port turn through an actual left equality cap
keeps the exact table of a right unary boundary, including its
projective scalar. -/
theorem caiFuRightUnary_throughEquality
    {K : Type} [Field K]
    (palette : Palette K 2)
    (rightUnary : PaletteFormalBoundary palette
      (fun _ : Fin 1 => false))
    (leftEquality : PaletteFormalBoundary palette
      (fun _ : Fin 2 => true))
    (hequality : ∀ bits : Fin 2 → Fin 2,
      leftEquality.sourceValue bits =
        if bits 0 = bits 1 then 1 else 0) :
    (turnOneNegativePort palette rightUnary leftEquality).sourceValue =
      unaryBoundaryValue
        (fun state => rightUnary.sourceValue ![state]) := by
  funext assignment
  rw [turnOneNegativePort_value]
  simp_rw [hequality]
  generalize hstate : assignment 0 = state
  fin_cases state <;>
    simp [unaryBoundaryValue,
      Fin.cons_zero, Fin.cons_one, hstate]
  all_goals
    apply congrArg rightUnary.sourceValue
    funext i
    fin_cases i
    rfl

end SymPlGH.Bridge
