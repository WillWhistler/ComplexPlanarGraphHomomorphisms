module

public import SymPlGH.Bridge.Group.GroupActualFaceLensSourceCircleSlack
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# A quadratic unary circle allowance from the original tensor code

The first encoded two-port host is exactly the original tensor code.
A fixed-coefficient quadratic program prints a unary number large
enough for circles in both later intermediate hosts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}
    {palette : Palette F d} {basis : G ≃ Domain d} {k R : ℕ}

namespace GroupNamedActualRecordCore

/-- A source-paid unary allowance for circles produced by the
cradle, first readout and proper-prefix passages. -/
noncomputable def faceLensSourceCircleSlackProgram
    (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (TwoPortAnyWidthGadget F d) ℕ
      (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (twoPortAnyWidthGadgetBitEncoding signatureEncoding)
    (core.faceLensSourceItemAllowanceCoefficient + 1) 2

/-- The circle slack program computes the allowed item count. -/
@[simp] theorem faceLensSourceCircleSlackProgram_run
    (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : TwoPortAnyWidthGadget F d) :
    (core.faceLensSourceCircleSlackProgram
      signatureEncoding).run source =
      (core.faceLensSourceItemAllowanceCoefficient + 1) *
        ((twoPortAnyWidthGadgetBitEncoding signatureEncoding).size
          source + 1)^2 := by
  simp [faceLensSourceCircleSlackProgram]

end GroupNamedActualRecordCore

end SymPlGH.Bridge
