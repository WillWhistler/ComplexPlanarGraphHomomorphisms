module

public import SymPlGH.Bridge.Group.GroupNamedProductSourceCap
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
/-!
# Product-fold cap with source-paid circle slack

The product host may have isolated circles counted as items but
stored in binary. An explicit unary slack travels with the host and
merge count; the same degree-nine cap pays for both its complete
code and that slack. The slack is part of the input encoding, so it
must itself be printed from a source-paid polynomial before use.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- The bit encoding of `(AnyWidthGadget F d × ℕ) × ℕ`. -/
noncomputable def namedProductCircleSlackSourceEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding ((AnyWidthGadget F d × ℕ) × ℕ) :=
  prodBitEncoding (namedProductSourceEncoding signatureEncoding)
    unaryNatBitEncoding

/-- Print a degree-nine cap from the full host and unary slack. -/
noncomputable def namedProductCircleSlackCapProgram
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program ((AnyWidthGadget F d × ℕ) × ℕ) ℕ
      (namedProductCircleSlackSourceEncoding signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (namedProductCircleSlackSourceEncoding signatureEncoding)
    (namedProductCapCoefficient core signatureEncoding) 9

/-- The product circle slack cap program computes the product cap. -/
@[simp] theorem namedProductCircleSlackCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ} (core : GroupNamedActualRecordCore palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : (AnyWidthGadget F d × ℕ) × ℕ) :
    (namedProductCircleSlackCapProgram core
      signatureEncoding).run source =
      namedProductCapCoefficient core signatureEncoding *
        ((namedProductCircleSlackSourceEncoding
          signatureEncoding).size source + 1)^9 := by
  simp [namedProductCircleSlackCapProgram]

end SymPlGH.Bridge
