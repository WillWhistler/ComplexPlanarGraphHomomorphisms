module

public import SymPlGH.Bridge.Group.GroupActualFaceLensBasePrefixSourceCap
public import SymPlGH.Diagram.OrderedGadgetMachine
public import SymPlGH.Diagram.CodeRawBackedSize
public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
/-!
# Base-preserving face-lens passage cap with unary circle slack

The complete post-readout host, passage count, and a source-paid
unary allowance are encoded together. The allowance pays for
isolated circles whose multiplicity is stored in binary in the host
code. Every actual prefix still fits a degree-nine cap.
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

private theorem unitList_eq_replicate (entries : List Unit) :
    entries = List.replicate entries.length () := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases entry
      change () :: rest = () :: List.replicate rest.length ()
      exact congrArg (List.cons ()) ih

/-- The bit encoding of `(PositiveBlockHostInput F d ((k+1)+1) × ℕ) × ℕ`. -/
noncomputable def faceLensBaseCircleSlackSourceEncoding
    (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding
      ((PositiveBlockHostInput F d ((k+1)+1) × ℕ) × ℕ) :=
  prodBitEncoding (faceLensPassageStateEncoding k signatureEncoding)
    unaryNatBitEncoding

/-- Print the degree-nine cap from the complete host and unary
circle allowance. -/
noncomputable def faceLensBaseCircleSlackCapProgram
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program ((PositiveBlockHostInput F d ((k+1)+1) × ℕ) × ℕ) ℕ
      (faceLensBaseCircleSlackSourceEncoding k signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (faceLensBaseCircleSlackSourceEncoding k signatureEncoding)
    (faceLensBasePassageCapCoefficient resources signatureEncoding) 9

/-- The base circle slack cap program computes the base passage cap. -/
@[simp] theorem faceLensBaseCircleSlackCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : (PositiveBlockHostInput F d ((k+1)+1) × ℕ) × ℕ) :
    (faceLensBaseCircleSlackCapProgram k R resources
      signatureEncoding).run source =
      faceLensBasePassageCapCoefficient resources signatureEncoding *
        ((faceLensBaseCircleSlackSourceEncoding k
          signatureEncoding).size source + 1)^9 := by
  simp [faceLensBaseCircleSlackCapProgram]

end SymPlGH.Bridge
