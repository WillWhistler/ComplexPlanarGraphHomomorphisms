module

public import SymPlGH.Bridge.Group.GroupActualFaceLensPassageSourceCap
public import SymPlGH.Complexity.Structured.UnaryRange
/-!
# Source-paid face-lens passages after the base cable

The first neutral readout leaves a base cable before the record
cables. Its width is one fixed cable width and it is retained as the
processed prefix throughout the physical passage series.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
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

/-- Fixed degree-nine coefficient after the base readout. It also
pays for the one fixed processed cable width. -/
noncomputable def faceLensBasePassageCapCoefficient
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ}
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  let K := 2001 * (((2 * paletteSignatureEncodedBound palette
    signatureEncoding + 5) * 1001 + 1) ^ 3)
  2 * K * (faceLensPassageItemBound resources + 2) ^ 9 +
    4 * (k+1) + 4

/-- A source-paid unary cap for the base-preserving physical passage
series. -/
noncomputable def faceLensBasePassageSourceCapProgram
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveBlockHostInput F d ((k+1)+1) × ℕ) ℕ
      (faceLensPassageStateEncoding k signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (faceLensPassageStateEncoding k signatureEncoding)
    (faceLensBasePassageCapCoefficient resources signatureEncoding) 9

/-- The base passage source cap program computes the base passage cap. -/
@[simp] theorem faceLensBasePassageSourceCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PositiveBlockHostInput F d ((k+1)+1) × ℕ) :
    (faceLensBasePassageSourceCapProgram k R resources
      signatureEncoding).run source =
      faceLensBasePassageCapCoefficient resources signatureEncoding *
        ((faceLensPassageStateEncoding k signatureEncoding).size
          source + 1) ^ 9 := by
  simp [faceLensBasePassageSourceCapProgram]

end SymPlGH.Bridge
