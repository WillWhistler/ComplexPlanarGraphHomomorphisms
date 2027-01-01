module

public import SymPlGH.Bridge.Group.GroupActualFaceLensPassageClient
public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageCappedFold
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid cap for physical face-lens passage prefixes

A fixed actual palette bounds vertex-label lengths. Each physical
passage adds at most the fixed charged-gate item budget. The complete
initial gadget and unary passage count therefore pay for a degree
nine cap on every actual prefix.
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

/-- Fixed degree-nine coefficient for the complete state word,
including its unary processed-prefix count. -/
noncomputable def faceLensPassageCapCoefficient
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ}
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  let K := 2001 * (((2 * paletteSignatureEncodedBound palette
    signatureEncoding + 5) * 1001 + 1) ^ 3)
  2 * K * (faceLensPassageItemBound resources + 2) ^ 9 +
    2 * (k+1) + 4

/-- One standard TM2 prints the unary polynomial cap from the
complete initial gadget and unary passage count. -/
noncomputable def faceLensPassageSourceCapProgram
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
    (faceLensPassageCapCoefficient resources signatureEncoding) 9

/-- The passage source cap program computes the passage cap. -/
@[simp] theorem faceLensPassageSourceCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PositiveBlockHostInput F d ((k+1)+1) × ℕ) :
    (faceLensPassageSourceCapProgram k R resources
      signatureEncoding).run source =
      faceLensPassageCapCoefficient resources signatureEncoding *
        ((faceLensPassageStateEncoding k signatureEncoding).size
          source + 1) ^ 9 := by
  simp [faceLensPassageSourceCapProgram]

private theorem unitList_eq_replicate (entries : List Unit) :
    entries = List.replicate entries.length () := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases entry
      change () :: rest = () :: List.replicate rest.length ()
      exact congrArg (List.cons ()) ih

end SymPlGH.Bridge
