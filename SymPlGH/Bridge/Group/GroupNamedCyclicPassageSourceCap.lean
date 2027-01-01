module

public import SymPlGH.Bridge.Group.GroupNamedCyclicPassageCappedFold
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Polynomial passage cap from the complete input code

For a fixed palette, the six charged-gate components have a fixed item
budget and every actual vertex label has a fixed encoded length.  A
source-paid unary monomial in the initial complete code length and the
passage count bounds every physical prefix when the initial item's
count is itself bounded by its complete code length.  This last
condition is explicit because an isolated-circle multiplicity can be
stored in binary.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical
set_option maxHeartbeats 1000000

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Complete source code: one varying-width host and a unary passage
count. -/
noncomputable def cyclicPassageSourceEncoding
    (k : ℕ)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (PositiveBlockHostInput F d ((k+1)+1) × ℕ) :=
  prodBitEncoding
    (positiveBlockHostInputBitEncoding ((k+1)+1) signatureEncoding)
    unaryNatBitEncoding

/-- Fixed item budget for one actual mirror charged gate. -/
def cyclicPassageGateItemBudget
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ}
    (resources : ActualChargedPassageResources palette basis k R) : ℕ :=
  resources.hubLeft.gadget.itemCount +
    resources.cap.gadget.itemCount +
    resources.fanEast.gadget.itemCount +
    resources.fanNorth.gadget.itemCount +
    resources.coordinateCup.gadget.itemCount +
    resources.inverseCup.gadget.itemCount

/-- Fixed coefficient for the degree-nine unary cap. -/
noncomputable def cyclicPassageCapCoefficient
    {palette : Palette F d} {basis : G ≃ Domain d}
    {k R : ℕ}
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2001 * (((2 * paletteSignatureEncodedBound palette
      signatureEncoding + 5) * 1001 + 1) ^ 3)) *
    (cyclicPassageGateItemBudget resources + 2) ^ 9

/-- A standard TM2 prints the unary cap from the source packet's
physical encoded length. Its degree and coefficient are fixed by the
palette, gate resources, and signature encoding. -/
noncomputable def cyclicPassageSourceCapProgram
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PositiveBlockHostInput F d ((k+1)+1) × ℕ) ℕ
      (cyclicPassageSourceEncoding k signatureEncoding)
      unaryNatBitEncoding :=
  physicalMonomialBudget
    (cyclicPassageSourceEncoding k signatureEncoding)
    (cyclicPassageCapCoefficient resources signatureEncoding) 9

/-- The cyclic passage source cap program computes the passage cap. -/
@[simp] theorem cyclicPassageSourceCapProgram_run
    {palette : Palette F d} {basis : G ≃ Domain d}
    (k R : ℕ)
    (resources : ActualChargedPassageResources palette basis k R)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PositiveBlockHostInput F d ((k+1)+1) × ℕ) :
    (cyclicPassageSourceCapProgram k R resources
      signatureEncoding).run source =
      cyclicPassageCapCoefficient resources signatureEncoding *
        ((cyclicPassageSourceEncoding k signatureEncoding).size
          source + 1) ^ 9 := by
  simp [cyclicPassageSourceCapProgram]

private theorem unitList_eq_replicate (entries : List Unit) :
    entries = List.replicate entries.length () := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      cases entry
      change () :: rest = () :: List.replicate rest.length ()
      exact congrArg (List.cons ()) ih

end SymPlGH.Bridge
