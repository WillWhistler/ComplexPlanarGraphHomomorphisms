module

public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame

/-!
# Fixed-pairing signatures and actual weighted swaps

A pairing generator names each pair of legs, designates its smaller leg,
and supplies one weight per assignment of colours to pairs. The partner
leg carries the colour involution. An actual weighted swap is an admitted
four-port palette gadget whose matrix routes the two colours with a
nowhere-zero weight. These are hypotheses and constructions, not a claim
that an arbitrary palette has this form.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- A colour permutation whose square is the identity. -/
structure ColourInvolution (d : ℕ) where
  perm : Equiv.Perm (Domain d)
  square_apply : ∀ colour, perm (perm colour) = colour

/-- One fixed perfect matching of the ordered legs, with the first leg of
each pair designated and numerically smaller than its partner. -/
structure FixedPairingGenerator (F : Type) (d : ℕ) where
  slots : ℕ
  legs : (Fin slots × Bool) ≃ Fin (slots + slots)
  designated_lt : ∀ slot,
    (legs (slot, false)).val < (legs (slot, true)).val
  weight : (Fin slots → Domain d) → F

namespace FixedPairingGenerator

/-- Assign a colour to each designated leg and its involuted colour to
the partner leg. -/
def pairedAssignment
    (generator : FixedPairingGenerator F d)
    (sigma : ColourInvolution d)
    (colours : Fin generator.slots → Domain d) :
    Fin (generator.slots + generator.slots) → Domain d :=
  fun leg =>
    let pair := generator.legs.symm leg
    if pair.2 then sigma.perm (colours pair.1)
    else colours pair.1

omit [Field F] in
/-- The paired assignment at a designated leg is the colour of the slot. -/
@[simp]
theorem pairedAssignment_designated
    (generator : FixedPairingGenerator F d)
    (sigma : ColourInvolution d)
    (colours : Fin generator.slots → Domain d)
    (slot : Fin generator.slots) :
    generator.pairedAssignment sigma colours
      (generator.legs (slot, false)) = colours slot := by
  simp [pairedAssignment]

omit [Field F] in
/-- The paired assignment at a partner leg is the permuted colour of the slot. -/
@[simp]
theorem pairedAssignment_partner
    (generator : FixedPairingGenerator F d)
    (sigma : ColourInvolution d)
    (colours : Fin generator.slots → Domain d)
    (slot : Fin generator.slots) :
    generator.pairedAssignment sigma colours
      (generator.legs (slot, true)) =
        sigma.perm (colours slot) := by
  simp [pairedAssignment]

/-- The signature is supported exactly on assignments respecting the
fixed pairs; its value there is the supplied weight. -/
def toSignature
    (generator : FixedPairingGenerator F d)
    (sigma : ColourInvolution d) :
    Statement.Signature F d where
  arity := generator.slots + generator.slots
  table assignment :=
    if ∀ slot : Fin generator.slots,
        assignment (generator.legs (slot, true)) =
          sigma.perm
            (assignment (generator.legs (slot, false))) then
      generator.weight
        (fun slot =>
          assignment (generator.legs (slot, false)))
    else 0

/-- The signature at a paired assignment is the weight of the colouring. -/
@[simp]
theorem toSignature_table_pairedAssignment
    (generator : FixedPairingGenerator F d)
    (sigma : ColourInvolution d)
    (colours : Fin generator.slots → Domain d) :
    (generator.toSignature sigma).table
        (generator.pairedAssignment sigma colours) =
      generator.weight colours := by
  simp [toSignature]

end FixedPairingGenerator

/-- A signature is presented by one fixed pairing and one weight table
for a common colour involution. -/
def IsFixedPairingSignature
    (sigma : ColourInvolution d)
    (signature : Statement.Signature F d) : Prop :=
  ∃ generator : FixedPairingGenerator F d,
    signature = generator.toSignature sigma

/-- A finite bipartite palette in which each generator has a fixed
pairing, all using the same colour involution. -/
structure FixedPairingPalette
    (palette : Palette F d) where
  sigma : ColourInvolution d
  left : ∀ signature ∈ palette.left,
    IsFixedPairingSignature sigma signature
  right : ∀ signature ∈ palette.right,
    IsFixedPairingSignature sigma signature

/-- The weighted swap sends input colours `(x,y)` to output colours
`(y,x)` with weight `weight x y`. -/
def weightedSwapMatrix
    (weight : Domain d → Domain d → F) :
    Matrix (Fin 2 → Domain d) (Fin 2 → Domain d) F :=
  fun output input =>
    if output = input ∘ Fin.revPerm then
      weight (input 0) (input 1)
    else 0

end SymPlGH.Bridge
