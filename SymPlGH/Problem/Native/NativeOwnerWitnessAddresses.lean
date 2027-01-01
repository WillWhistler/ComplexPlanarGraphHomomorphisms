module

public import SymPlGH.Problem.Native.NativeOwnerColumnAddresses
public import SymPlGH.Problem.Native.NativeLedgerWitnessFromTape

/-!
# Witness addresses from the entry hierarchy

At each addressed owner column, print one witness instruction per
state. Its local kind and occurrence slots are those of the same
entry instruction. Each child supplies the state fibres of its
originally selected column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The kinds of owner witness entries. -/
abbrev OwnerWitnessKind (Kind : Type) (a w b : ℕ) :=
  ((List Unit × (List (LedgerBinding Kind a w) × ℕ)) × (Kind × (Fin a → ℕ))) × Fin b

/-- The bit encoding of `OwnerWitnessKind Kind a w b`. -/
abbrev ownerWitnessKindBits {Kind : Type} (kindBits : BitEncoding Kind) (a w b : ℕ) :
    BitEncoding (OwnerWitnessKind Kind a w b) :=
  prodBitEncoding
    (prodBitEncoding (prodBitEncoding (listBitEncoding unitBitEncoding)
      (prodBitEncoding (listBitEncoding (ledgerBindingBits w a kindBits)) natBitEncoding))
      (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding))))
    (finBitEncoding b)

variable {Kind : Type} {a w b : ℕ} (kindBits : BitEncoding Kind)

local notation "Naturals" => natBitEncoding
local notation "Scope" => listBitEncoding unitBitEncoding
local notation "Header" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => Naturals))
local notation "Operands" => finitePiBitEncoding (fun _ : Fin w => Naturals)
local notation "Binding" => LedgerBinding Kind a w
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "IndexedBits" => prodBitEncoding Naturals BindingBits
local notation "Retained" => List Unit × List Binding
local notation "RetainedBits" => prodBitEncoding Scope (listBitEncoding BindingBits)
local notation "LocalBits" => prodBitEncoding RetainedBits IndexedBits
local notation "WitnessKind" => ownerWitnessKindBits kindBits a w b
local notation "Instruction" => OwnerWitnessKind Kind a w b × (Fin (w*b) → ℕ)
local notation "InstructionBits" => prodBitEncoding WitnessKind (finitePiBitEncoding (fun _ : Fin (w*b) => Naturals))
local notation "WitnessSource" => NativeLedgerWitnessSource (OwnerWitnessKind Kind a w b) (w*b) b
local notation "WitnessBits" => nativeLedgerWitnessSourceBits WitnessKind (w*b) b
local notation "EntryTape" => List Binding × ℕ
local notation "EntryBits" => prodBitEncoding (listBitEncoding BindingBits) Naturals
local notation "InputBits" => prodBitEncoding Scope EntryBits

end SymPlGH.Record
