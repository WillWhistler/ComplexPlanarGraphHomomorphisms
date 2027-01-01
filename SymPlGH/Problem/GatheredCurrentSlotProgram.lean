module

public import SymPlGH.Core.Native.NativeSweptRegionOwner
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.Finite

/-!
# Read the two gathered labels of an ordered current roster

The finite update uses the same native prepend operations as the
paid expansion. The input lists the original currents in their
measured order. The two returned numbers are the actual bank labels
of the normalized owner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner.CurrentBanks

open CategoryTheory MonoidalCategory PhysicalPassage
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} (bank : CurrentBanks host Right Left) {nr nl : ℕ}
  (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

/-- A printed current carries its shore and its optional bank number. -/
abbrev PrintedSlot := Bool × Option ℕ

/-- The bit encoding of `PrintedSlot`. -/
abbrev printedSlotBits : BitEncoding PrintedSlot :=
  prodBitEncoding boolBitEncoding (optionBitEncoding natBitEncoding)

/-- The right and left labels of the normalized owner, in physical
tensor order. The outer option rejects inconsistent input numbers. -/
abbrev GatheredNumbers := Option (Option ℕ × Option ℕ)

/-- The bit encoding of `GatheredNumbers`. -/
abbrev gatheredNumbersBits : BitEncoding GatheredNumbers :=
  optionBitEncoding (prodBitEncoding (optionBitEncoding natBitEncoding) (optionBitEncoding natBitEncoding))

abbrev GatheredCurrentSlotProgram.Row (nr nl : ℕ) := Option (Fin nr) ⊕ Option (Fin nl)
open GatheredCurrentSlotProgram
abbrev GatheredCurrentSlotProgram.Pair (nr nl : ℕ) := Option (Fin nr) × Option (Fin nl)
abbrev GatheredCurrentSlotProgram.State (nr nl : ℕ) := Option (Pair nr nl)

abbrev GatheredCurrentSlotProgram.rowBits (nr nl : ℕ) : BitEncoding (Row nr nl) :=
  sumBitEncoding (optionBitEncoding (finBitEncoding nr)) (optionBitEncoding (finBitEncoding nl))

abbrev GatheredCurrentSlotProgram.stateBits (nr nl : ℕ) : BitEncoding (State nr nl) :=
  optionBitEncoding (prodBitEncoding (optionBitEncoding (finBitEncoding nr)) (optionBitEncoding (finBitEncoding nl)))

def rowKey : Row nr nl → PrintedSlot
  | .inl x => (true,x.map Fin.val)
  | .inr x => (false,x.map Fin.val)

def GatheredCurrentSlotProgram.rowTable (nr nl : ℕ) : List PrintedSlot :=
  ((none :: (List.range nr).map some).map (true,·)) ++
    ((none :: (List.range nl).map some).map (false,·))

def decodeRow (nr nl : ℕ) : PrintedSlot → Option (Row nr nl)
  | (true,none) => some (.inl none)
  | (false,none) => some (.inr none)
  | (true,some a) => if h : a < nr then some (.inl (some ⟨a,h⟩)) else none
  | (false,some a) => if h : a < nl then some (.inr (some ⟨a,h⟩)) else none

def decodeRowProgram (nr nl : ℕ) :
    Program PrintedSlot (Option (Row nr nl)) printedSlotBits (optionBitEncoding (rowBits nr nl)) :=
  fixedFiniteValueTableProgram printedSlotBits (optionBitEncoding (rowBits nr nl))
    (rowTable nr nl) (decodeRow nr nl) none

def numberRow : Option Right ⊕ Option Left → Row nr nl
  | .inl a => .inl (a.map right)
  | .inr a => .inr (a.map left)

/-- The numeral of the same gathered source in the fixed shore bank. -/
def printSlot (slot : Option Right ⊕ Option Left) : PrintedSlot :=
  rowKey (numberRow right left slot)

def decodePair (p : Pair nr nl) : Option Right × Option Left :=
  (p.1.map right.symm,p.2.map left.symm)

def numberPair (p : Option Right × Option Left) : Pair nr nl :=
  (p.1.map right,p.2.map left)

def prependSlot (p : Option Right × Option Left) : Option Right ⊕ Option Left → Option Right × Option Left
  | .inl a => (bank.prependRight a p).1
  | .inr a => (bank.prependLeft a p).1

def gatherStep : State nr nl → Option (Row nr nl) → State nr nl
  | some slots, some row =>
    let decoded := row.elim (Sum.inl ∘ Option.map right.symm) (Sum.inr ∘ Option.map left.symm)
    some (numberPair right left (prependSlot bank (decodePair right left slots) decoded))
  | _, _ => none

def gatherStepProgram :
    Program (State nr nl × PrintedSlot) (State nr nl) (prodBitEncoding (stateBits nr nl) printedSlotBits)
      (stateBits nr nl) :=
  (ofFiniteDomain (prodBitEncoding (stateBits nr nl) (optionBitEncoding (rowBits nr nl))) (stateBits nr nl)
    (fun (p,entry) => gatherStep bank right left p entry)).comp
    ((projectFirst (stateBits nr nl) printedSlotBits).fanout
      ((decodeRowProgram nr nl).comp (projectSecond (stateBits nr nl) printedSlotBits)))

def stateCap (nr nl : ℕ) : ℕ :=
  ∑ p : State nr nl, (stateBits nr nl).size p

theorem gather_bound :
    IntermediateStateSizeBound (stateBits nr nl) printedSlotBits (gatherStepProgram bank right left).run
      (monomialMajorant (stateCap nr nl) 0) := by
  intro initial roster used rest equal
  rw [monomialMajorant_eval,pow_zero,mul_one]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

def externalPair (p : Pair nr nl) : Option ℕ × Option ℕ :=
  (p.1.map Fin.val,p.2.map Fin.val)

/-- Run the original prepend law on the measured roster from its
last slot to its first. The state holds just the two fixed-bank
indices, so its encoded size has a constant bound. -/
def gatherSlotsProgram : Program (List PrintedSlot) GatheredNumbers (listBitEncoding printedSlotBits)
    gatheredNumbersBits :=
  let scan := threadedListFold (stateBits nr nl) printedSlotBits (gatherStepProgram bank right left)
    (stateCap nr nl) 0 (gather_bound bank right left)
  let input := (constant (listBitEncoding printedSlotBits) (stateBits nr nl) (some (none,none))).fanout
    (reverseFramedList printedSlotBits)
  (ofFiniteDomain (stateBits nr nl) gatheredNumbersBits (Option.map externalPair)).comp (scan.comp input)

end SymPlGH.NativeOwner.CurrentBanks
