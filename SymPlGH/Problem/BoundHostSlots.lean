module

public import SymPlGH.Problem.Fielded.FieldedDegreeTwoForwardedHost
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# Name the two kinds of saved host input

Pure decoder slots use the root fringe directory. Whole host
passages have their own occurrence directory, including the
owner's recipe address and ordered old-word handle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Original corner, pure fringe occurrence, or whole host
passage occurrence, in that order. -/
abbrev BoundHostSlot := CheckerboardSocketPair ⊕ (ℕ ⊕ ℕ)

/-- The bit encoding of `BoundHostSlot`. -/
abbrev boundHostSlotBits : BitEncoding BoundHostSlot :=
  sumBitEncoding checkerboardSocketPairBits (sumBitEncoding natBitEncoding natBitEncoding)

/-- The bit encoding of `List BoundHostSlot`, as lists encoded by `boundHostSlotBits`. -/
abbrev boundHostWordBits : BitEncoding (List BoundHostSlot) := listBitEncoding boundHostSlotBits
/-- The bit encoding of `List (List BoundHostSlot)`, as lists encoded by `boundHostWordBits`. -/
abbrev boundHostRosterBits : BitEncoding (List (List BoundHostSlot)) := listBitEncoding boundHostWordBits

namespace BoundHostSlot

/-- A corner slot. -/
abbrev corner (socket : CheckerboardSocketPair) : BoundHostSlot := .inl socket
/-- A fringe slot. -/
abbrev fringe (occurrence : ℕ) : BoundHostSlot := .inr (.inl occurrence)
/-- A passage slot. -/
abbrev passage (occurrence : ℕ) : BoundHostSlot := .inr (.inr occurrence)

/-- Working addresses for the existing cyclic splice. -/
def spliceAddress : BoundHostSlot → DegreeTwoHostSlot
  | .inl socket => .inl socket
  | .inr (.inl occurrence) => .inr (2*occurrence)
  | .inr (.inr occurrence) => .inr (2*occurrence+1)

/-- The slot of a splice address. -/
def ofSpliceAddress : DegreeTwoHostSlot → BoundHostSlot
  | .inl socket => corner socket
  | .inr code => if code % 2 = 1 then passage (code/2) else fringe (code/2)

/-- The splice address of a corner is its socket pair, on the left. -/
@[simp] theorem spliceAddress_corner (socket : CheckerboardSocketPair) :
    spliceAddress (corner socket) = Sum.inl socket := rfl

/-- The splice address of passage `index` is `2 * index + 1`, on the right. -/
@[simp] theorem spliceAddress_passage (index : ℕ) :
    spliceAddress (passage index) = Sum.inr (2*index+1) := rfl

/-- Decoding the splice address of a slot recovers the slot. -/
@[simp] theorem ofSpliceAddress_spliceAddress (slot : BoundHostSlot) :
    ofSpliceAddress (spliceAddress slot) = slot := by
  rcases slot with socket | index
  · rfl
  · cases index with
    | inl index =>
      simp [spliceAddress,ofSpliceAddress,show (2*index)/2 = index by omega]
    | inr index =>
      simp [spliceAddress,ofSpliceAddress,show (2*index+1)/2 = index by omega]

/-- Encoding the slot of a splice address recovers the address. -/
@[simp] theorem spliceAddress_ofSpliceAddress (slot : DegreeTwoHostSlot) :
    spliceAddress (ofSpliceAddress slot) = slot := by
  cases slot with
  | inl socket => rfl
  | inr code =>
    by_cases odd : code % 2 = 1
    · simp only [ofSpliceAddress,odd,ite_true,spliceAddress,Sum.inr.injEq]
      omega
    · simp only [ofSpliceAddress,odd,ite_false,spliceAddress,Sum.inr.injEq]
      omega

/-- Decoding after encoding splice addresses is the identity. -/
@[simp] theorem ofSpliceAddress_comp_spliceAddress : ofSpliceAddress ∘ spliceAddress = id :=
  funext ofSpliceAddress_spliceAddress

/-- The splice address inverts its decoding. -/
@[simp] theorem spliceAddress_comp_ofSpliceAddress : spliceAddress ∘ ofSpliceAddress = id :=
  funext spliceAddress_ofSpliceAddress

abbrev N_boundHostSlots := natBitEncoding
abbrev Socket_boundHostSlots := checkerboardSocketPairBits
abbrev BoundHostSlots.Old := sumBitEncoding Socket_boundHostSlots N_boundHostSlots
open BoundHostSlots
abbrev BoundHostSlots.Index := sumBitEncoding N_boundHostSlots N_boundHostSlots

/-- The standard TM2 encoder for the temporary splice addresses. -/
def spliceAddressProgram : Program BoundHostSlot DegreeTwoHostSlot boundHostSlotBits Old :=
  let even := add.comp ((Program.identity N_boundHostSlots).fanout (Program.identity N_boundHostSlots))
  let index := twoWaySumProgram even twoMulAddOne
  twoWaySumProgram (sumInl Socket_boundHostSlots N_boundHostSlots) ((sumInr Socket_boundHostSlots N_boundHostSlots).comp index)

/-- The program computes `spliceAddress` of a bound host slot. -/
@[simp] theorem spliceAddressProgram_run (slot : BoundHostSlot) :
    spliceAddressProgram.run slot = spliceAddress slot := by
  rcases slot with socket | (occurrence | occurrence)
  · rfl
  · simp [spliceAddressProgram,spliceAddress, two_mul]
  · rfl

/-- Decode the splice result back to the two occurrence directories. -/
def ofSpliceAddressProgram : Program DegreeTwoHostSlot BoundHostSlot Old boundHostSlotBits :=
  let indices := ((sumInr N_boundHostSlots N_boundHostSlots).comp divTwo).fanout ((sumInl N_boundHostSlots N_boundHostSlots).comp divTwo)
  let index := (selectByBool Index).comp (parity.fanout indices)
  twoWaySumProgram (sumInl Socket_boundHostSlots Index) ((sumInr Socket_boundHostSlots Index).comp index)

/-- The program computes `ofSpliceAddress` of a degree-two host slot. -/
@[simp] theorem ofSpliceAddressProgram_run (slot : DegreeTwoHostSlot) :
    ofSpliceAddressProgram.run slot = ofSpliceAddress slot := by
  cases slot with
  | inl socket => rfl
  | inr code =>
    by_cases odd : code % 2 = 1 <;> simp [ofSpliceAddressProgram,ofSpliceAddress,odd]

/-- Mapping a row to splice addresses and back recovers the row. -/
@[simp] theorem map_ofSpliceAddress_map_spliceAddress (row : List BoundHostSlot) :
    (row.map spliceAddress).map ofSpliceAddress = row := by
  simp only [List.map_map,ofSpliceAddress_comp_spliceAddress,List.map_id]

end BoundHostSlot

end SymPlGH.Record
