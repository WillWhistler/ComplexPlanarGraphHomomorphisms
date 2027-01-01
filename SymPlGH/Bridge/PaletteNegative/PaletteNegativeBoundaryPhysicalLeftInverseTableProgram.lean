module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalLeftIndexEquiv
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid inverse left-row table

The physical left roster groups all gadget rows, then all circle rows.
The mixed CSP writer interleaves the two blocks occurrence by occurrence.
This module prints the inverse renaming table from unary size parameters.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The desired table, indexed by each mixed-writer left-row number. -/
def separatedLeftInverseTable
    (base k gadget circle : ℕ) : List ℕ :=
  List.ofFn (fun target : Fin (base + k * (gadget + circle)) =>
    ((separatedToInterleavedLeftIndex base k gadget circle).symm target).val)

/-- The separated left inverse table has `base + k * (gadget + circle)` entries. -/
@[simp] theorem separatedLeftInverseTable_length
    (base k gadget circle : ℕ) :
    (separatedLeftInverseTable base k gadget circle).length =
      base + k * (gadget + circle) := by
  simp [separatedLeftInverseTable]

/-- Total arithmetic readout of the inverse table. When both inserted
widths vanish, only the base branch is reachable by a valid target
index; the unused division-by-zero branch follows Lean's total natural
division convention. -/
def separatedLeftInverseIndex
    (base k gadget circle target : ℕ) : ℕ :=
  if target < base then target
  else
    let offset := target - base
    let occurrence := offset / (gadget + circle)
    let slot := offset % (gadget + circle)
    if slot < gadget then
      base + occurrence * gadget + slot
    else
      base + k * gadget + occurrence * circle +
        (slot - gadget)

/-- The total numeric readout agrees with the exact finite inverse
equivalence at every in-range mixed-writer row index. -/
theorem separatedLeftInverseIndex_eq_symm
    (base k gadget circle : ℕ)
    (target : Fin (base + k * (gadget + circle))) :
    separatedLeftInverseIndex base k gadget circle target.val =
      ((separatedToInterleavedLeftIndex base k gadget circle).symm
        target).val := by
  classical
  by_cases hbase : target.val < base
  · let source : Fin base := ⟨target.val, hbase⟩
    have htarget :
        separatedToInterleavedLeftIndex base k gadget circle
          (separatedBaseLeftIndex base k gadget circle source) =
          target := by
      apply Fin.ext
      rw [separatedToInterleavedLeftIndex_base_val]
    calc
      separatedLeftInverseIndex base k gadget circle target.val =
          target.val := by simp [separatedLeftInverseIndex, hbase]
      _ = ((separatedToInterleavedLeftIndex base k gadget circle).symm
          target).val := by
        rw [← htarget]
        rw [Equiv.symm_apply_apply,
          separatedToInterleavedLeftIndex_base_val,
          separatedBaseLeftIndex_val]
  · let width := gadget + circle
    have hwidth : 0 < width := by
      by_contra h
      have hzero : width = 0 := by omega
      have : target.val < base := by
        simpa [width, hzero] using target.isLt
      exact hbase this
    let offset := target.val - base
    have hoffset : offset < k * width := by
      dsimp [offset, width]
      omega
    let occurrence : Fin k :=
      ⟨offset / width,
        (Nat.div_lt_iff_lt_mul hwidth).2 hoffset⟩
    let slot := offset % width
    have hslot : slot < width := Nat.mod_lt offset hwidth
    have hdecomp :
        occurrence.val * width + slot = offset := by
      dsimp [occurrence, slot]
      simpa only [Nat.mul_comm] using
        (Nat.div_add_mod offset width)
    by_cases hgadget : slot < gadget
    · let gadgetSlot : Fin gadget := ⟨slot, hgadget⟩
      have htarget :
          separatedToInterleavedLeftIndex base k gadget circle
            (separatedGadgetLeftIndex base k gadget circle
              occurrence gadgetSlot) = target := by
        apply Fin.ext
        rw [separatedToInterleavedLeftIndex_gadget_val]
        dsimp [gadgetSlot, width] at *
        dsimp [offset] at hdecomp
        omega
      calc
        separatedLeftInverseIndex base k gadget circle target.val =
            base + occurrence.val * gadget + gadgetSlot.val := by
          simp [separatedLeftInverseIndex, hbase, hgadget,
            occurrence, gadgetSlot, slot, offset, width]
        _ = ((separatedToInterleavedLeftIndex base k gadget circle).symm
            target).val := by
          rw [← htarget]
          simp [separatedGadgetLeftIndex_val]
    · have hcircle : slot - gadget < circle := by
        dsimp [width] at hslot
        omega
      let circleSlot : Fin circle := ⟨slot - gadget, hcircle⟩
      have htarget :
          separatedToInterleavedLeftIndex base k gadget circle
            (separatedCircleLeftIndex base k gadget circle
              occurrence circleSlot) = target := by
        apply Fin.ext
        rw [separatedToInterleavedLeftIndex_circle_val]
        dsimp [circleSlot, width] at *
        dsimp [offset] at hdecomp
        omega
      calc
        separatedLeftInverseIndex base k gadget circle target.val =
            base + k * gadget + occurrence.val * circle +
              circleSlot.val := by
          simp [separatedLeftInverseIndex, hbase, hgadget,
            occurrence, circleSlot, slot, offset, width]
        _ = ((separatedToInterleavedLeftIndex base k gadget circle).symm
            target).val := by
          rw [← htarget]
          simp [separatedCircleLeftIndex_val]

/-- The bit encoding of pairs of `natBitEncoding` and `natBitEncoding`. -/
abbrev LeftIndexBinaryPair :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- The parameters of the inverse left-row table: two pairs of numbers. -/
abbrev LeftIndexBinaryParameters :=
  (ℕ × ℕ) × (ℕ × ℕ)

/-- The bit encoding of pairs of `LeftIndexBinaryPair` and `LeftIndexBinaryPair`. -/
abbrev LeftIndexBinaryParametersBits :=
  prodBitEncoding LeftIndexBinaryPair LeftIndexBinaryPair

/-- A source-paid binary arithmetic readout for one inverse-table
entry. The outer table printer supplies all four parameters in unary
and enumerates only as many target entries as those markers pay for. -/
noncomputable def separatedLeftInverseIndexBinaryProgram :
    Program (LeftIndexBinaryParameters × ℕ) ℕ
      (prodBitEncoding LeftIndexBinaryParametersBits natBitEncoding)
      natBitEncoding := by
  let B := natBitEncoding
  let BB := LeftIndexBinaryPair
  let Params := LeftIndexBinaryParametersBits
  let Input := prodBitEncoding Params B
  let parameters : Program _ _ Input Params :=
    projectFirst Params B
  let target : Program _ _ Input B :=
    projectSecond Params B
  let baseK : Program _ _ Input BB :=
    (projectFirst BB BB).comp parameters
  let gadgetCircle : Program _ _ Input BB :=
    (projectSecond BB BB).comp parameters
  let base : Program _ _ Input B :=
    (projectFirst B B).comp baseK
  let k : Program _ _ Input B :=
    (projectSecond B B).comp baseK
  let gadget : Program _ _ Input B :=
    (projectFirst B B).comp gadgetCircle
  let circle : Program _ _ Input B :=
    (projectSecond B B).comp gadgetCircle
  let width : Program _ _ Input B :=
    add.comp (gadget.fanout circle)
  let offset : Program _ _ Input B :=
    subtract.comp (target.fanout base)
  let quotientRemainder : Program _ _ Input BB :=
    naturalDivMod.comp (offset.fanout width)
  let occurrence : Program _ _ Input B :=
    (projectFirst B B).comp quotientRemainder
  let slot : Program _ _ Input B :=
    (projectSecond B B).comp quotientRemainder
  let baseCase : Program _ _ Input boolBitEncoding :=
    lessThan.comp (target.fanout base)
  let gadgetCase : Program _ _ Input boolBitEncoding :=
    lessThan.comp (slot.fanout gadget)
  let occurrenceGadget : Program _ _ Input B :=
    multiplication.comp (occurrence.fanout gadget)
  let baseGadget : Program _ _ Input B :=
    add.comp (base.fanout occurrenceGadget)
  let gadgetValue : Program _ _ Input B :=
    add.comp (baseGadget.fanout slot)
  let kGadget : Program _ _ Input B :=
    multiplication.comp (k.fanout gadget)
  let occurrenceCircle : Program _ _ Input B :=
    multiplication.comp (occurrence.fanout circle)
  let circlePrefix : Program _ _ Input B :=
    add.comp ((add.comp (base.fanout kGadget)).fanout
      occurrenceCircle)
  let circleSlot : Program _ _ Input B :=
    subtract.comp (slot.fanout gadget)
  let circleValue : Program _ _ Input B :=
    add.comp (circlePrefix.fanout circleSlot)
  let insertedValue : Program _ _ Input B :=
    (selectByBool B).comp
      (gadgetCase.fanout (gadgetValue.fanout circleValue))
  let output : Program _ _ Input B :=
    (selectByBool B).comp
      (baseCase.fanout (target.fanout insertedValue))
  exact output.transport
    (fun input => separatedLeftInverseIndex
      input.1.1.1 input.1.1.2 input.1.2.1 input.1.2.2 input.2)
    (fun input => by
      rcases input with ⟨⟨⟨b, n⟩, ⟨g, c⟩⟩, t⟩
      simp [output, insertedValue, baseCase, gadgetCase,
        gadgetValue, circleValue, circlePrefix, circleSlot,
        occurrenceGadget, baseGadget, kGadget, occurrenceCircle,
        quotientRemainder, occurrence, slot, offset, width,
        base, k, gadget, circle, target,
        baseK, gadgetCircle, parameters,
        separatedLeftInverseIndex])

/-- The inverse index program computes the separated left inverse index. -/
@[simp] theorem separatedLeftInverseIndexBinaryProgram_run
    (base k gadget circle target : ℕ) :
    separatedLeftInverseIndexBinaryProgram.run
      (((base, k), (gadget, circle)), target) =
        separatedLeftInverseIndex base k gadget circle target := rfl

/-- The bit encoding of pairs of `unaryNatBitEncoding` and `unaryNatBitEncoding`. -/
abbrev LeftIndexUnaryPair :=
  prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding

/-- The bit encoding of pairs of `LeftIndexUnaryPair` and `LeftIndexUnaryPair`. -/
abbrev LeftIndexUnaryParametersBits :=
  prodBitEncoding LeftIndexUnaryPair LeftIndexUnaryPair

/-- Unary input dimensions pay for every output frame. The printed
binary entries are computed by the checked arithmetic readout above,
once per enumerated physical marker. -/
noncomputable def separatedLeftInverseTableProgram :
    Program LeftIndexBinaryParameters (List ℕ)
      LeftIndexUnaryParametersBits
      (listBitEncoding natBitEncoding) := by
  let U := unaryNatBitEncoding
  let UU := LeftIndexUnaryPair
  let Input := LeftIndexUnaryParametersBits
  let baseK : Program _ _ Input UU :=
    projectFirst UU UU
  let gadgetCircle : Program _ _ Input UU :=
    projectSecond UU UU
  let base : Program _ _ Input U :=
    (projectFirst U U).comp baseK
  let k : Program _ _ Input U :=
    (projectSecond U U).comp baseK
  let gadget : Program _ _ Input U :=
    (projectFirst U U).comp gadgetCircle
  let circle : Program _ _ Input U :=
    (projectSecond U U).comp gadgetCircle
  let width : Program _ _ Input U :=
    addUnary.comp (gadget.fanout circle)
  let total : Program _ _ Input U :=
    addUnary.comp (base.fanout
      (mulUnary.comp (k.fanout width)))
  let targets : Program _ _ Input
      (listBitEncoding natBitEncoding) :=
    unaryRange.comp total
  let binaryPair : Program (ℕ × ℕ) (ℕ × ℕ) UU
      LeftIndexBinaryPair :=
    unaryToBinary.parallel unaryToBinary
  let binaryParameters :
      Program LeftIndexBinaryParameters
        LeftIndexBinaryParameters Input
          LeftIndexBinaryParametersBits :=
    binaryPair.parallel binaryPair
  exact (retainedWordRow
    separatedLeftInverseIndexBinaryProgram).comp
      (binaryParameters.fanout targets)

/-- The paid program prints precisely the inverse table of the
separated-to-interleaved equivalence, with no positive-width premise. -/
@[simp] theorem separatedLeftInverseTableProgram_run
    (base k gadget circle : ℕ) :
    separatedLeftInverseTableProgram.run
      ((base, k), (gadget, circle)) =
        separatedLeftInverseTable base k gadget circle := by
  have hmap :
      (List.range (base + k * (gadget + circle))).map
          (separatedLeftInverseIndex base k gadget circle) =
        List.ofFn (fun target : Fin (base + k * (gadget + circle)) =>
          separatedLeftInverseIndex base k gadget circle target.val) := by
    rw [List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range]
    simp only [List.map_map, Function.comp_def]
  have htable :
      List.ofFn (fun target : Fin (base + k * (gadget + circle)) =>
        separatedLeftInverseIndex base k gadget circle target.val) =
        separatedLeftInverseTable base k gadget circle := by
    unfold separatedLeftInverseTable
    apply congrArg List.ofFn
    funext target
    exact separatedLeftInverseIndex_eq_symm
      base k gadget circle target
  calc
    separatedLeftInverseTableProgram.run
        ((base, k), (gadget, circle)) =
      (List.range (base + k * (gadget + circle))).map
        (separatedLeftInverseIndex base k gadget circle) := by
      simp [separatedLeftInverseTableProgram]
    _ = _ := hmap
    _ = _ := htable

/-- The separated left inverse table program has `base + k * (gadget + circle)` entries. -/
@[simp] theorem separatedLeftInverseTableProgram_length
    (base k gadget circle : ℕ) :
    (separatedLeftInverseTableProgram.run
      ((base, k), (gadget, circle))).length =
        base + k * (gadget + circle) := by
  rw [separatedLeftInverseTableProgram_run,
    separatedLeftInverseTable_length]

end SymPlGH.Bridge
