module

public import SymPlGH.Core.Native.NativeWordAddressedTrace
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic.Linarith

/-!
# Compile an addressed word edit trace in polynomial time

The bound charges the actual printed input tape, including every
semantic name and saved cursor path. Typed cuts keep the word
height bound and do not duplicate letter rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NativeOwner

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev NativeWordAddressedTraceProgram.N := natBitEncoding
open NativeWordAddressedTraceProgram
abbrev NativeWordAddressedTraceProgram.Name := optionBitEncoding (prodBitEncoding N boolBitEncoding)
private abbrev Input := listBitEncoding addressedWordEditBits
private abbrev State := addressedWordStateBits

/-- Bound the actual encoding by the number of written instructions
and the bit length of their semantic names. The proof is independent
of the lengths of the words denoted by those instructions. -/
theorem WordDag.addressedWordBits_bound {n : ℕ} (d : WordDag ℕ n) (width nameBits : ℕ)
    (fits : n ≤ width)
    (names : ∀ row ∈ d.addressedWord, Name.size row.1 ≤ nameBits) :
    addressedWordBits.size d.addressedWord ≤ 2*(width*(2*nameBits+3*width+11)+1) := by
  have rowSize (row : AddressedWordRow) (member : row ∈ d.addressedWord) :
      addressedWordRowBits.size row ≤ 2*nameBits+3*width+10 := by
    have bound := d.addressedWord_rowSize_le member
    change addressedWordRowBits.size row ≤ 2*Name.size row.1+3*n+10 at bound
    have name := names row member
    omega
  have table := listBitEncoding_size_le addressedWordRowBits d.addressedWord (2*nameBits+3*width+10) rowSize
  rw [WordDag.addressedWord_length] at table
  exact table.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ fits) _))

/-- The cumulative physical constructor and cut counts give the
bit bound for the current compiler table once semantic names fit. -/
theorem WordDag.EditTrace.addressedWordBits_bound {n born cuts : ℕ} {d : WordDag ℕ n}
    (trace : EditTrace ℕ d born cuts) (nameLimit : ℕ)
    (names : ∀ a ∈ d.addressedWord.filterMap Prod.fst, N.size a.1 ≤ nameLimit) :
    let width := born+2*born*cuts
    addressedWordBits.size d.addressedWord ≤ 2*(width*(4*nameLimit+3*width+17)+1) := by
  intro width
  have bounded (row : AddressedWordRow) (member : row ∈ d.addressedWord) : Name.size row.1 ≤ 2*nameLimit+3 := by
    cases printed : row.1 with
    | none => simp only [Name,optionBitEncoding_size_none]; omega
    | some a =>
      have present : a ∈ d.addressedWord.filterMap Prod.fst := List.mem_filterMap.mpr ⟨row,member,printed⟩
      have fit := names a present
      rw [optionBitEncoding_size_some,prodBitEncoding_size,boolBitEncoding_size]
      omega
  have read := d.addressedWordBits_bound width (2*nameLimit+3) trace.size_and_height.1 bounded
  rw [show 2*(2*nameLimit+3)+3*width+11 = 4*nameLimit+3*width+17 by omega] at read
  exact read

end SymPlGH.NativeOwner
