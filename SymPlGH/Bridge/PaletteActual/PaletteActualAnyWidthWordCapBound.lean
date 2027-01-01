module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix
public import SymPlGH.Bridge.Palette.PaletteGadgetEncodedLabelBudget
public import SymPlGH.Diagram.OrderedGadgetBoundedLabelSize
public import Mathlib.Tactic

/-!
# A polynomial unary cap from explicit structural budgets

The public width, initial item-count budget, generator item-count budget,
and word length determine a polynomial cap for every physical prefix
code. The fixed-palette label bound controls complete signature payloads.
The two item-count budgets are explicit unary resources: an arbitrary
source gadget may encode many disconnected circles in binary, so its
item count must not silently be treated as paid for by its raw code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The complete public operator word is bounded by its physical item
count and the fixed-palette vertex-label budget. -/
theorem actualPaletteFixedWidthOperator_encodedSize_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (gadget : ActualPaletteFixedWidthOperator palette width) :
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding).size gadget.asAnyWidth ≤
      2 *
          (2001 *
            (((2 * paletteSignatureEncodedBound palette
                signatureEncoding + 5) * 1001 + 1) ^ 3)) *
        (gadget.val.itemCount + 1) ^ 9 +
      1 + 2 * (width + 1) := by
  obtain ⟨_hplanar, cert, _hstandard⟩ := gadget.property
  have hraw := rawBacked_size_le_monomial_of_bounded_labels
    signatureEncoding gadget.val
    (paletteSignatureEncodedBound palette signatureEncoding)
    (fun vertex => cert.signature_encodedSize_le
      signatureEncoding vertex)
  have hsize :
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size gadget.asAnyWidth =
        2 * (rawBackedBitEncoding signatureEncoding).size gadget.val +
          1 + 2 * (width + 1) := by
    change (anyWidthOperatorBitEncoding signatureEncoding).size
      (⟨width, gadget.val⟩ : AnyWidthOperator F d) = _
    change (prodBitEncoding
      (anyWidthGadgetBitEncoding signatureEncoding)
      unaryNatBitEncoding).size
        (rawOperator (⟨width, gadget.val⟩ :
          AnyWidthOperator F d)) = _
    rw [prodBitEncoding_size, unaryNatBitEncoding_size]
    rfl
  rw [hsize]
  have htwice := Nat.mul_le_mul_left 2 hraw
  calc
    2 * (rawBackedBitEncoding signatureEncoding).size gadget.val +
        1 + 2 * (width + 1) ≤
      2 * ((2001 *
          (((2 * paletteSignatureEncodedBound palette
              signatureEncoding + 5) * 1001 + 1) ^ 3)) *
        (gadget.val.itemCount + 1) ^ 9) +
          1 + 2 * (width + 1) := by omega
    _ = _ := by ring

/-- Every prefix of a homogeneous source-paid actual word has item count
at most the initial count plus the sum of the per-entry budgets. -/
theorem actualPaletteAnyWidthWordStep_stateAfter_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width bound : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width))
    (hentries : ∀ entry ∈ entries, entry.val.itemCount ≤ bound) :
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth
          (entries.map ActualPaletteFixedWidthOperator.asAnyWidth) =
        result.asAnyWidth ∧
      result.val.itemCount ≤
        initial.val.itemCount + entries.length * bound := by
  induction entries generalizing initial with
  | nil => exact ⟨initial, rfl, by simp⟩
  | cons entry rest ih =>
      let next := (actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run (initial.asAnyWidth, entry.asAnyWidth)
      have hvalue : next.val =
          (⟨width, initial.val.verticalCompose entry.val⟩ :
            AnyWidthOperator F d) :=
        actualPaletteAnyWidthWordStepProgram_run_sameWidth
          palette signatureEncoding width initial.val entry.val
            initial.property entry.property
      have hallowed : initial.val.verticalCompose entry.val ∈
          (paletteRectangularGadgetClass palette).allowed
            width width := by
        have h := next.property
        rw [hvalue] at h
        exact h
      let nextFixed : ActualPaletteFixedWidthOperator palette width :=
        ⟨initial.val.verticalCompose entry.val, hallowed⟩
      have hnext : next = nextFixed.asAnyWidth := by
        apply Subtype.ext
        exact hvalue
      have hrest : ∀ member ∈ rest,
          member.val.itemCount ≤ bound := by
        intro member hmember
        exact hentries member (by simp [hmember])
      obtain ⟨result, hresult, hbound⟩ := ih nextFixed hrest
      have hstep := OrderedGadget.itemCount_verticalCompose_add_three_mul_le
        initial.val entry.val
      have hentry : entry.val.itemCount ≤ bound :=
        hentries entry (by simp)
      refine ⟨result, ?_, ?_⟩
      · change stateAfter
            (actualPaletteAnyWidthWordStepProgram palette
              signatureEncoding).run next
            (rest.map ActualPaletteFixedWidthOperator.asAnyWidth) =
          result.asAnyWidth
        rw [hnext]
        exact hresult
      · dsimp [nextFixed] at hbound
        simp only [List.length_cons, add_mul, one_mul] at *
        omega

/-- A polynomial cap in four unary resources. The coefficient depends
only on the fixed palette and signature encoding. -/
noncomputable def actualPaletteWordPrefixCap
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget wordLength : ℕ) : ℕ :=
  2 *
      (2001 *
        (((2 * paletteSignatureEncodedBound palette
            signatureEncoding + 5) * 1001 + 1) ^ 3)) *
    (initialBudget + wordLength * generatorBudget + 1) ^ 9 +
  1 + 2 * (width + 1)

/-- The displayed cap is polynomial of degree at most 18 in the four
unary source resources, with a coefficient fixed by the palette and
signature encoding. -/
theorem actualPaletteWordPrefixCap_le_monomial
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget wordLength : ℕ) :
    actualPaletteWordPrefixCap palette signatureEncoding
        width initialBudget generatorBudget wordLength ≤
      (2 *
          (2001 *
            (((2 * paletteSignatureEncodedBound palette
                signatureEncoding + 5) * 1001 + 1) ^ 3)) + 3) *
        (width + initialBudget + generatorBudget + wordLength + 1) ^ 18 := by
  let N := width + initialBudget + generatorBudget + wordLength
  let K := 2001 *
    (((2 * paletteSignatureEncodedBound palette
        signatureEncoding + 5) * 1001 + 1) ^ 3)
  have hwidth : width ≤ N := by dsimp [N]; omega
  have hinitial : initialBudget ≤ N := by dsimp [N]; omega
  have hgenerator : generatorBudget ≤ N := by dsimp [N]; omega
  have hlength : wordLength ≤ N := by dsimp [N]; omega
  have hproduct : wordLength * generatorBudget ≤ N * N :=
    Nat.mul_le_mul hlength hgenerator
  have hbase :
      initialBudget + wordLength * generatorBudget + 1 ≤
        (N + 1) ^ 2 := by
    nlinarith [hproduct]
  have hpower :
      (initialBudget + wordLength * generatorBudget + 1) ^ 9 ≤
        (N + 1) ^ 18 := by
    calc
      _ ≤ ((N + 1) ^ 2) ^ 9 := Nat.pow_le_pow_left hbase 9
      _ = (N + 1) ^ 18 := by
        simpa only [show (2 : ℕ) * 9 = 18 by decide] using
          (pow_mul (N + 1) 2 9).symm
  have hone : 1 ≤ (N + 1) ^ 18 :=
    Nat.one_le_pow 18 (N + 1) (by omega)
  have hwidthPower : width + 1 ≤ (N + 1) ^ 18 := by
    have hlinear : N + 1 ≤ (N + 1) ^ 18 := by
      simpa only [pow_one] using Nat.pow_le_pow_right
        (by omega : 1 ≤ N + 1) (by omega : 1 ≤ 18)
    omega
  have hterm := Nat.mul_le_mul_left (2 * K) hpower
  change 2 * K *
      (initialBudget + wordLength * generatorBudget + 1) ^ 9 +
        1 + 2 * (width + 1) ≤
      (2 * K + 3) * (N + 1) ^ 18
  have hsum :
      2 * K * (N + 1) ^ 18 +
          (N + 1) ^ 18 + 2 * (N + 1) ^ 18 =
        (2 * K + 3) * (N + 1) ^ 18 := by
    rw [add_mul]
    omega
  calc
    2 * K *
        (initialBudget + wordLength * generatorBudget + 1) ^ 9 +
          1 + 2 * (width + 1) ≤
      2 * K * (N + 1) ^ 18 +
        (N + 1) ^ 18 + 2 * (N + 1) ^ 18 := by omega
    _ = (2 * K + 3) * (N + 1) ^ 18 := hsum

/-- The explicit polynomial cap covers every true machine state of a
homogeneous actual word. The budget hypotheses remain visible; no
claim is made that binary circle counts pay for item count. -/
theorem actualPaletteWordPrefixCap_covers
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width))
    (hinitial : initial.val.itemCount ≤ initialBudget)
    (hentries : ∀ entry ∈ entries,
      entry.val.itemCount ≤ generatorBudget)
    (consumed remaining : List (ActualPaletteAnyWidthOperator palette))
    (hsplit : entries.map ActualPaletteFixedWidthOperator.asAnyWidth =
      consumed ++ remaining) :
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        width initialBudget generatorBudget entries.length := by
  let taken := entries.take consumed.length
  have hprefixMap :
      taken.map ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed := by
    have ht := congrArg (fun list => list.take consumed.length) hsplit
    simpa [taken] using ht
  have hprefixEntries : ∀ entry ∈ taken,
      entry.val.itemCount ≤ generatorBudget := by
    intro entry hentry
    exact hentries entry (List.mem_of_mem_take hentry)
  obtain ⟨result, hresult, hitem⟩ :=
    actualPaletteAnyWidthWordStep_stateAfter_itemCount_le
      palette signatureEncoding width generatorBudget
      initial taken hprefixEntries
  rw [← hprefixMap, hresult]
  have hlength : taken.length ≤ entries.length := by
    simp [taken, List.length_take]
  have hbudget : result.val.itemCount ≤
      initialBudget + entries.length * generatorBudget := by
    have hmul : taken.length * generatorBudget ≤
        entries.length * generatorBudget :=
      Nat.mul_le_mul_right _ hlength
    omega
  have hcode := actualPaletteFixedWidthOperator_encodedSize_le
    palette signatureEncoding width result
  unfold actualPaletteWordPrefixCap
  exact hcode.trans (by gcongr)

/-- Supplying the displayed polynomial unary cap makes the standard TM2
exact. Its actual output has the chronological matrix product of all
complete source-paid generator codes. -/
theorem actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_budgets
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (entries : List (ActualPaletteFixedWidthOperator palette width))
    (hinitial : initial.val.itemCount ≤ initialBudget)
    (hentries : ∀ entry ∈ entries,
      entry.val.itemCount ≤ generatorBudget) :
    let cap := actualPaletteWordPrefixCap palette signatureEncoding
      width initialBudget generatorBudget entries.length
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, initial.asAnyWidth),
            entries.map ActualPaletteFixedWidthOperator.asAnyWidth) =
        (cap, result.asAnyWidth) ∧
      result.val.operatorMatrix =
        actualPaletteWordMatrix initial entries := by
  dsimp only
  apply actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_prefixBound
    palette signatureEncoding width
    (actualPaletteWordPrefixCap palette signatureEncoding
      width initialBudget generatorBudget entries.length)
    initial entries
  intro consumed remaining hsplit
  exact actualPaletteWordPrefixCap_covers
    palette signatureEncoding width initialBudget generatorBudget
    initial entries hinitial hentries consumed remaining hsplit

end SymPlGH.Bridge
