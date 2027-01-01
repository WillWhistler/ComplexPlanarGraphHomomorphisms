module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePrefixPrincipal

/-!
# Literal agreement on a dense principal prefix

This relation records unchanged width, row count, and coefficients
on the processed principal square. It composes across elementary
Smith operations without referring to the active suffix entries.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Two dense systems agree on the processed principal square. -/
def DensePrincipalAgreement (start : ℕ)
    (input output : DenseSystemWord) : Prop :=
  output.1 = input.1 ∧
    output.2.length = input.2.length ∧
      ∀ (row : ℕ) (_hrow : row < input.2.length),
        row < start →
          ∀ (column : ℕ) (_hcolumn : column < input.1),
            column < start →
              ((output.2[row]?.getD ([], 0)).1[column]?.getD 0) =
                ((input.2[row]?.getD ([], 0)).1[column]?.getD 0)

/-- Principal agreement composes with literal width and row-count
transport. -/
theorem densePrincipalAgreement_trans
    (start : ℕ) (first middle last : DenseSystemWord)
    (hfirst : DensePrincipalAgreement start first middle)
    (hlast : DensePrincipalAgreement start middle last) :
    DensePrincipalAgreement start first last := by
  refine ⟨hlast.1.trans hfirst.1,
    hlast.2.1.trans hfirst.2.1, ?_⟩
  intro row hrow hbefore column hcolumn hcolumnBefore
  have hrowMiddle : row < middle.2.length := by
    rw [hfirst.2.1]
    exact hrow
  have hcolumnMiddle : column < middle.1 := by
    rw [hfirst.1]
    exact hcolumn
  exact (hlast.2.2 row hrowMiddle hbefore column
    hcolumnMiddle hcolumnBefore).trans
      (hfirst.2.2 row hrow hbefore column hcolumn
        hcolumnBefore)

/-- Principal agreement and an output cut transport the old
diagonal prefix. -/
theorem DensePrincipalAgreement.prefix
    (start : ℕ) (input output : DenseSystemWord)
    (hagreement : DensePrincipalAgreement start input output)
    (hprefix : DenseDiagonalPrefix start input)
    (hcut : DenseProcessedBlockSeparated start output) :
    DenseDiagonalPrefix start output :=
  denseDiagonalPrefix_of_principal start input output
    hagreement.1 hagreement.2.1 hprefix hcut
      hagreement.2.2

/-- Swapping two active rows leaves the processed principal square
unchanged. -/
theorem denseSwapSystem_principalAgreement
    (start : ℕ) (system : DenseSystemWord)
    (first second : Fin system.2.length)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val) :
    DensePrincipalAgreement start system
      (denseSwapSystem first.val second.val system) := by
  refine ⟨rfl, by simp [denseSwapSystem], ?_⟩
  intro row hrow hbefore column _ _
  have hsame := denseSwapSystem_beforeRow start system first
    second ⟨row, hrow⟩ hfirst hsecond hbefore
  rw [hsame]
  simp [List.getElem?_eq_getElem hrow]

/-- Swapping two active columns leaves the processed principal
square unchanged in every canonical row. -/
theorem denseSwapColumnSystem_principalAgreement
    (modulus start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (first second : Fin system.1)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val) :
    DensePrincipalAgreement start system
      (denseSwapColumnSystem first.val second.val system) := by
  refine ⟨rfl, by simp [denseSwapColumnSystem], ?_⟩
  intro row hrow hbefore column hcolumn hcolumnBefore
  have hsame := denseSwapColumnSystem_beforeColumn
    modulus start system hvalid first second hfirst hsecond
    ⟨row, hrow⟩ ⟨column, hcolumn⟩ hcolumnBefore
  simpa [List.getElem?_eq_getElem hrow] using hsame

/-- The source-paid row sweep preserves the processed principal
square when its printed output has the canonical shape. -/
theorem denseClearRowSuffixProgram_principalAgreement
    (p exponent start : ℕ)
    (input output : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) input)
    (hstartRow : start < input.2.length)
    (hstartColumn : start < input.1)
    (houtput : ((denseClearRowSuffixProgram p exponent).run
      (start, input)).2.2 = output)
    (hwidth : output.1 = input.1)
    (hrows : output.2.length = input.2.length) :
    DensePrincipalAgreement start input output := by
  refine ⟨hwidth, hrows, ?_⟩
  intro row hrow hbefore column _ _
  have hsame := denseClearRowSuffixProgram_otherRow
    p exponent start row input hvalid hstartRow hstartColumn
      hrow (Nat.le_of_lt hbefore)
  rw [houtput] at hsame
  rw [hsame]
  simp [List.getElem?_eq_getElem hrow]

/-- The source-paid column/coset sweep preserves the processed
principal square when its printed matrix has the canonical shape. -/
theorem denseClearColumnSuffixProgram_principalAgreement
    (p exponent start : ℕ)
    (input output : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) input)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hcosetWidth : coset.1 = input.1)
    (hstartRow : start < input.2.length)
    (hstartColumn : start < input.1)
    (houtput : ((denseClearColumnSuffixProgram p exponent).run
      (start, (input, coset))).2.2.1 = output)
    (hwidth : output.1 = input.1)
    (hrows : output.2.length = input.2.length) :
    DensePrincipalAgreement start input output := by
  refine ⟨hwidth, hrows, ?_⟩
  intro row hrow _ column hcolumn hcolumnBefore
  have hsame := denseClearColumnSuffixProgram_otherColumn
    p exponent start row column input coset hvalid hcoset
      hcosetWidth hstartRow hstartColumn hrow hcolumn
      (Nat.le_of_lt hcolumnBefore)
  rw [houtput] at hsame
  exact hsame

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
