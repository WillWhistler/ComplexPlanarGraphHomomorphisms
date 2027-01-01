module

public import SymPlGH.Problem.PresentationPfaffianStateSize

/-!
# From scalar bounds to a complete Pfaffian fold-state bound

The generic TM2 threaded host needs a polynomial bound on the entire
encoded state after every physical prefix. For valid even-square skew
states, row count only decreases. Thus a uniform polynomial bound on
each field entry and on the accumulator, measured in the original input
word, implies the required global state bound. The unproved arithmetic
content is made explicit as `PresentedPfaffianScalarEnvelope`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

noncomputable abbrev rowEncoding_pfaffianScalarEnvelope
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding

/-- A single polynomial bounds all field entries and the accumulator
at every valid physical prefix, using the *original* fold-input size.
The prefix/suffix equality is the exact one in the standard TM2 host. -/
def PresentedPfaffianScalarEnvelope
    {d : ℕ} (P : Presentation d)
    (scalarBound : Polynomial ℕ) : Prop :=
  ∀ initial markers consumed remaining,
    markers = consumed ++ remaining →
      let final := stateAfter
        (presentedPfaffianFoldClient P).run
        initial consumed
      let inputSize :=
        (inputEncoding
          (presentedPfaffianStateEncoding P)
          (rowEncoding_pfaffianScalarEnvelope P)).size (initial, markers)
      P.bitEncoding.size final.val.2 ≤
          scalarBound.eval inputSize ∧
        ∀ m
          (matrix : Matrix (Fin (2 * m))
            (Fin (2 * m)) P.K),
          final.val.1 = presentationMatrixRows matrix →
          ∀ i j,
            P.bitEncoding.size (matrix i j) ≤
              scalarBound.eval inputSize

/-- The Pfaffian fold does not increase the number of rows. -/
theorem presentedPfaffianStateAfter_rows_length_le
    {d : ℕ} (P : Presentation d)
    (initial : PresentedPfaffianState P)
    (consumed : List (List P.K)) :
    ((stateAfter
      (presentedPfaffianFoldClient P).run
      initial consumed).val.1).length ≤
        initial.val.1.length := by
  change
    ((consumed.foldl
      (fun state _ =>
        (presentedPfaffianStepProgram P).run state)
      initial).val.1).length ≤ _
  rw [foldl_presentedPfaffianStep_val]
  exact foldl_presentationNumericPfaffianStep_rows_length_le
    P consumed initial.val

/-- The number of initial rows is at most the input size. -/
theorem presentedPfaffianInitial_rows_length_le_inputSize
    {d : ℕ} (P : Presentation d)
    (initial : PresentedPfaffianState P)
    (markers : List (List P.K)) :
    initial.val.1.length ≤
      (inputEncoding
        (presentedPfaffianStateEncoding P)
        (rowEncoding_pfaffianScalarEnvelope P)).size
          (initial, markers) := by
  have hrows := length_le_listBitEncodingSize
    (listBitEncoding P.bitEncoding)
    initial.val.1
  have hstate :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          initial.val.1 ≤
        (presentedPfaffianStateEncoding P).size
          initial := by
    change (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
        initial.val.1 ≤
      (prodBitEncoding
        (listBitEncoding
          (listBitEncoding P.bitEncoding))
        P.bitEncoding).size initial.val
    rw [prodBitEncoding_size]
    omega
  have hinput :
      (presentedPfaffianStateEncoding P).size
          initial ≤
        (inputEncoding
          (presentedPfaffianStateEncoding P)
          (rowEncoding_pfaffianScalarEnvelope P)).size
            (initial, markers) := by
    simp only [inputEncoding, prodBitEncoding_size]
    omega
  exact hrows.trans (hstate.trans hinput)

/-- The concrete polynomial obtained by inserting the scalar envelope
and original input-size bound into the exact nested-list size formula. -/
noncomputable def presentedPfaffianStatePolynomial
    (scalarBound : Polynomial ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let B := scalarBound
  2 * (2 * (X * (2 * (X * (B + 1) + 1) + 1) + 1)) +
    1 + B

/-- The Pfaffian state polynomial at `w` is `2 * (2 * (w * (2 * (w * (B w + 1) + 1) + 1) + 1)) + 1
    + B w`, with `B` the scalar bound. -/
theorem presentedPfaffianStatePolynomial_eval
    (scalarBound : Polynomial ℕ)
    (wordSize : ℕ) :
    (presentedPfaffianStatePolynomial
      scalarBound).eval wordSize =
      2 * (2 * (wordSize *
        (2 * (wordSize *
          (scalarBound.eval wordSize + 1) + 1) + 1) + 1)) +
        1 + scalarBound.eval wordSize := by
  simp [presentedPfaffianStatePolynomial]

/-- The scalar minor/product envelope is sufficient for the exact
standard TM2 host's global prefix-state size contract. -/
theorem presentedPfaffianIntermediateSizeBound_of_scalarEnvelope
    {d : ℕ} (P : Presentation d)
    (scalarBound : Polynomial ℕ)
    (henvelope : PresentedPfaffianScalarEnvelope
      P scalarBound) :
    ∃ budgetConstant exponent,
      PresentedPfaffianIntermediateSizeBound
        P budgetConstant exponent := by
  obtain ⟨budgetConstant, exponent, hpolynomial⟩ :=
    polynomial_eval_le_monomial
      (presentedPfaffianStatePolynomial scalarBound)
  refine ⟨budgetConstant, exponent, ?_⟩
  intro initial markers consumed remaining hsplit
  let final := stateAfter
    (presentedPfaffianFoldClient P).run
    initial consumed
  let W :=
    (inputEncoding
      (presentedPfaffianStateEncoding P)
      (rowEncoding_pfaffianScalarEnvelope P)).size
        (initial, markers)
  have hrows : final.val.1.length ≤ W :=
    (presentedPfaffianStateAfter_rows_length_le
      P initial consumed).trans
      (presentedPfaffianInitial_rows_length_le_inputSize
        P initial markers)
  obtain ⟨hacc, hentry⟩ :=
    henvelope initial markers consumed remaining hsplit
  have hphysical := presentedPfaffianState_size_le
    P final (scalarBound.eval W)
    (scalarBound.eval W) hentry hacc
  have hbounded :
      (presentedPfaffianStateEncoding P).size final ≤
        (presentedPfaffianStatePolynomial
          scalarBound).eval W := by
    rw [presentedPfaffianStatePolynomial_eval]
    exact hphysical.trans (by gcongr)
  change (presentedPfaffianStateEncoding P).size final ≤
    (monomialMajorant budgetConstant exponent).eval W
  exact hbounded.trans (by simpa using hpolynomial W)

end SymPlGH.Bridge
