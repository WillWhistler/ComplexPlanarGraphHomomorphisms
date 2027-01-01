module

public import SymPlGH.Bridge.PfaffianPhysicalPrefixCertificate
public import SymPlGH.Bridge.PfaffianScalarEnvelope

/-!
# Scalar bounds for every certified physical Pfaffian prefix

Active prefixes inherit the original-minor bound on matrix entries and
the factor-history bound on their accumulator. An absent-pivot prefix
has empty matrix and zero accumulator. A single explicit polynomial
dominates both cases in the original physical state word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Algorithm.Pfaffian

/-- The row list of a matrix determines the matrix. -/
theorem presentationMatrixRows_injective
    {K : Type} {n : ℕ} :
    Function.Injective
      (presentationMatrixRows (K := K) (n := n)) := by
  intro first second hrows
  have houter := List.ofFn_injective hrows
  funext i j
  have hinner := List.ofFn_injective
    (congrFun houter i)
  exact congrFun hinner j

/-- The polynomial bound on the scalars of every certified physical prefix. -/
noncomputable def pfaffianPhysicalScalarPolynomial
    {d : ℕ} (P : Presentation d) : Polynomial ℕ :=
  pfaffianAccumulatorHistoryPolynomial P +
    uniformMinorQuotientPolynomial P +
      Polynomial.C (P.bitEncoding.size 0)

/-- The scalars of a Pfaffian prefix certificate have bounded size. -/
theorem PfaffianPhysicalPrefixCertificate.scalar_size_le
    {d : ℕ} (P : Presentation d)
    {N : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {initial : P.K}
    {state : List (List P.K) × P.K}
    (hstate : PfaffianPhysicalPrefixCertificate
      P N original initial state) :
    let W := (prodBitEncoding
      (presentationNumericMatrixEncoding P)
      P.bitEncoding).size
        (presentationMatrixRows original, initial)
    P.bitEncoding.size state.2 ≤
        (pfaffianPhysicalScalarPolynomial P).eval W ∧
      ∀ m (matrix : Matrix (Fin (2 * m))
          (Fin (2 * m)) P.K),
        state.1 = presentationMatrixRows matrix →
        ∀ i j,
          P.bitEncoding.size (matrix i j) ≤
            (pfaffianPhysicalScalarPolynomial P).eval W := by
  let W := (prodBitEncoding
    (presentationNumericMatrixEncoding P)
    P.bitEncoding).size
      (presentationMatrixRows original, initial)
  let Wm := (presentationNumericMatrixEncoding P).size
    (presentationMatrixRows original)
  let Q := uniformMinorQuotientPolynomial P
  have hmatrix : Wm ≤ W := by
    simp only [W, Wm, prodBitEncoding_size]
    omega
  have hbudget :
      (pfaffianPhysicalScalarPolynomial P).eval W =
        (pfaffianAccumulatorHistoryPolynomial P).eval W +
          Q.eval W + P.bitEncoding.size 0 := by
    simp [pfaffianPhysicalScalarPolynomial, Q]
  cases hstate with
  | zero =>
      constructor
      · change P.bitEncoding.size 0 ≤
          (pfaffianPhysicalScalarPolynomial P).eval W
        rw [hbudget]
        omega
      · intro m matrix hrows i j
        have hlen := congrArg List.length hrows
        simp only [presentationMatrixRows,
          List.length_ofFn, List.length_nil] at hlen
        have hi := i.isLt
        omega
  | active k m current accumulator hskew history =>
      constructor
      · have hacc :=
          history.accumulator_size_le_uniformPolynomial P
        change P.bitEncoding.size accumulator ≤
          (pfaffianAccumulatorHistoryPolynomial P).eval W at hacc
        rw [hbudget]
        exact hacc.trans (by omega)
      · intro m' matrix hrows i j
        have hlen := congrArg List.length hrows
        simp only [presentationMatrixRows,
          List.length_ofFn] at hlen
        have hm : m' = m := by omega
        subst m'
        have hmatrixEq : matrix = current :=
          presentationMatrixRows_injective hrows.symm
        subst matrix
        have hentry :=
          PfaffianSchurProfile.current_entry_size_le_physicalRows
            P history.profile i j
        have hentryW :
            P.bitEncoding.size (current i j) ≤
              Q.eval W :=
          hentry.trans
            ((polynomial_eval_mono Q) hmatrix)
        change P.bitEncoding.size (current i j) ≤
          (pfaffianPhysicalScalarPolynomial P).eval W
        rw [hbudget]
        omega

/-- The actual proof-carrying TM2 fold satisfies a uniform scalar
envelope on every prefix. The bound depends only on the original encoded
fold input, independently of the pivot choices and prefix length. -/
theorem presentedPfaffian_scalarEnvelope
    {d : ℕ} (P : Presentation d) :
    PresentedPfaffianScalarEnvelope
      P (pfaffianPhysicalScalarPolynomial P) := by
  intro initial markers consumed remaining hsplit
  obtain ⟨N, original, hrows, hskew⟩ := initial.property
  let final := stateAfter
    (presentedPfaffianFoldClient P).run initial consumed
  let W := (prodBitEncoding
    (presentationNumericMatrixEncoding P)
    P.bitEncoding).size
      (presentationMatrixRows original, initial.val.2)
  let inputSize :=
    (inputEncoding
      (presentedPfaffianStateEncoding P)
      (listBitEncoding P.bitEncoding)).size
        (initial, markers)
  have hphysical : final.val =
      consumed.foldl
        (fun state _ => presentationNumericPfaffianStep P state)
        (presentationMatrixRows original, initial.val.2) := by
    change
      (consumed.foldl
        (fun state _ =>
          (presentedPfaffianStepProgram P).run state)
        initial).val = _
    rw [foldl_presentedPfaffianStep_val]
    rw [← hrows]
  have hcert : PfaffianPhysicalPrefixCertificate
      P N original initial.val.2 final.val := by
    rw [hphysical]
    exact PfaffianPhysicalPrefixCertificate.steps
      P hskew initial.val.2 consumed
  obtain ⟨hacc, hentry⟩ := hcert.scalar_size_le P
  have hstateSize :
      (presentedPfaffianStateEncoding P).size initial = W := by
    change (prodBitEncoding
      (presentationNumericMatrixEncoding P)
      P.bitEncoding).size initial.val =
        (prodBitEncoding
          (presentationNumericMatrixEncoding P)
          P.bitEncoding).size
            (presentationMatrixRows original,
              initial.val.2)
    simp only [prodBitEncoding_size, hrows]
  have hsize : W ≤ inputSize := by
    simp only [inputSize, prodBitEncoding_size]
    rw [hstateSize]
    omega
  have hmono :=
    (polynomial_eval_mono
      (pfaffianPhysicalScalarPolynomial P)) hsize
  constructor
  · exact hacc.trans hmono
  · intro m matrix hmatrix i j
    exact (hentry m matrix hmatrix i j).trans hmono

end SymPlGH.Bridge
