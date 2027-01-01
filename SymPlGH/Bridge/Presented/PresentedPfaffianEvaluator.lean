module

public import SymPlGH.Bridge.PfaffianPhysicalPrefixSize

/-!
# Certified fixed-field Pfaffian evaluator

The adaptive physical pivot fold has a polynomial intermediate-state
bound on every certified even-square skew matrix. This discharges the
literal state-size hypothesis of the standard two-tape Turing-machine
fold constructor and gives an exact polynomial-time evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

/-- The presented Pfaffian evaluation satisfies a polynomial intermediate size bound. -/
theorem presentedPfaffian_intermediateSizeBound
    {d : ℕ} (P : Presentation d) :
    ∃ budgetConstant exponent,
      PresentedPfaffianIntermediateSizeBound
        P budgetConstant exponent :=
  presentedPfaffianIntermediateSizeBound_of_scalarEnvelope
    P (pfaffianPhysicalScalarPolynomial P)
      (presentedPfaffian_scalarEnvelope P)

/-- An explicit `Program` witness, with the polynomial intermediate
budget selected from the proved bound. -/
noncomputable def certifiedPresentedPfaffianFoldProgram
    {d : ℕ} (P : Presentation d) :
    Program (PresentedSkewEvenRows P) P.K
      (presentedSkewEvenRowsEncoding P)
      P.bitEncoding :=
  let witness := presentedPfaffian_intermediateSizeBound P
  presentedPfaffianFoldProgram P
    (Classical.choose witness)
    (Classical.choose (Classical.choose_spec witness))
    (Classical.choose_spec (Classical.choose_spec witness))

/-- The Pfaffian fold program computes the Pfaffian of the skew rows. -/
@[simp] theorem certifiedPresentedPfaffianFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (rows : PresentedSkewEvenRows P) :
    (certifiedPresentedPfaffianFoldProgram P).run rows =
      presentedPfaffianFold P rows := by
  simp [certifiedPresentedPfaffianFoldProgram]

/-- The certified pivot fold computes the Pfaffian of a skew-symmetric matrix over the presented
    field. -/
theorem certifiedPresentedPfaffianFoldProgram_eq_pfaffian
    {d : ℕ} (P : Presentation d)
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    (certifiedPresentedPfaffianFoldProgram P).run
      ⟨presentationMatrixRows matrix,
        ⟨m, matrix, rfl, hskew⟩⟩ =
      pfaffian matrix := by
  rw [certifiedPresentedPfaffianFoldProgram_run,
    presentedPfaffianFold_eq_numericFold]
  exact presentationNumericPfaffianFold_eq_pfaffian
    P matrix hskew

end SymPlGH.Bridge
