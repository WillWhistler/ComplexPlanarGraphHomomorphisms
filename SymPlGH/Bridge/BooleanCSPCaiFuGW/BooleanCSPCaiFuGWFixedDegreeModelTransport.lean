module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFixedDegreeSelection
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryModelHardnessTransport
public import SymPlGH.Bridge.Challenge.ChallengeHolantOutputSize

/-!
# Fixed-degree GW model to the degree-three/four source

Kowalczyk's fixed-degree planar hard theorem would be stated on a
single equality arity `k`.  This module pays for embedding that exact
physical source into the degree-three/four model and
uses the algebraic selection of `k = 3` or `4`.  The fixed-degree hard
theorems are explicit premises; no #P-hardness is asserted here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A planar one-binary source with every physical equality vertex of
the same prescribed degree `k`, retaining its complete rotation code. -/
abbrev CaiFuGWBinaryPlaneFixedDegreeModel
    (P : Presentation 2) (k : ℕ) :=
  { input : CaiFuGWBinaryPlaneDegree34Model P //
    ∀ row ∈ input.val.val.left, row.ports.length = k }

/-- The bit encoding of `CaiFuGWBinaryPlaneFixedDegreeModel P k`. -/
noncomputable def caiFuGWBinaryPlaneFixedDegreeModelBitEncoding
    (P : Presentation 2) (k : ℕ) :
    SymPlGH.BitEncoding (CaiFuGWBinaryPlaneFixedDegreeModel P k) :=
  SymPlGH.BitEncoding.restrict
    (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
    (fun input => ∀ row ∈ input.val.val.left,
      row.ports.length = k)

/-- Erasing the extra degree certificate is a standard TM2 program;
the physical `RawCode`, ordered ports and encoded word are identical. -/
noncomputable def caiFuGWBinaryPlaneFixedToDegree34Program
    (P : Presentation 2) (k : ℕ) :
    Program (CaiFuGWBinaryPlaneFixedDegreeModel P k)
      (CaiFuGWBinaryPlaneDegree34Model P)
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P k)
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P) :=
  Program.eraseSubtype
    (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
    (fun input => ∀ row ∈ input.val.val.left,
      row.ports.length = k)

/-- The fixed-degree to degree-three-and-four program keeps the underlying model. -/
@[simp] theorem caiFuGWBinaryPlaneFixedToDegree34Program_run
    (P : Presentation 2) (k : ℕ)
    (input : CaiFuGWBinaryPlaneFixedDegreeModel P k) :
    (caiFuGWBinaryPlaneFixedToDegree34Program P k).run input =
      input.val := rfl

/-- The one-query model inclusion has no scalar correction. -/
noncomputable def caiFuGWBinaryPlaneFixedToDegree34FiniteQuery
    (P : Presentation 2) (k : ℕ) :
    StructuredFiniteQuery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P k)
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel P k =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val.val)
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val) :=
  ({ transformProgram :=
       caiFuGWBinaryPlaneFixedToDegree34Program P k
     recoverProgram :=
       projectSecond
         (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P k)
         (valueBitEncoding P)
     correct := fun _ => rfl } :
    ProgramRecovery
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P k)
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel P k =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val.val)
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val)).toStructuredFiniteQuery 0

/-- The source answer bound restricts from official planar inputs to
the exact degree-three/four model. -/
theorem caiFuGWBinaryPlaneDegree34_polynomialOutputSize
    (P : Presentation 2) :
    PolynomialOutputSize
      (caiFuGWBinaryPlaneDegree34ModelBitEncoding P)
      (valueBitEncoding P)
      (fun input : CaiFuGWBinaryPlaneDegree34Model P =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val) := by
  obtain ⟨constant, exponent, hbound⟩ :=
    planarHolantTarget_polynomialOutputSize
      (caiFuBoundedCopyPresentation P 4)
  exact ⟨constant, exponent, fun input => hbound input.val⟩

/-- The exact adaptive #P-hardness assertion for one prescribed
physical equality arity. This is the source input from the fixed-k
classification, not a theorem established by this module. -/
def CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
    (P : Presentation 2) (k : ℕ) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (StructuredAdaptiveFiniteQuery
      bitstringEncoding
      (caiFuGWBinaryPlaneFixedDegreeModelBitEncoding P k)
      natBitEncoding (valueBitEncoding P)
      problem.count
      (fun input : CaiFuGWBinaryPlaneFixedDegreeModel P k =>
        planarHolantTarget (caiFuBoundedCopyPresentation P 4)
          input.val.val))

/-- Exact fixed-degree model hardness passes to the physical union
of equality degrees three and four through the paid identity query. -/
theorem CaiFuGWBinaryPlaneDegree34ModelEncodedHard.of_fixedDegree
    (P : Presentation 2) (k : ℕ)
    (hfixed : CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard P k) :
    CaiFuGWBinaryPlaneDegree34ModelEncodedHard P := by
  intro problem
  obtain ⟨outer⟩ := hfixed problem
  exact ⟨outer.compOfOracleOutputSize
    (caiFuGWBinaryPlaneFixedToDegree34FiniteQuery P k) []
    (caiFuGWBinaryPlaneDegree34_polynomialOutputSize P)⟩

/-- The two fixed-arity hard inputs implied by Kowalczyk's Theorem 21
suffice for the uniform degree-three/four GW model hard seed.  The
choice of arity is proved by `guoWilliams_outsideEasy_select_degree_three_or_four`;
the actual fixed-arity hardness premises remain visible. -/
theorem CaiFuGWBinaryPlaneDegree34HardSeed.of_fixedDegrees
    (P : Presentation 2)
    (hthree : ∀ x y z : P.K,
      ¬ GuoWilliamsFixedDegreePlanarEasyEquations 3 x y z →
        CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
          (caiFuGWBinarySinglePresentation P
            (caiFuSymmetricBinaryMatrix x y z)) 3)
    (hfour : ∀ x y z : P.K,
      ¬ GuoWilliamsFixedDegreePlanarEasyEquations 4 x y z →
        CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
          (caiFuGWBinarySinglePresentation P
            (caiFuSymmetricBinaryMatrix x y z)) 4) :
    CaiFuGWBinaryPlaneDegree34HardSeed P := by
  intro x y z hnotEasy
  rcases guoWilliams_outsideEasy_select_degree_three_or_four
      x y z hnotEasy with hbadThree | hbadFour
  · exact CaiFuGWBinaryPlaneDegree34ModelEncodedHard.of_fixedDegree
      _ 3 (hthree x y z hbadThree)
  · exact CaiFuGWBinaryPlaneDegree34ModelEncodedHard.of_fixedDegree
      _ 4 (hfour x y z hbadFour)

end SymPlGH.Bridge
