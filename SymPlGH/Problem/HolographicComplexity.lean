module

public import SymPlGH.Problem.HolographicNetwork
public import SymPlGH.Bridge.Challenge.ChallengeReduction

/-!
# Exact complexity transfer under a fixed holographic basis change

The palette and basis matrix are fixed problem data. Input words encode
only raw planar codes, and the two presentations use the same number
field coordinates. The same TM2 machines therefore serve after the
semantic input bijection and Holant identity are proved.
-/

@[expose] public section

namespace SymPlGH.Problem.Holographic

open SymPlGH.Statement
open scoped Matrix

/-- Transforming a plane input does not change its encoding. -/
@[simp]
theorem encodePlaneInput_toTransformed
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : PlaneInput P) :
    encodePlaneInput (presentation P A)
        (toTransformedPlaneInput P A input) =
      encodePlaneInput P input :=
  rfl

/-- Transforming back a plane input does not change its encoding. -/
@[simp]
theorem encodePlaneInput_fromTransformed
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : PlaneInput (presentation P A)) :
    encodePlaneInput P ((planeInputEquiv P A).symm input) =
      encodePlaneInput (presentation P A) input :=
  rfl

/-- The transformed presentation encodes values as the original does. -/
@[simp]
theorem encodeValue_presentation
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (value : P.K) :
    encodeValue (presentation P A) value = encodeValue P value :=
  rfl

/-- The transformed presentation encodes recovery inputs as the original does. -/
@[simp]
theorem encodeRecoveryInput_presentation
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (input : List Bool × List P.K) :
    encodeRecoveryInput (presentation P A) input =
      encodeRecoveryInput P input :=
  rfl

/-- An evaluator for the transformed palette likewise evaluates the
original palette on the same encoded planar code. -/
theorem hasPolynomialTimeAlgorithm_original
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det)
    (algorithm : HasPolynomialTimeAlgorithm (presentation P A)) :
    HasPolynomialTimeAlgorithm P := by
  obtain ⟨machine⟩ := algorithm
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  let transformedInput := toTransformedPlaneInput P A input
  have hencode :
      encodePlaneInput (presentation P A) transformedInput =
        encodePlaneInput P input :=
    encodePlaneInput_toTransformed P A input
  have houtput :
      encodeValue (presentation P A)
          (holant (presentation P A).palette transformedInput.val) =
        encodeValue P (holant P.palette input.val) := by
    rw [transformedPlaneInput_value P A hunit input]
    rfl
  simpa only [hencode, houtput] using
    machine.outputsFun transformedInput

theorem encodeQueries_fromTransformed
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (queries : List (PlaneInput (presentation P A))) :
    encodeList (encodePlaneInput P)
        (queries.map (planeInputEquiv P A).symm) =
      encodeList (encodePlaneInput (presentation P A)) queries := by
  simp [encodeList, List.flatMap_map]

theorem values_fromTransformed
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det)
    (queries : List (PlaneInput (presentation P A))) :
    (queries.map (planeInputEquiv P A).symm).map
        (fun query => holant P.palette query.val) =
      queries.map
        (fun query => holant (presentation P A).palette query.val) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro query _
  have hwell : query.val.WellFormed P.palette :=
    (wellFormed_palette_iff A P.palette query.val).mp query.property.1
  exact (holant_palette A hunit P.palette query.val hwell).symm

/-- Pull a challenge reduction back along the same exact code bijection. -/
noncomputable def TruthTableReduction.toOriginal
    {d : ℕ} (P : Presentation d)
    (A : Matrix (Fin d) (Fin d) P.K)
    (hunit : IsUnit A.det)
    {source : List Bool → ℕ}
    (reduction : TruthTableReduction (presentation P A) source) :
    TruthTableReduction P source where
  queries := fun input =>
    (reduction.queries input).map (planeInputEquiv P A).symm
  recover := reduction.recover
  queriesPolynomialTime := by
    obtain ⟨machine⟩ := reduction.queriesPolynomialTime
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro input
    simpa only [encodeQueries_fromTransformed] using
      machine.outputsFun input
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := by
    obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
    exact ⟨bound, fun input => by
      simpa only [encodeQueries_fromTransformed] using hbound input⟩
  responseLengthBound := by
    obtain ⟨bound, hbound⟩ := reduction.responseLengthBound
    exact ⟨bound, fun input => by
      rw [values_fromTransformed P A hunit]
      have hencoding (values : List (presentation P A).K) :
          encodeList (encodeValue P) values =
            encodeList (encodeValue (presentation P A)) values := by
        have hf :
            (encodeValue (presentation P A) :
              (presentation P A).K → List Alphabet) =
              encodeValue P := by
          funext value
          exact encodeValue_presentation P A value
        rw [hf]
        rfl
      rw [hencoding]
      exact hbound input⟩
  correct := by
    intro input
    rw [values_fromTransformed P A hunit]
    exact reduction.correct input

end SymPlGH.Problem.Holographic
