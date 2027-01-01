module

public import SymPlGH.Bridge.MatchingPresentedPfaffianProgram
public import SymPlGH.Complexity.Structured.Option

/-!
# Automatic orientation in the matching Pfaffian TM2

The standard RawCode odd-face solver returns an optional Boolean flip
list. A failed solve defaults to the empty list; the proved zero branch
shows any choice of flips then evaluates to zero. The successful branch
uses the returned flips. The resulting program composes the orientation
solver, skew matrix producer, and fixed-field Pfaffian evaluator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The code is well formed over the matching palette of `degrees` and the weights, and it has an
    even number of left vertices. -/
def IsValidEvenMatchingWeightedCode
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : RawCode × List P.K) : Prop :=
  input.1.WellFormed (palette degrees input.2) ∧
    ∃ m : ℕ, input.1.left.length = 2 * m

/-- Valid weighted codes over the matching palette. -/
abbrev ValidEvenMatchingWeightedCode
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :=
  {input : RawCode × List P.K //
    IsValidEvenMatchingWeightedCode P degrees input}

noncomputable abbrev weightsEncoding_matchingAutomaticOrientationPfaffian
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev togglesEncoding_matchingAutomaticOrientationPfaffian :=
  listBitEncoding boolBitEncoding
noncomputable abbrev weightedCodeEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding rawCodeBitEncoding
    (weightsEncoding_matchingAutomaticOrientationPfaffian P)

/-- The bit encoding of `ValidEvenMatchingWeightedCode P degrees`. -/
noncomputable def validEvenMatchingWeightedCodeEncoding
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    BitEncoding (ValidEvenMatchingWeightedCode
      P degrees) :=
  BitEncoding.restrict
    (weightedCodeEncoding P)
    (IsValidEvenMatchingWeightedCode P degrees)

/-- The complete orientation program on a raw weighted code. -/
noncomputable def rawAutomaticMatchingRequestProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (RawCode × List P.K)
      (RawCode × (List P.K × List Bool))
      (weightedCodeEncoding P)
      (prodBitEncoding rawCodeBitEncoding
        (prodBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
          togglesEncoding_matchingAutomaticOrientationPfaffian)) := by
  let code : Program _ _ (weightedCodeEncoding P)
      rawCodeBitEncoding :=
    projectFirst rawCodeBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
  let weights : Program _ _ (weightedCodeEncoding P)
      (weightsEncoding_matchingAutomaticOrientationPfaffian P) :=
    projectSecond rawCodeBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
  let toggles : Program _ _ (weightedCodeEncoding P)
      togglesEncoding_matchingAutomaticOrientationPfaffian :=
    (optionGetD togglesEncoding_matchingAutomaticOrientationPfaffian []).comp
      (rawCodeMatchingOddFaceOrientationProgram.comp code)
  exact code.fanout (weights.fanout toggles)

/-- The request program pairs the code and weights with the odd face data. -/
@[simp] theorem rawAutomaticMatchingRequestProgram_run
    {d : ℕ} (P : Presentation d)
    (code : RawCode) (weights : List P.K) :
    (rawAutomaticMatchingRequestProgram P).run
      (code, weights) =
    (code, (weights,
      (rawCodeMatchingOddFaceOrientationProgram.run
        code).getD [])) := by
  simp [rawAutomaticMatchingRequestProgram]

/-- The matching request of a weighted code, with an automatically chosen orientation. -/
noncomputable def automaticMatchingRequest
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode
      P degrees) :
    ValidEvenMatchingRequest P degrees :=
  ⟨(input.val.1,
      (input.val.2,
        (rawCodeMatchingOddFaceOrientationProgram.run
          input.val.1).getD [])),
    input.property⟩

/-- The automatic matching request of a valid even matching input adds the computed odd-face
    orientation, or the empty list, to the input. -/
@[simp] theorem automaticMatchingRequest_val
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode
      P degrees) :
    (automaticMatchingRequest P degrees input).val =
      (input.val.1,
        (input.val.2,
          (rawCodeMatchingOddFaceOrientationProgram.run
            input.val.1).getD [])) :=
  rfl

/-- Lift the standard orientation step to the valid even weighted-code
subtype without changing any input or output bits. -/
noncomputable def automaticMatchingRequestProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingWeightedCode P degrees)
      (ValidEvenMatchingRequest P degrees)
      (validEvenMatchingWeightedCodeEncoding
        P degrees)
      (validEvenMatchingRequestEncoding
        P degrees) where
  run := automaticMatchingRequest P degrees
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (rawAutomaticMatchingRequestProgram P).run)
      (function := automaticMatchingRequest P degrees)
      (raw := (rawAutomaticMatchingRequestProgram P).outputSize)
    · intro input
      rfl
    · intro input
      change
        (prodBitEncoding rawCodeBitEncoding
          (prodBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
            togglesEncoding_matchingAutomaticOrientationPfaffian)).encode
              ((rawAutomaticMatchingRequestProgram P).run
                input.val) =
        (prodBitEncoding rawCodeBitEncoding
          (prodBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
            togglesEncoding_matchingAutomaticOrientationPfaffian)).encode
              (automaticMatchingRequest
                P degrees input).val
      rw [rawAutomaticMatchingRequestProgram_run,
        automaticMatchingRequest_val]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (rawAutomaticMatchingRequestProgram P).run)
      (function := automaticMatchingRequest P degrees)
      (raw := (rawAutomaticMatchingRequestProgram P).polytime)
    · intro input
      rfl
    · intro input
      change
        (prodBitEncoding rawCodeBitEncoding
          (prodBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
            togglesEncoding_matchingAutomaticOrientationPfaffian)).encode
              ((rawAutomaticMatchingRequestProgram P).run
                input.val) =
        (prodBitEncoding rawCodeBitEncoding
          (prodBitEncoding (weightsEncoding_matchingAutomaticOrientationPfaffian P)
            togglesEncoding_matchingAutomaticOrientationPfaffian)).encode
              (automaticMatchingRequest
                P degrees input).val
      rw [rawAutomaticMatchingRequestProgram_run,
        automaticMatchingRequest_val]

/-- Standard TM2 odd-face orientation, skew matrix construction,
and exact Pfaffian elimination in one program. -/
noncomputable def automaticMatchingPfaffianProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingWeightedCode P degrees)
      P.K
      (validEvenMatchingWeightedCodeEncoding
        P degrees)
      P.bitEncoding :=
  (validEvenMatchingPfaffianProgram P degrees).comp
    (automaticMatchingRequestProgram P degrees)

/-- The automatic matching Pfaffian program runs the even matching Pfaffian program on the request. -/
@[simp] theorem automaticMatchingPfaffianProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode P degrees) :
    (automaticMatchingPfaffianProgram
      P degrees).run input =
      (validEvenMatchingPfaffianProgram
        P degrees).run
          (automaticMatchingRequest P degrees input) :=
  rfl

/-- An inconsistent odd-face system gives the correct exact zero
matching value through the full automatic TM2. -/
theorem automaticMatchingPfaffianProgram_eq_zero_of_oddFaces_none
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode P degrees)
    {m : ℕ}
    (hvertices : input.val.1.left.length = 2 * m)
    (hnone : rawCodeMatchingOddFaceOrientationProgram.run
      input.val.1 = none) :
    (automaticMatchingPfaffianProgram
      P degrees).run input = 0 ∧
      holant (palette degrees input.val.2)
        input.val.1 = 0 := by
  rw [automaticMatchingPfaffianProgram_run]
  have hnone' :
      rawCodeMatchingOddFaceOrientationProgram.run
        (automaticMatchingRequest
          P degrees input).val.1 = none := by
    simpa only [automaticMatchingRequest_val]
      using hnone
  exact validEvenMatchingPfaffianProgram_eq_zero_of_oddFaces_none
    P degrees (automaticMatchingRequest P degrees input)
      hvertices hnone'

/-- A successful odd-face solve gives the signed matching Holant
value. The reference sign still depends on a nonzero perfect matching. -/
theorem automaticMatchingPfaffianProgram_eq_signedHolant
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingWeightedCode P degrees)
    {m : ℕ}
    (hvertices : input.val.1.left.length = 2 * m)
    (hplanar : input.val.1.IsPlane)
    (toggles : List Bool)
    (hsome : rawCodeMatchingOddFaceOrientationProgram.run
      input.val.1 = some toggles)
    (base : Finset (Fin input.val.1.right.length))
    (hbase : IsPerfectSelection
      (allMatchingGraphEdges
        degrees input.val.2 input.val.1
        input.property.1 hvertices) base)
    (hbaseWeight :
      (∏ edge ∈ base,
        (allMatchingGraphEdges
          degrees input.val.2 input.val.1
          input.property.1 hvertices edge).weight) ≠ 0) :
    (automaticMatchingPfaffianProgram
      P degrees).run input =
      ((orientationCharacter
          (fun edge => zmod2FlipBool
            (matchingFlipOfBits input.val.1 toggles edge))
          base *
        matchingSetSign
          (allMatchingGraphEdges
            degrees input.val.2 input.val.1
            input.property.1 hvertices)
          base hbase : ℤ) : P.K) *
        holant (palette degrees input.val.2)
          input.val.1 := by
  rw [automaticMatchingPfaffianProgram_run]
  have hsome' :
      rawCodeMatchingOddFaceOrientationProgram.run
        (automaticMatchingRequest
          P degrees input).val.1 =
        some (automaticMatchingRequest
          P degrees input).val.2.2 := by
    simp only [automaticMatchingRequest_val,
      hsome, Option.getD_some]
  have hsigned := validEvenMatchingPfaffianProgram_eq_signedHolant
    P degrees (automaticMatchingRequest P degrees input)
      hvertices hplanar hsome' base
      hbase hbaseWeight
  simpa only [automaticMatchingRequest_val,
    hsome, Option.getD_some] using hsigned

end SymPlGH.Bridge
