module

public import SymPlGH.Problem.Matching.MatchingUnitWeights
public import SymPlGH.Bridge.MatchingPresentedSkewProducer
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Unit-weight copy of a certified matching request

The standard two-tape machine retains the code and orientation bytes and
prints one field element for each palette weight. The validity proof is
erased by the restricted output encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev weightsEncoding_matchingUnitWeightRequestProgram
    {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
abbrev togglesEncoding_matchingUnitWeightRequestProgram :=
  listBitEncoding boolBitEncoding
noncomputable abbrev MatchingUnitWeightRequestProgram.requestEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding rawCodeBitEncoding
    (prodBitEncoding (weightsEncoding_matchingUnitWeightRequestProgram P) togglesEncoding_matchingUnitWeightRequestProgram)
open MatchingUnitWeightRequestProgram

/-- The physical weight-list transform prints a one at every old weight
position, so it preserves the palette length. -/
noncomputable def unitWeightsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List P.K) (List P.K)
      (weightsEncoding_matchingUnitWeightRequestProgram P) (weightsEncoding_matchingUnitWeightRequestProgram P) :=
  mapFramedList (constant P.bitEncoding P.bitEncoding 1)

/-- The unit weights program replaces all weights by one. -/
@[simp] theorem unitWeightsProgram_run
    {d : ℕ} (P : Presentation d)
    (weights : List P.K) :
    (unitWeightsProgram P).run weights =
      unitWeights weights := by
  simp only [unitWeightsProgram, mapFramedList_run,
    unitWeights]
  apply List.map_congr_left
  intro weight _
  exact constant_run P.bitEncoding P.bitEncoding 1 weight

/-- Standard TM2 transformation of an unrestricted request word. -/
noncomputable def rawUnitWeightMatchingRequestProgram
    {d : ℕ} (P : Presentation d) :
    Program
      (RawCode × (List P.K × List Bool))
      (RawCode × (List P.K × List Bool))
      (requestEncoding P) (requestEncoding P) := by
  let code := projectFirst rawCodeBitEncoding
    (prodBitEncoding (weightsEncoding_matchingUnitWeightRequestProgram P) togglesEncoding_matchingUnitWeightRequestProgram)
  let pair := projectSecond rawCodeBitEncoding
    (prodBitEncoding (weightsEncoding_matchingUnitWeightRequestProgram P) togglesEncoding_matchingUnitWeightRequestProgram)
  let weights := (projectFirst (weightsEncoding_matchingUnitWeightRequestProgram P)
    togglesEncoding_matchingUnitWeightRequestProgram).comp pair
  let toggles := (projectSecond (weightsEncoding_matchingUnitWeightRequestProgram P)
    togglesEncoding_matchingUnitWeightRequestProgram).comp pair
  exact code.fanout
    (((unitWeightsProgram P).comp weights).fanout toggles)

/-- The unit weight request program replaces the weights by unit weights. -/
@[simp] theorem rawUnitWeightMatchingRequestProgram_run
    {d : ℕ} (P : Presentation d)
    (request : RawCode × (List P.K × List Bool)) :
    (rawUnitWeightMatchingRequestProgram P).run request =
      (request.1, (unitWeights request.2.1,
        request.2.2)) := by
  simp [rawUnitWeightMatchingRequestProgram]

/-- The mathematical request produced by the physical machine. -/
noncomputable def unitWeightMatchingRequest
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    ValidEvenMatchingRequest P degrees :=
  ⟨(request.val.1,
      (unitWeights request.val.2.1, request.val.2.2)),
    rawCodeWellFormed_unitWeights degrees
      request.val.2.1 request.val.1 request.property.1,
    request.property.2⟩

/-- The unit-weight request keeps the code and the last component of a matching request and
    replaces its weights by unit weights. -/
@[simp] theorem unitWeightMatchingRequest_val
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (unitWeightMatchingRequest P degrees request).val =
      (request.val.1,
        (unitWeights request.val.2.1, request.val.2.2)) :=
  rfl

/-- Exact-byte transport adds the erased validity certificate. -/
noncomputable def unitWeightMatchingRequestProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees)
      (ValidEvenMatchingRequest P degrees)
      (validEvenMatchingRequestEncoding P degrees)
      (validEvenMatchingRequestEncoding P degrees) where
  run := unitWeightMatchingRequest P degrees
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (rawUnitWeightMatchingRequestProgram P).run)
      (function := unitWeightMatchingRequest P degrees)
      (raw := (rawUnitWeightMatchingRequestProgram P).outputSize)
    · intro request
      rfl
    · intro request
      change (requestEncoding P).encode
          ((rawUnitWeightMatchingRequestProgram P).run
            request.val) =
        (requestEncoding P).encode
          (unitWeightMatchingRequest P degrees request).val
      rw [rawUnitWeightMatchingRequestProgram_run,
        unitWeightMatchingRequest_val]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction :=
        (rawUnitWeightMatchingRequestProgram P).run)
      (function := unitWeightMatchingRequest P degrees)
      (raw := (rawUnitWeightMatchingRequestProgram P).polytime)
    · intro request
      rfl
    · intro request
      change (requestEncoding P).encode
          ((rawUnitWeightMatchingRequestProgram P).run
            request.val) =
        (requestEncoding P).encode
          (unitWeightMatchingRequest P degrees request).val
      rw [rawUnitWeightMatchingRequestProgram_run,
        unitWeightMatchingRequest_val]

/-- The unit weight request program computes the unit weight request. -/
@[simp] theorem unitWeightMatchingRequestProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (unitWeightMatchingRequestProgram P degrees).run request =
      unitWeightMatchingRequest P degrees request := rfl

end SymPlGH.Bridge
