module

public import SymPlGH.Bridge.MatchingPresentedPfaffianProgram
public import SymPlGH.Problem.Matching.MatchingRawCodeMaskedSkewCorrect

/-!
# Polynomial-time masked Pfaffian queries

The public input consists of a certified even matching request and a
physical Boolean mask over right rows. The standard TM2 zeroes omitted
edge weights, constructs the skew matrix, and evaluates its exact
Pfaffian over a fixed number field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev bitsEncoding_matchingMaskedPfaffianProgram :=
  listBitEncoding boolBitEncoding

noncomputable abbrev maskedRequestEncoding
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :=
  prodBitEncoding
    (validEvenMatchingRequestEncoding P degrees)
    bitsEncoding_matchingMaskedPfaffianProgram

/-- Attach the erased even-skew shape certificate to the physical
masked matrix. -/
noncomputable def matchingMaskedPresentedSkewRows
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingRequest P degrees × List Bool) :
    PresentedSkewEvenRows P := by
  let request := input.1
  let keep := input.2
  let code := request.val.1
  let weights := request.val.2.1
  let toggles := request.val.2.2
  have hcode := request.property.1
  let m := Classical.choose request.property.2
  have hvertices := Classical.choose_spec request.property.2
  let edges := reorientEdges
    (allMatchingGraphEdges
      degrees weights code hcode hvertices)
    (fun edge => toggles[edge.val]?.getD false)
  let matrix := skewAdjacency
    (maskEdgeWeights edges (bitKeepFinset keep))
  refine ⟨(rawCodeMatchingMaskedSkewRowsProgram P).run
    (request.val, keep), ⟨m, matrix, ?_, ?_⟩⟩
  · exact rawCodeMatchingMaskedSkewRowsProgram_eq_skewAdjacency
      P degrees weights code hcode hvertices toggles keep
  · exact skewAdjacency_skew _

/-- The masked skew rows are the masked skew rows of the raw code. -/
@[simp] theorem matchingMaskedPresentedSkewRows_val
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingRequest P degrees × List Bool) :
    (matchingMaskedPresentedSkewRows P degrees input).val =
      (rawCodeMatchingMaskedSkewRowsProgram P).run
        (input.1.val, input.2) := rfl

/-- Exact-byte transport from the standard RawCode matrix producer to
the proof-carrying skew matrix output. -/
noncomputable def validEvenMatchingMaskedSkewRowsProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees × List Bool)
      (PresentedSkewEvenRows P)
      (maskedRequestEncoding P degrees)
      (presentedSkewEvenRowsEncoding P) where
  run := matchingMaskedPresentedSkewRows P degrees
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun input :
        ValidEvenMatchingRequest P degrees × List Bool =>
          (input.1.val, input.2))
      (rawFunction :=
        (rawCodeMatchingMaskedSkewRowsProgram P).run)
      (function := matchingMaskedPresentedSkewRows P degrees)
      (raw := (rawCodeMatchingMaskedSkewRowsProgram P).outputSize)
    · intro input
      rfl
    · intro input
      change (presentationNumericMatrixEncoding P).encode
          ((rawCodeMatchingMaskedSkewRowsProgram P).run
            (input.1.val, input.2)) =
        (presentationNumericMatrixEncoding P).encode
          (matchingMaskedPresentedSkewRows P degrees input).val
      rw [matchingMaskedPresentedSkewRows_val]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        ValidEvenMatchingRequest P degrees × List Bool =>
          (input.1.val, input.2))
      (rawFunction :=
        (rawCodeMatchingMaskedSkewRowsProgram P).run)
      (function := matchingMaskedPresentedSkewRows P degrees)
      (raw := (rawCodeMatchingMaskedSkewRowsProgram P).polytime)
    · intro input
      rfl
    · intro input
      change (presentationNumericMatrixEncoding P).encode
          ((rawCodeMatchingMaskedSkewRowsProgram P).run
            (input.1.val, input.2)) =
        (presentationNumericMatrixEncoding P).encode
          (matchingMaskedPresentedSkewRows P degrees input).val
      rw [matchingMaskedPresentedSkewRows_val]

/-- The masked skew rows program computes the masked skew rows. -/
@[simp] theorem validEvenMatchingMaskedSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (input : ValidEvenMatchingRequest P degrees × List Bool) :
    (validEvenMatchingMaskedSkewRowsProgram
      P degrees).run input =
      matchingMaskedPresentedSkewRows P degrees input := rfl

/-- One exact standard TM2 masked Pfaffian query. -/
noncomputable def validEvenMatchingMaskedPfaffianProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees × List Bool)
      P.K
      (maskedRequestEncoding P degrees)
      P.bitEncoding :=
  (certifiedPresentedPfaffianFoldProgram P).comp
    (validEvenMatchingMaskedSkewRowsProgram P degrees)

/-- The masked Pfaffian program computes the Pfaffian of the masked skew matrix. -/
theorem validEvenMatchingMaskedPfaffianProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees)
    (keep : List Bool) {m : ℕ}
    (hvertices : request.val.1.left.length = 2 * m) :
    (validEvenMatchingMaskedPfaffianProgram
      P degrees).run (request, keep) =
      pfaffian
        (skewAdjacency
          (maskEdgeWeights
            (reorientEdges
              (allMatchingGraphEdges
                degrees request.val.2.1 request.val.1
                request.property.1 hvertices)
              (fun edge =>
                request.val.2.2[edge.val]?.getD false))
            (bitKeepFinset keep))) := by
  rw [validEvenMatchingMaskedPfaffianProgram,
    Program.comp_run,
    certifiedPresentedPfaffianFoldProgram_run,
    presentedPfaffianFold_eq_numericFold,
    validEvenMatchingMaskedSkewRowsProgram_run,
    matchingMaskedPresentedSkewRows_val]
  rw [rawCodeMatchingMaskedSkewRowsProgram_eq_skewAdjacency
    P degrees request.val.2.1 request.val.1
      request.property.1 hvertices request.val.2.2 keep]
  exact presentationNumericPfaffianFold_eq_pfaffian
    P _ (skewAdjacency_skew _)

end SymPlGH.Bridge
