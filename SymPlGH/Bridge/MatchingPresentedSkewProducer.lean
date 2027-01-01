module

public import SymPlGH.Problem.Matching.MatchingEncodedOddFaceSkewMatrix
public import SymPlGH.Bridge.Presented.PresentedPfaffianEvaluator

/-!
# Proof-carrying skew output from the matching matrix TM2

For a well-formed even-order matching request, the RawCode matrix
producer prints an actual skew matrix. Its mathematical shape proof is
erased by the target encoding, allowing direct composition with the
certified fixed-presentation Pfaffian program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The raw request includes the exact matching weights and an arbitrary
orientation list. Only well-formedness and even vertex order are needed
to attach a skew-matrix shape proof to the output. -/
def IsValidEvenMatchingRequest
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : RawCode × (List P.K × List Bool)) : Prop :=
  request.1.WellFormed
      (palette degrees request.2.1) ∧
    ∃ m : ℕ, request.1.left.length = 2 * m

/-- Valid matching requests: a code with edge weights and orientations. -/
abbrev ValidEvenMatchingRequest
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :=
  {request : RawCode × (List P.K × List Bool) //
    IsValidEvenMatchingRequest P degrees request}

noncomputable abbrev MatchingPresentedSkewProducer.requestEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding rawCodeBitEncoding
    (prodBitEncoding
      (listBitEncoding P.bitEncoding)
      (listBitEncoding boolBitEncoding))
open MatchingPresentedSkewProducer

/-- The bit encoding of `ValidEvenMatchingRequest P degrees`. -/
noncomputable def validEvenMatchingRequestEncoding
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    BitEncoding (ValidEvenMatchingRequest P degrees) :=
  BitEncoding.restrict
    (requestEncoding P)
    (IsValidEvenMatchingRequest P degrees)

/-- The matrix producer's output, carrying a proof that its physical
rows form an even square skew matrix. -/
noncomputable def matchingPresentedSkewRows
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    PresentedSkewEvenRows P := by
  let code := request.val.1
  let weights := request.val.2.1
  let toggles := request.val.2.2
  have hcode := request.property.1
  let m := Classical.choose request.property.2
  have hvertices := Classical.choose_spec
    request.property.2
  let edges := allMatchingGraphEdges
    degrees weights code hcode hvertices
  let flip : Fin code.right.length → Bool :=
    fun edge => toggles[edge.val]?.getD false
  let matrix := skewAdjacency (reorientEdges edges flip)
  refine ⟨(rawCodeMatchingSkewRowsProgram P).run
    request.val, ⟨m, matrix, ?_, ?_⟩⟩
  · exact rawCodeMatchingSkewRowsProgram_eq_skewAdjacency
      P degrees weights code hcode hvertices toggles
  · exact skewAdjacency_skew _

/-- The presented skew rows of a valid matching request are the output of the raw skew rows program
    on the request. -/
@[simp] theorem matchingPresentedSkewRows_val
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (matchingPresentedSkewRows P degrees request).val =
      (rawCodeMatchingSkewRowsProgram P).run
        request.val := by
  unfold matchingPresentedSkewRows
  rfl

/-- Standard TM2 matrix construction lifted to proof-carrying skew
rows by exact input/output byte transport. -/
noncomputable def validEvenMatchingSkewRowsProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      (ValidEvenMatchingRequest P degrees)
      (PresentedSkewEvenRows P)
      (validEvenMatchingRequestEncoding P degrees)
      (presentedSkewEvenRowsEncoding P) where
  run := matchingPresentedSkewRows P degrees
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction := (rawCodeMatchingSkewRowsProgram P).run)
      (function := matchingPresentedSkewRows P degrees)
      (raw := (rawCodeMatchingSkewRowsProgram P).outputSize)
    · intro request
      rfl
    · intro request
      change (presentationNumericMatrixEncoding P).encode
          ((rawCodeMatchingSkewRowsProgram P).run request.val) =
        (presentationNumericMatrixEncoding P).encode
          (matchingPresentedSkewRows P degrees request).val
      rw [matchingPresentedSkewRows_val]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (rawFunction := (rawCodeMatchingSkewRowsProgram P).run)
      (function := matchingPresentedSkewRows P degrees)
      (raw := (rawCodeMatchingSkewRowsProgram P).polytime)
    · intro request
      rfl
    · intro request
      change (presentationNumericMatrixEncoding P).encode
          ((rawCodeMatchingSkewRowsProgram P).run request.val) =
        (presentationNumericMatrixEncoding P).encode
          (matchingPresentedSkewRows P degrees request).val
      rw [matchingPresentedSkewRows_val]

/-- The skew rows program computes the skew rows of a matching request. -/
@[simp] theorem validEvenMatchingSkewRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (request : ValidEvenMatchingRequest P degrees) :
    (validEvenMatchingSkewRowsProgram
      P degrees).run request =
      matchingPresentedSkewRows P degrees request :=
  rfl

end SymPlGH.Bridge
