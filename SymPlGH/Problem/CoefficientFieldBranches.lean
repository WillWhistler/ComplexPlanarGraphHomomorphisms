module

public import SymPlGH.Problem.CoefficientFieldEmbedding

/-!
# Public GH complexity branches under coefficient-field embeddings

An exact fixed-field embedding leaves every graph query unchanged. The
answer conversion in either direction is a polynomial-time rational-linear
coordinate program. The adaptive hardness transfer therefore keeps the
public query words and the exact field answer codec of each presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {q : ℕ} (P : Presentation q)
    (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K)

/-- An evaluator in the smaller field evaluates the embedded matrix. -/
theorem Presentation.mapField_hasPolynomialTimeAlgorithm
    (h : HasPolynomialTimeAlgorithm P) :
    HasPolynomialTimeAlgorithm (P.mapField G φ) := by
  have hforward := P.field.public_field_embedding_forward G φ
  have hresult := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h hforward
  have hvalue : (φ ∘ value P) = value (P.mapField G φ) := by
    funext input
    exact (P.mapField_value G φ input).symm
  rw [hvalue] at hresult
  exact hresult

/-- An evaluator in the larger field evaluates the original matrix by
retracting answers in the embedded subfield. -/
theorem Presentation.hasPolynomialTimeAlgorithm_of_mapField
    (h : HasPolynomialTimeAlgorithm (P.mapField G φ)) :
    HasPolynomialTimeAlgorithm P := by
  obtain ⟨ret, hleft, hret⟩ :=
    P.field.exists_publicFieldEmbeddingRetraction G φ
  have hresult := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h hret
  have hvalue : (ret ∘ value (P.mapField G φ)) = value P := by
    funext input
    change ret (value (P.mapField G φ) input) = value P input
    rw [P.mapField_value]
    exact hleft _
  change Nonempty (Turing.TM2ComputableInPolyTime
    encodePlaneGraphInput (encodeValue P.field) (value P))
  convert hresult using 2
  exact hvalue.symm

noncomputable def CoefficientFieldBranches.forwardAnswerProgram :
    Program P.field.K G.K
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding :=
  Program.ofPolytime _ _ φ (by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding P.field.planarHomBasis).encode
      (numberFieldEncoding G.planarHomBasis).encode φ)
    exact PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding
      P.field.planarHomBasis G.planarHomBasis φ)
open CoefficientFieldBranches

noncomputable def CoefficientFieldBranches.reverseAnswerProgram
    (ret : G.K →ₗ[ℚ] P.field.K)
    (hret : FP (numberFieldEncoding G.planarHomBasis)
      (numberFieldEncoding P.field.planarHomBasis) ret) :
    Program G.K P.field.K
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding :=
  Program.ofPolytime _ _ ret (by
    change Nonempty (Turing.TM2ComputableInPolyTime
      (numberFieldEncoding G.planarHomBasis).encode
      (numberFieldEncoding P.field.planarHomBasis).encode ret)
    exact hret)

/-- A query to the original matrix, followed by forward answer conversion,
evaluates the matrix over the larger coefficient field. -/
noncomputable def mapFieldToOriginalOneQuery :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (P.mapField G φ)) (value P) :=
  (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := Program.identity publicInputBits.toFinEncoding
    recoverProgram :=
      (forwardAnswerProgram P G φ).comp
        (projectSecond publicInputBits.toFinEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding)
    correct := by
      intro input
      exact (P.mapField_value G φ input).symm
  } 0)

/-- A query to the embedded matrix, followed by a rational-linear
retraction, evaluates the original matrix. -/
noncomputable def originalToMapFieldOneQuery
    (ret : G.K →ₗ[ℚ] P.field.K)
    (hleft : Function.LeftInverse ret φ)
    (hret : FP (numberFieldEncoding G.planarHomBasis)
      (numberFieldEncoding P.field.planarHomBasis) ret) :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (value P) (value (P.mapField G φ)) :=
  (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := Program.identity publicInputBits.toFinEncoding
    recoverProgram :=
      (reverseAnswerProgram P G ret hret).comp
        (projectSecond publicInputBits.toFinEncoding
          (numberFieldEncoding G.planarHomBasis).toFinEncoding)
    correct := by
      intro input
      rw [P.mapField_value]
      exact hleft _
  } 0)

/-- One public query evaluates the embedded interaction using the
original field oracle and an exact forward answer conversion. -/
noncomputable def Presentation.mapFieldToOriginalFiniteQuery :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (P.mapField G φ)) (value P) :=
  mapFieldToOriginalOneQuery P G φ

/-- A supplied polynomial-time rational-linear retraction gives the
reverse public one-query field comparison. -/
noncomputable def Presentation.originalToMapFieldFiniteQuery
    (ret : G.K →ₗ[ℚ] P.field.K)
    (hleft : Function.LeftInverse ret φ)
    (hret : FP (numberFieldEncoding G.planarHomBasis)
      (numberFieldEncoding P.field.planarHomBasis) ret) :
    StructuredFiniteQuery
      publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding G.planarHomBasis).toFinEncoding
      (value P) (value (P.mapField G φ)) :=
  originalToMapFieldOneQuery P G φ ret hleft hret

/-- Hardness of the embedded interaction transfers to its original field. -/
theorem Presentation.isTuringHard_of_mapField
    (hard : IsTuringHard (P.mapField G φ)) :
    IsTuringHard P := by
  apply (isTuringHard_iff_structuredGHAdaptive P).mpr
  intro problem
  obtain ⟨outer⟩ :=
    (isTuringHard_iff_structuredGHAdaptive (P.mapField G φ)).mp
      hard problem
  exact ⟨outer.compOfOracleOutputSize
    (mapFieldToOriginalOneQuery P G φ)
    ([] : List Bool) (ghFieldValue_polynomialOutputSize P)⟩

/-- Hardness survives extending the exact coefficient field. -/
theorem Presentation.mapField_isTuringHard
    (hard : IsTuringHard P) :
    IsTuringHard (P.mapField G φ) := by
  obtain ⟨ret, hleft, hret⟩ :=
    PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
      P.field.planarHomBasis G.planarHomBasis φ.toLinearMap φ.injective
  apply (isTuringHard_iff_structuredGHAdaptive (P.mapField G φ)).mpr
  intro problem
  obtain ⟨outer⟩ := (isTuringHard_iff_structuredGHAdaptive P).mp
    hard problem
  exact ⟨outer.compOfOracleOutputSize
    (originalToMapFieldOneQuery P G φ ret hleft hret)
    ([] : List Bool)
    (ghFieldValue_polynomialOutputSize (P.mapField G φ))⟩

/-- Both public complexity branches are independent of the fixed exact
coefficient field in which the same matrix is represented. -/
theorem Presentation.mapField_branches_iff :
    (IsTuringHard (P.mapField G φ) ↔ IsTuringHard P) ∧
    (HasPolynomialTimeAlgorithm (P.mapField G φ) ↔
      HasPolynomialTimeAlgorithm P) :=
  ⟨⟨P.isTuringHard_of_mapField G φ,
      P.mapField_isTuringHard G φ⟩,
    ⟨P.hasPolynomialTimeAlgorithm_of_mapField G φ,
      P.mapField_hasPolynomialTimeAlgorithm G φ⟩⟩

end SymPlGH.GHStatement
