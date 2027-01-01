module

public import SymPlGH.Problem.ConjugateClosedHardnessTransport
public import SymPlGH.Problem.Rational.RationalFieldMap
public import PlanarHom.FixedFieldEncodingTransport

/-!
# Planar GH across fixed exact coefficient fields

The graph word is unchanged when every interaction entry is embedded in
another fixed exact field. Exact value conversion uses a fixed rational
linear map on coordinates. A linear retraction recovers answers known to lie
in the embedded subfield, including on adaptive oracle transcripts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The same interaction after embedding all its entries into another
fixed exact field. -/
def Presentation.mapField {q : ℕ} (P : Presentation q)
    (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K) :
    Presentation q where
  field := G
  interaction := P.interaction.map φ.toRingHom

/-- The value of every plane multigraph is mapped by the field embedding.
Loops, parallel occurrences and isolated vertices require no correction. -/
theorem Presentation.mapField_value {q : ℕ} (P : Presentation q)
    (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K)
    (input : PlaneGraphInput) :
    value (P.mapField G φ) input = φ (value P input) := by
  classical
  unfold value Presentation.mapField SymmetricInteraction.map
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  rw [map_prod]
  rfl

end SymPlGH.GHStatement

namespace PlanarCounting.Statement.ExactFieldPresentation

open PlanarHom.Complexity

/-- The field embedding is a standard polynomial-time map between the
public exact answer words. -/
theorem public_field_embedding_forward
    (F G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodeValue F) (encodeValue G) φ) := by
  have hread := F.planar_hom_answer_reader
  have hmap := PlanarHom.FixedFieldEncodingTransport.fp_fieldEmbedding
    F.planarHomBasis G.planarHomBasis φ
  have hwrite := G.planar_hom_answer_writer
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hread hmap
  have hresult := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hfirst hwrite
  simpa [Function.comp_def] using hresult

/-- A fixed polynomial-time linear retraction recovers answers in the
embedded subfield. Its behaviour outside that subfield is immaterial. -/
theorem exists_publicFieldEmbeddingRetraction
    (F G : ExactFieldPresentation) (φ : F.K →ₐ[ℚ] G.K) :
    ∃ ret : G.K →ₗ[ℚ] F.K,
      Function.LeftInverse ret φ ∧
      Nonempty (Turing.TM2ComputableInPolyTime
        (encodeValue G) (encodeValue F) ret) := by
  obtain ⟨ret, hleft, hfp⟩ :=
    PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
      F.planarHomBasis G.planarHomBasis φ.toLinearMap φ.injective
  refine ⟨ret, hleft, ?_⟩
  have hread := G.planar_hom_answer_reader
  have hwrite := F.planar_hom_answer_writer
  have hfirst := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hread hfp
  have hresult := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hfirst hwrite
  simpa [Function.comp_def] using hresult

end PlanarCounting.Statement.ExactFieldPresentation
