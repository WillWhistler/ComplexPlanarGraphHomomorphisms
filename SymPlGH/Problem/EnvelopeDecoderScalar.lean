module

public import SymPlGH.Problem.CommonPresentationField

/-!
# Exact scalar of a placed envelope decoder

The two inclusion factors and the decoder may initially have
different exact presentations. Their normalized occupied read
uses the conjugate product in a common exact field.
-/

@[expose] public section

noncomputable section

namespace PlanarCounting.Statement.ExactFieldPresentation

open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical

/-- An adjoint followed by a decoder has the conjugate product
of the inclusion scales times the decoder's own scale. -/
theorem exists_envelopeDecoderScalar
    (F G H : ExactFieldPresentation) (f : F.K) (g : G.K) (d : H.K)
    (fLive : f ≠ 0) (gLive : g ≠ 0) (dLive : d ≠ 0) :
    ∃ (L : ExactFieldPresentation) (e : H.K →ₐ[ℚ] L.K) (s : L.K),
      (∀ x, L.intoQbar (e x) = H.intoQbar x) ∧ s ≠ 0 ∧
      L.complexEmbedding s =
        star (F.complexEmbedding f * G.complexEmbedding g) * H.complexEmbedding d := by
  let E := F.commonField G
  let L := H.commonField E
  let e := H.intoCommonLeft E
  let e₁ := (H.intoCommonRight E).comp (F.intoCommonLeft G)
  let e₂ := (H.intoCommonRight E).comp (F.intoCommonRight G)
  let chi : L.K →+* L.K :=
    SymPlGH.GHStatement.conjugateClosedExactFieldConj (H.extensionConstants ∪ E.extensionConstants)
  let s := chi (e₁ f * e₂ g) * e d
  have readF : L.complexEmbedding (e₁ f) = F.complexEmbedding f :=
    congrArg qbarComplexEmbedding (rfl : L.intoQbar (e₁ f) = F.intoQbar f)
  have readG : L.complexEmbedding (e₂ g) = G.complexEmbedding g :=
    congrArg qbarComplexEmbedding (rfl : L.intoQbar (e₂ g) = G.intoQbar g)
  have readH : L.complexEmbedding (e d) = H.complexEmbedding d :=
    congrArg qbarComplexEmbedding (H.intoCommonLeft_intoQbar E d)
  have compatible (x : L.K) : L.complexEmbedding (chi x) = star (L.complexEmbedding x) :=
    SymPlGH.GHStatement.conjugateClosedExactFieldConj_complex _ x
  have live : s ≠ 0 := mul_ne_zero ((map_ne_zero chi).mpr
    (mul_ne_zero ((map_ne_zero e₁).mpr fLive) ((map_ne_zero e₂).mpr gLive))) ((map_ne_zero e).mpr dLive)
  refine ⟨L,e,s,H.intoCommonLeft_intoQbar E,live,?_⟩
  change L.complexEmbedding (chi (e₁ f * e₂ g) * e d) = _
  rw [map_mul,compatible,map_mul,readF,readG,readH]

end PlanarCounting.Statement.ExactFieldPresentation
