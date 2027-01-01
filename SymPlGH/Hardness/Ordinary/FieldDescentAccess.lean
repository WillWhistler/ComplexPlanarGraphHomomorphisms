module

public import SymPlGH.Hardness.Ordinary.CoefficientAccess

/-!
# Access descends along a field embedding

If the palette of `Q` is the image of the palette of `P` under a field
embedding, access of `Q` gives access of `P`
(`atomPaletteAccess_of_fieldDescent`): the same raw code is sent to the
query of `Q`, and its exact answer, which is the image of the value of `P`,
is read back by a fixed rational left inverse of the embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Reduction.Exact SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {h d : ℕ}

/-- The exact value converter of a rational linear map under the value
bit encodings. -/
noncomputable def linearValueProgram (P Q : Presentation d) (L : P.K →ₗ[ℚ] Q.K) :
    Program P.K Q.K (valueBitEncoding P) (valueBitEncoding Q) :=
  (((presentation_value_encoding_adapters Q).toStatementProgram).comp
    ((rationalLinearProgram P Q L).comp
      ((presentation_value_encoding_adapters P).toCoordinatesProgram))).transport
        L (by intro value; rfl)

/-- **Access descends along a field embedding.** -/
theorem atomPaletteAccess_of_fieldDescent (host : SymPlGH.GHStatement.Presentation h)
    (P Q : Presentation d) (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (access : SymPlGH.Hardness.Sorted.AtomPaletteAccess host Q) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host P := by
  obtain ⟨query⟩ := access
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective embedding.toLinearMap
    (LinearMap.ker_eq_bot.mpr embedding.injective)
  let push : PlaneInput P → PlaneInput Q := fieldEmbeddingPlaneInputEquiv P Q embedding hpalette
  let prog : Program (PlaneInput P) (PlaneInput Q) (planeInputBitEncoding P) (planeInputBitEncoding Q) :=
    { run := push
      outputSize := PolynomialOutputSize.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id push
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding P))
      polytime := PolytimeComputable.transport_encoding (rawInputEncoding := planeInputBitEncoding P)
        (rawOutputEncoding := planeInputBitEncoding P) (rawFunction := id) id push
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding P)) }
  let pars : ProgramParsimonious (planeInputBitEncoding P) (planeInputBitEncoding Q)
      (fun input => planarHolantTarget Q (push input)) (planarHolantTarget Q) :=
    { transformProgram := prog
      correct := fun _ => rfl }
  have inner := (query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding Q) pars).toStructuredFiniteQuery
    0)).postprocessSource (linearValueProgram Q P ret)
  have target : (fun input : PlaneInput P =>
      (linearValueProgram Q P ret).run (planarHolantTarget Q (push input))) =
      planarHolantTarget P := by
    funext input
    change ret (holant Q.palette input.val) = holant P.palette input.val
    rw [holant_fieldEmbedding P Q embedding hpalette]
    exact LinearMap.congr_fun hret _
  rw [target] at inner
  exact ⟨inner⟩

end SymPlGH.Hardness.Ordinary
