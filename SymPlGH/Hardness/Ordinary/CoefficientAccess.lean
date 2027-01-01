module

public import SymPlGH.Hardness.Sorted.AtomAccess
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.StructuredFiniteQueryPostprocess
public import SymPlGH.Problem.StructuredOracleOutputSize

/-!
# Access through a change of coefficient field

Access of a plane Holant problem to a public host does not depend on the
coefficient field beyond the entries of the palette: if the palette of `Q`
is the image of the palette of `P` under a field embedding, access of `P`
gives access of `Q` (`atomPaletteAccess_of_fieldEmbedding`). The same raw
code is sent to the query of `P`, and its exact answer is carried to the
coordinates of `Q` by the fixed rational matrix of the embedding.

In particular access may be proved over any subfield containing the entries
(`subPresentation`, `atomPaletteAccess_of_sub`), whatever larger field the
presentation carries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Reduction.Exact SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {h d : ℕ}

/-- The exact value converter of a field embedding under the value bit
encodings. -/
noncomputable def fieldEmbeddingValueProgram (P Q : Presentation d) (embedding : P.K →ₐ[ℚ] Q.K) :
    Program P.K Q.K (valueBitEncoding P) (valueBitEncoding Q) :=
  (((presentation_value_encoding_adapters Q).toStatementProgram).comp
    ((rationalLinearProgram P Q embedding.toLinearMap).comp
      ((presentation_value_encoding_adapters P).toCoordinatesProgram))).transport
        embedding (by intro value; rfl)

/-- **Access through a field embedding.** -/
theorem atomPaletteAccess_of_fieldEmbedding (host : SymPlGH.GHStatement.Presentation h)
    (P Q : Presentation d) (embedding : P.K →ₐ[ℚ] Q.K)
    (hpalette : Q.palette = P.palette.map embedding.toRingHom)
    (access : SymPlGH.Hardness.Sorted.AtomPaletteAccess host P) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host Q := by
  obtain ⟨query⟩ := access
  let lift : PlaneInput Q → PlaneInput P := (fieldEmbeddingPlaneInputEquiv P Q embedding hpalette).symm
  let prog : Program (PlaneInput Q) (PlaneInput P) (planeInputBitEncoding Q) (planeInputBitEncoding P) :=
    { run := lift
      outputSize := PolynomialOutputSize.transport_encoding (rawInputEncoding := planeInputBitEncoding Q)
        (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (polynomialOutputSize_id (planeInputBitEncoding Q))
      polytime := PolytimeComputable.transport_encoding (rawInputEncoding := planeInputBitEncoding Q)
        (rawOutputEncoding := planeInputBitEncoding Q) (rawFunction := id) id lift
        (fun _ => rfl) (fun _ => rfl) (identity_polytime (planeInputBitEncoding Q)) }
  let pars : ProgramParsimonious (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (fun input => planarHolantTarget P (lift input)) (planarHolantTarget P) :=
    { transformProgram := prog
      correct := fun _ => rfl }
  have inner := (query.comp ((ProgramRecovery.ofParsimonious (valueBitEncoding P) pars).toStructuredFiniteQuery
    0)).postprocessSource (fieldEmbeddingValueProgram P Q embedding)
  have target : (fun input : PlaneInput Q =>
      (fieldEmbeddingValueProgram P Q embedding).run (planarHolantTarget P (lift input))) =
      planarHolantTarget Q := by
    funext input
    exact (holant_fieldEmbedding P Q embedding hpalette input.val).symm
  rw [target] at inner
  exact ⟨inner⟩

section Sub

variable (P : Presentation d)

/-- The coefficient field of a presentation is finite-dimensional over `ℚ`. -/
instance Presentation.finiteDimensional : FiniteDimensional ℚ P.K :=
  LinearEquiv.finiteDimensional P.coordinates.symm

variable (S : IntermediateField ℚ P.K)

end Sub

end SymPlGH.Hardness.Ordinary
