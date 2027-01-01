module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineInFP
public import SymPlGH.Problem.Nonplanar.NonplanarCSPFieldPurification
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Bridge.CoefficientTransportHardness

/-!
# Cai–Fu affine evaluation over a fixed exact field extension

Definition 2.10 may use a fourth root of unity in the realizing field,
even when the original input weights lie in a smaller exact field. The
complete planar incidence word is unchanged by coefficient embedding.
The extension evaluator computes the embedded answer, and a fixed
rational-linear retraction returns the original-field answer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P Q : Presentation 2)
  (embedding : P.K →ₐ[ℚ] Q.K)
  (language : WeightedLanguage P.K 2)

/-- The original numeric CSP and physical incidence word remain valid
after mapping only the fixed signature values. -/
theorem rawPlanarIncidenceValid_mapValues
    {input : RawInstance × RawCode}
    (h : RawPlanarIncidenceValid P language input) :
    RawPlanarIncidenceValid Q (language.mapValues embedding) input :=
  ⟨h.wellFormed, h.rotationAccepted, h.codeMatches, h.planar⟩

/-- A standard-TM2 identity-byte printer from the original certified
source to the same certified numeric and rotation word over the
extension. The subtype proofs do not add encoded bytes. -/
noncomputable def fixedLanguageRawPlanarIncidenceMapValuesProgram :
    Program
      (FixedLanguageRawPlanarIncidenceSource P language)
      (FixedLanguageRawPlanarIncidenceSource Q
        (language.mapValues embedding))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding Q
        (language.mapValues embedding)) := by
  let raw :=
    (Program.identity
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding)).restrictInput
          (predicate := RawPlanarIncidenceValid P language)
  exact raw.certifyOutput (by
    intro input
    exact rawPlanarIncidenceValid_mapValues
      P Q embedding language input.property)

/-- Mapping the values of a raw planar incidence source keeps the underlying instance. -/
@[simp] theorem fixedLanguageRawPlanarIncidenceMapValuesProgram_run_val
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    ((fixedLanguageRawPlanarIncidenceMapValuesProgram
      P Q embedding language).run input).val = input.val :=
  rfl

/-- The mapped source answer is precisely the image of the original
answer, with the very same numeric CSP and complete incidence code. -/
theorem fixedLanguageRawPlanarIncidenceMapValuesProgram_value
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    fixedLanguageRawPlanarIncidenceCSPValue Q
      (language.mapValues embedding)
      ((fixedLanguageRawPlanarIncidenceMapValuesProgram
        P Q embedding language).run input) =
      embedding (fixedLanguageRawPlanarIncidenceCSPValue
        P language input) := by
  change (input.val.1.denoteWeighted
      (language.mapValues embedding) input.property.wellFormed).partitionFunction =
    embedding ((input.val.1.denoteWeighted
      language input.property.wellFormed).partitionFunction)
  exact RawInstance.partitionFunction_mapValues
    embedding.toRingHom language input.val.1 input.property.wellFormed

/-- Run the fixed affine evaluator over the realizing exact field,
then recover its original-field answer by a paid rational-linear map. -/
noncomputable def fixedLanguageCaiFuAffineExtensionProgram
    {ι : Q.K}
    (data : FixedLanguageCaiFuAffineData Q
      (language.mapValues embedding) ι)
    (hι : ι ^ 2 = -1) :
    Program (FixedLanguageRawPlanarIncidenceSource P language)
      P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) :=
  (bitizedRationalLinearProgram Q P
    (fieldEmbeddingRetraction P Q embedding)).comp
      ((fixedLanguageCaiFuAffineProgram Q
        (language.mapValues embedding) data hι).comp
          (fixedLanguageRawPlanarIncidenceMapValuesProgram
            P Q embedding language))

/-- The affine program over a field extension computes the planar incidence CSP value. -/
theorem fixedLanguageCaiFuAffineExtensionProgram_exact
    {ι : Q.K}
    (data : FixedLanguageCaiFuAffineData Q
      (language.mapValues embedding) ι)
    (hι : ι ^ 2 = -1)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageCaiFuAffineExtensionProgram
      P Q embedding language data hι).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  simp only [fixedLanguageCaiFuAffineExtensionProgram,
    Program.comp_run, bitizedRationalLinearProgram_run]
  rw [fixedLanguageCaiFuAffineProgram_exact,
    fixedLanguageRawPlanarIncidenceMapValuesProgram_value]
  exact fieldEmbeddingRetraction_apply P Q embedding _

/-- The affine program over a field extension runs in polynomial time. -/
theorem fixedLanguageCaiFuAffineExtensionProgram_polytime
    {ι : Q.K}
    (data : FixedLanguageCaiFuAffineData Q
      (language.mapValues embedding) ι)
    (hι : ι ^ 2 = -1) :
    PolytimeComputable
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageCaiFuAffineExtensionProgram
        P Q embedding language data hι).run :=
  (fixedLanguageCaiFuAffineExtensionProgram
    P Q embedding language data hι).polytime

/-- The published affine realization over any fixed exact extension
gives FP on the original presentation's full planar incidence source. -/
theorem fixedLanguageCaiFuAffineExtension_inFP
    {ι : Q.K}
    (data : FixedLanguageCaiFuAffineData Q
      (language.mapValues embedding) ι)
    (hι : ι ^ 2 = -1) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  have hfun : fixedLanguageRawPlanarIncidenceCSPValue P language =
      (fixedLanguageCaiFuAffineExtensionProgram
        P Q embedding language data hι).run := by
    funext input
    exact (fixedLanguageCaiFuAffineExtensionProgram_exact
      P Q embedding language data hι input).symm
  rw [hfun]
  exact fixedLanguageCaiFuAffineExtensionProgram_polytime
    P Q embedding language data hι

/-- The enlarged affine branch over a field extension, a predicate beside
the same-field easy predicate. -/
def FixedLanguageCaiFuAffineOverExtension : Prop :=
  ∃ (Q : Presentation 2) (embedding : P.K →ₐ[ℚ] Q.K)
      (ι : Q.K),
    ι ^ 2 = -1 ∧
      Nonempty (FixedLanguageCaiFuAffineData Q
        (language.mapValues embedding) ι)

/-- An affine language over a field extension has a polynomial-time planar counting algorithm. -/
theorem fixedLanguageCaiFuAffineOverExtension_inFP
    (h : FixedLanguageCaiFuAffineOverExtension P language) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  obtain ⟨Q, embedding, ι, hι, ⟨data⟩⟩ := h
  exact fixedLanguageCaiFuAffineExtension_inFP
    P Q embedding language data hι

end SymPlGH.Bridge
