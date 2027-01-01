module

public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientPalette
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import PlanarHom.FixedFieldEncodingTransport

/-!
# Exact closed queries under coefficient extension

The graph and all numeric mark labels are unchanged by a coefficient
embedding. Each direction queries the identical closed instance.
Answer conversion uses the fixed rational-coordinate inclusion or
its rational-linear retraction on the embedded values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity
open PlanarHom.FixedFieldEncodingTransport
open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {F : ExactFieldPresentation} (embed : P.field.K →ₐ[ℚ] F.K)

/-- Coefficient extension keeps the public record. -/
theorem FieldedInput.publicRecord_coefficientEquiv (input : FieldedInput P) :
    (FieldedInput.coefficientEquiv embed.toRingHom input).publicRecord = input.publicRecord := by
  simp only [FieldedInput.publicRecord,FieldedInput.coefficientEquiv,Equiv.coe_fn_mk,List.map_map]
  rfl

theorem lawOffBoundary_empty_iff
    {Q : Presentation l r} (S : ResiduePalette Q) (input : FieldedInput Q) :
    S.LawOffBoundary input ∅ ↔ S.Law input :=
  ⟨fun h => ⟨fun v => h.1 v (Set.notMem_empty _),fun v => h.2 v (Set.notMem_empty _)⟩,
    fun h => ⟨fun v _ => h.1 v,fun v _ => h.2 v⟩⟩

/-- The degree-certified closed inputs have identical syntax in the
two coefficient fields. -/
def ResiduePalette.coefficientEquiv (R : ResiduePalette P) : ResidueInput R ≃
    ResidueInput (R.coefficientExtend embed.toRingHom) :=
  (FieldedInput.coefficientEquiv embed.toRingHom).subtypeEquiv (fun input =>
    (lawOffBoundary_empty_iff R input).symm.trans
      ((R.lawOffBoundary_coefficientEquiv embed.toRingHom input ∅).symm.trans
        (lawOffBoundary_empty_iff (R.coefficientExtend embed.toRingHom) _)))

/-- Coefficient extension does not change the bit encoding of a residue input. -/
theorem ResiduePalette.coefficientEquiv_bits (R : ResiduePalette P) (input : ResidueInput R) :
    (residueInputBits (R.coefficientExtend embed.toRingHom)).encode (R.coefficientEquiv embed input) =
      (residueInputBits R).encode input := by
  change Bridge.encodeAlphabetWord (encodeFieldedInput (P.coefficientExtend embed.toRingHom)
    (FieldedInput.coefficientEquiv embed.toRingHom input.val)) =
    Bridge.encodeAlphabetWord (encodeFieldedInput P input.val)
  simp only [encodeFieldedInput_eq_publicRecord,FieldedInput.publicRecord_coefficientEquiv]

private theorem fieldedValue_coefficientEquiv (input : FieldedInput P) :
    fieldedValue (P.coefficientExtend embed.toRingHom) (FieldedInput.coefficientEquiv embed.toRingHom input) =
      embed (fieldedValue P input) := by
  change fieldedValue (P.coefficientExtend embed.toRingHom) (FieldedInput.coefficientEquiv embed.toRingHom input) =
      embed.toRingHom (fieldedValue P input)
  simp only [fieldedValue,map_sum,map_mul,map_prod]
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro right _
  simp only [FieldedInput.coefficientEquiv,Equiv.coe_fn_mk]
  congr 1
  · congr 1
    apply Finset.prod_congr rfl
    intro v _
    simpa only [gradedProductTable_apply] using coefficientLeftWord_get embed.toRingHom (input.leftMarks v) (left v)
  · apply Finset.prod_congr rfl
    intro v _
    simpa only [gradedProductTable_apply] using coefficientRightWord_get embed.toRingHom (input.rightMarks v) (right v)

/-- The residue value after coefficient extension is the embedding of the original residue value. -/
theorem residueValue_coefficientEquiv (input : ResidueInput R) :
    residueValue (R.coefficientExtend embed.toRingHom) (R.coefficientEquiv embed input) =
      embed (residueValue R input) :=
  fieldedValue_coefficientEquiv embed input.val

private def coefficientForwardProgram (R : ResiduePalette P) :
    Program (ResidueInput R) (ResidueInput (R.coefficientExtend embed.toRingHom))
      (residueInputBits R) (residueInputBits (R.coefficientExtend embed.toRingHom)) :=
  Program.ofPolytime _ _ (R.coefficientEquiv embed) (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (residueInputBits R)).polytime)
    · intro _; rfl
    · intro input
      exact (R.coefficientEquiv_bits embed input).symm)

def coefficientReverseProgram (R : ResiduePalette P) :
    Program (ResidueInput (R.coefficientExtend embed.toRingHom)) (ResidueInput R)
      (residueInputBits (R.coefficientExtend embed.toRingHom)) (residueInputBits R) :=
  Program.ofPolytime _ _ (R.coefficientEquiv embed).symm (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
      (raw := (Program.identity (residueInputBits (R.coefficientExtend embed.toRingHom))).polytime)
    · intro _; rfl
    · intro input
      change (residueInputBits (R.coefficientExtend embed.toRingHom)).encode input = _
      simpa only [Equiv.apply_symm_apply] using R.coefficientEquiv_bits embed ((R.coefficientEquiv embed).symm input))

abbrev TwoSortedCoefficientQueries.FieldBits (K : ExactFieldPresentation) :=
  (numberFieldEncoding K.planarHomBasis).toFinEncoding
open TwoSortedCoefficientQueries

/-- Evaluate the embedded instance by querying the original field and
embedding the answer. -/
def residueCoefficientExtensionFiniteQuery (R : ResiduePalette P) :
    StructuredFiniteQuery (residueInputBits (R.coefficientExtend embed.toRingHom)) (residueInputBits R)
      (FieldBits F) (FieldBits P.field)
      (residueValue (R.coefficientExtend embed.toRingHom)) (residueValue R) := by
  let includeProgram : Program P.field.K F.K (FieldBits P.field) (FieldBits F) :=
    Program.ofPolytime _ _ embed (fp_fieldEmbedding P.field.planarHomBasis F.planarHomBasis embed)
  exact (ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := coefficientReverseProgram embed R
    recoverProgram := includeProgram.comp
      (projectSecond (residueInputBits (R.coefficientExtend embed.toRingHom)) (FieldBits P.field))
    correct := fun input => by
      change embed (residueValue R ((R.coefficientEquiv embed).symm input)) =
        residueValue (R.coefficientExtend embed.toRingHom) input
      simpa only [Equiv.apply_symm_apply] using
        (residueValue_coefficientEquiv embed ((R.coefficientEquiv embed).symm input)).symm } 0)

/-- Evaluate the original instance by querying its coefficient extension
and retracting the answer by a fixed rational-linear program. -/
theorem exists_residueCoefficientDescentFiniteQuery (R : ResiduePalette P) :
    Nonempty (StructuredFiniteQuery (residueInputBits R) (residueInputBits (R.coefficientExtend embed.toRingHom))
      (FieldBits P.field) (FieldBits F)
      (residueValue R) (residueValue (R.coefficientExtend embed.toRingHom))) := by
  obtain ⟨ret,leftInverse,retFP⟩ := exists_fp_leftInverse P.field.planarHomBasis F.planarHomBasis
    embed.toLinearMap embed.injective
  let recover : Program F.K P.field.K (FieldBits F) (FieldBits P.field) :=
    Program.ofPolytime _ _ ret retFP
  refine ⟨(ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := coefficientForwardProgram embed R
    recoverProgram := recover.comp (projectSecond (residueInputBits R) (FieldBits F))
    correct := fun input => ?_ } 0)⟩
  change ret (residueValue (R.coefficientExtend embed.toRingHom) (R.coefficientEquiv embed input)) =
    residueValue R input
  rw [residueValue_coefficientEquiv]
  exact leftInverse _

end SymPlGH.TwoSorted
