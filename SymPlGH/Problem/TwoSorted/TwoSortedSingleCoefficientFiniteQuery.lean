module

public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientQueries
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue

/-!
# Exact coefficient inclusion of singleton marks

The input word is preserved byte for byte. A rational-linear
left inverse of the field embedding recovers the answer in
the original fixed basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Complexity PlanarHom.FixedFieldEncodingTransport
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

variable {l r : ℕ} {P : Presentation l r} {F : ExactFieldPresentation}
  (embed : P.field.K →ₐ[ℚ] F.K) (R : ResiduePalette P)

local notation "Extended" => R.coefficientExtend embed.toRingHom

private def forgetSingle (input : SingleResidueInput R) : ResidueInput R :=
  ⟨input.val, input.property.to_law⟩

set_option backward.isDefEq.respectTransparency false in
/-- The embedded input still has exactly one legal field at each vertex. -/
def coefficientSingleInput (input : SingleResidueInput R) : SingleResidueInput Extended := by
  refine ⟨FieldedInput.coefficientEquiv embed.toRingHom input.val, ?_⟩
  constructor
  · intro v
    obtain ⟨mark,row,grade⟩ := input.property.1 v
    refine ⟨coefficientLeftLabel embed.toRingHom mark, ?_, ?_⟩
    · change (input.val.leftMarks v).map (coefficientLeftLabel embed.toRingHom) = _
      rw [row]
      rfl
    · change R.left_grade ((coefficientLeftLabel embed.toRingHom).symm
        (coefficientLeftLabel embed.toRingHom mark)) = _
      rw [Equiv.symm_apply_apply]
      exact grade
  · intro v
    obtain ⟨mark,row,grade⟩ := input.property.2 v
    refine ⟨coefficientRightLabel embed.toRingHom mark, ?_, ?_⟩
    · change (input.val.rightMarks v).map (coefficientRightLabel embed.toRingHom) = _
      rw [row]
      rfl
    · change R.right_grade ((coefficientRightLabel embed.toRingHom).symm
        (coefficientRightLabel embed.toRingHom mark)) = _
      rw [Equiv.symm_apply_apply]
      exact grade

private theorem coefficientSingleInput_bits (input : SingleResidueInput R) :
    (singleResidueBits Extended).encode (coefficientSingleInput embed R input) =
      (singleResidueBits R).encode input :=
  R.coefficientEquiv_bits embed (forgetSingle R input)

/-- Coefficient inclusion maps single-residue values. -/
theorem singleResidueValue_coefficientSingleInput (input : SingleResidueInput R) :
    singleResidueValue Extended (coefficientSingleInput embed R input) =
      embed (singleResidueValue R input) :=
  residueValue_coefficientEquiv embed (forgetSingle R input)

abbrev TwoSortedSingleCoefficientFiniteQuery.FieldBits (T : ExactFieldPresentation) :=
  (numberFieldEncoding T.planarHomBasis).toFinEncoding
open TwoSortedSingleCoefficientFiniteQuery

/-- The embedded singleton query and its rational-linear recovery
preserve the original graph. -/
theorem exists_singleCoefficientDescentFiniteQuery_preservingGraph :
    ∃ reduction : StructuredFiniteQuery (singleResidueBits R) (singleResidueBits Extended)
      (FieldBits P.field) (FieldBits F) (singleResidueValue R) (singleResidueValue Extended),
      ∀ input output, output ∈ reduction.queries input → output.val.graph = input.val.graph := by
  obtain ⟨ret,leftInverse,retFP⟩ := exists_fp_leftInverse P.field.planarHomBasis F.planarHomBasis
    embed.toLinearMap embed.injective
  let recover : Program F.K P.field.K (FieldBits F) (FieldBits P.field) :=
    Program.ofPolytime _ _ ret retFP
  let transform : Program (SingleResidueInput R) (SingleResidueInput Extended)
      (singleResidueBits R) (singleResidueBits Extended) :=
    Program.ofPolytime _ _ (coefficientSingleInput embed R) (by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding (inputMap := id)
        (raw := (Program.identity (singleResidueBits R)).polytime)
      · intro _
        rfl
      · intro input
        exact (coefficientSingleInput_bits embed R input).symm)
  refine ⟨(ProgramRecovery.toStructuredFiniteQuery {
    transformProgram := transform
    recoverProgram := recover.comp (projectSecond (singleResidueBits R) (FieldBits F))
    correct := fun input => ?_ } 0), ?_⟩
  · change ret (singleResidueValue Extended (coefficientSingleInput embed R input)) =
      singleResidueValue R input
    rw [singleResidueValue_coefficientSingleInput]
    exact leftInverse _
  · intro input output member
    change output ∈ [coefficientSingleInput embed R input] at member
    obtain rfl := List.mem_singleton.mp member
    rfl

/-- Each original singleton query reduces to its embedded singleton
query and a rational-linear recovery in the original field. -/
theorem exists_singleCoefficientDescentFiniteQuery :
    Nonempty (StructuredFiniteQuery (singleResidueBits R) (singleResidueBits Extended)
      (FieldBits P.field) (FieldBits F) (singleResidueValue R) (singleResidueValue Extended)) := by
  obtain ⟨reduction,_⟩ := exists_singleCoefficientDescentFiniteQuery_preservingGraph embed R
  exact ⟨reduction⟩

end SymPlGH.TwoSorted
