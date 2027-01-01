module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRealPinContinuation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralEncodedHardAssembly

/-!
# The mixed-parity hard direction on the original incidence code

The selected mixed row gives the actual right unary. Its weight
either leaves the fourth roots, squares to minus one, or gives a
unit pin in the copy basis. The pin case pays all bounded gadgets
before applying the unrestricted equality-removal query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

/-- The original mixed-parity Cai–Fu hard direction with the
unrestricted, paid equality adjunction supplied explicitly. -/
theorem caiFuTheorem311_named_rawIncidenceHard_of_equalityQuery
    (P : Presentation 2)
    (mixed : let Q := caiFuHadamardRightOnlyPresentation P
      ∃ label : Fin Q.palette.right.length, MixedParitySupport (Q.palette.right.get label).table)
    (notProduct : ¬ FixedLanguageProductType P (languageOfList P.palette.right))
    (notAffine : ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P (languageOfList P.palette.right)))
    (paidEquality : let R := P.extend [] [caiFuRightEqualitySignature]
      StructuredFiniteQuery
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding R (languageOfList R.palette.right))
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P (languageOfList P.palette.right))
        (valueBitEncoding P) (valueBitEncoding P)
        (fixedLanguageRawPlanarIncidenceCSPValue R (languageOfList R.palette.right))
        (fixedLanguageRawPlanarIncidenceCSPValue P (languageOfList P.palette.right))) :
    FixedLanguageRawPlanarIncidenceCSPTuringHard P (languageOfList P.palette.right) := by
  classical
  obtain ⟨bound, _, actual, scalar, weight, scalarNe, weightNe, table⟩ :=
    caiFuNamedHadamardMixed_exists_boundedRightUnary P mixed
  let wideBound := max 4 bound
  have wide : 4 ≤ wideBound := le_max_left _ _
  let unary := actual.widenCaiFuEQcBound (le_max_right 4 bound)
  have read (bit : Fin 2) : unary.sourceValue ![bit] =
      scalar * (if bit = 0 then (1 : P.K) else weight) := table bit
  obtain ⟨label, arity, nonproduct⟩ := caiFuNamedNonproduct_of_languageNotProduct P notProduct
  by_cases root : weight ^ 4 = 1
  · have factors : (weight ^ 2 - 1) * (weight ^ 2 + 1) = 0 := by
      calc
        _ = weight ^ 4 - 1 := by ring
        _ = _ := sub_eq_zero.mpr root
    rcases mul_eq_zero.mp factors with real | imaginary
    · have square : weight ^ 2 = (1 : P.K) ^ 2 := by simpa using sub_eq_zero.mp real
      have sign := sq_eq_sq_iff_eq_or_eq_neg.mp square
      let colour : Fin 2 := if weight = 1 then 0 else 1
      have weightRead : weight = if colour = 0 then (1 : P.K) else -1 := by
        by_cases one : weight = 1
        · simp [colour, one]
        · have negative := sign.resolve_left one
          simp [colour, negative]
      have realRead (bit : Fin 2) : unary.sourceValue ![bit] =
          scalar * (if bit = 0 then (1 : P.K) else if colour = 0 then 1 else -1) := by
        rw [read, weightRead]
      have equalityHard := caiFuMixedRealUnary_equalityExtended_rawHard P wideBound colour
        unary scalar scalarNe realRead notProduct notAffine
      intro problem
      obtain ⟨hard⟩ := equalityHard problem
      exact ⟨hard.compOfOracleOutputSize paidEquality []
        (fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize P (languageOfList P.palette.right))⟩
    · have square : weight ^ 2 = -1 := eq_neg_of_add_eq_zero_left imaginary
      obtain ⟨out, s, w, scaleNe, ratioNe, fourth, outTable⟩ :=
        caiFuHadamardImaginaryUnary_nonaffine_exists_nonFourthRightUnary P wideBound (by omega)
          unary scalar weight scalarNe square read notAffine
      exact caiFuHadamardActualNonFourthRightUnary_rawIncidenceHard P wideBound wide label arity nonproduct
        out s w scaleNe ratioNe fourth outTable
  · exact caiFuHadamardActualNonFourthRightUnary_rawIncidenceHard P wideBound wide label arity nonproduct
      unary scalar weight scalarNe weightNe root read

/-- If every presentation obtained from `P` has a paid equality query, the hardness direction of
    the full encoded dichotomy holds for `P`. -/
theorem caiFuLiteralComplexFullEncodedHardDirection_of_equalityQuery
    (P : Presentation 2)
    (paidEquality : ∀ Q : Presentation 2, let R := Q.extend [] [caiFuRightEqualitySignature]
      StructuredFiniteQuery
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding R (languageOfList R.palette.right))
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding Q (languageOfList Q.palette.right))
        (valueBitEncoding Q) (valueBitEncoding Q)
        (fixedLanguageRawPlanarIncidenceCSPValue R (languageOfList R.palette.right))
        (fixedLanguageRawPlanarIncidenceCSPValue Q (languageOfList Q.palette.right))) :
    CaiFuLiteralComplexFullEncodedHardDirection P :=
  caiFuLiteralComplexFullEncodedHardDirection_of_mixed P (fun Q mixed product affine =>
    caiFuTheorem311_named_rawIncidenceHard_of_equalityQuery Q mixed product affine (paidEquality Q))

end SymPlGH.Bridge
