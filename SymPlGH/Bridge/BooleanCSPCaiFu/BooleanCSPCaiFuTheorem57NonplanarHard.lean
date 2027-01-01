module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativeDefectExtraction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativeMinor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementRelativePinQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralProductParityAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPinnedPhaseHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRelativePinElimination
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57HadamardWitness

/-!
# Exact nonplanar hardness for the Cai–Fu crossover branch

Every outside-affine complement-invariant full-support phase gives
an actual scaled disequality in its singleton language. The shared
reference eliminates both pins by fixed paid substitutions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- An outside-affine complement-invariant phase gives a nonzero scaled
disequality using its own table alone. -/
theorem CaiFuUniformPhaseTable.exists_scaledDisequality
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {arity : ℕ}
    (source : CaiFuUniformPhaseTable P L arity)
    (invariant : ∀ word, source.table (fun i => word i + 1) = source.table word)
    (outside : ¬ IsCFGWBinaryAffine Complex.I source.complexSignature) :
    ∃ scalar : P.K, scalar ≠ 0 ∧
      NonplanarRealizable (fixedTableLanguage source.table) 2
        (fun word => if word 0 = word 1 then 0 else scalar) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let f := source.table
  let S := fixedTableLanguage f
  have generator : NonplanarRealizable S arity f :=
    NonplanarRealizable.generator (L := S) ⟨0, Nat.zero_lt_one⟩
  by_cases squares : ∀ word, f word ^ 2 = f (fun _ => 0) ^ 2
  · have noSign (ports : Finset (Fin arity)) :
        ∃ word : Fin arity → Fin 2, f word ≠ f (fun _ => 0) *
          (-1 : P.K) ^ ((Finset.univ.filter (fun i => word i = 1)).filter (fun i => i ∈ ports)).card := by
      apply not_forall.mp
      intro formula
      exact outside (caiFuSignedFormula_literalComplexAffine P f ports formula)
    obtain ⟨pivot, mask, absent, defect⟩ :=
      caiFuRelativeDefect_of_not_signFormula f (source.nonzero _) squares noSign
    obtain ⟨point, different⟩ := noSign ∅
    have negative : f point = -f (fun _ => 0) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (squares point)).resolve_left (by simpa using different)
    refine ⟨4 * f (fun _ => 0) ^ 2 * f mask, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (source.nonzero _))) (source.nonzero mask)
    · exact caiFuComplementInvariant_derivativeDefect_realizable S f generator invariant squares
        pivot mask absent defect source.nonzero point negative
  · obtain ⟨point, different⟩ := not_forall.mp squares
    refine ⟨2 * f (fun _ => 0) * f point, ?_, ?_⟩
    · exact caiFuRelativeDisequality_scale_ne_zero _ _ (by norm_num) (source.nonzero _) (source.nonzero point)
    · exact caiFuComplementCovariant_binarySeries_realizable S f generator 1 (by simp)
        (by simpa only [one_mul] using invariant) point
        (caiFuRelativeFourthPower_square_negative _ _ (source.uniform point) different)

/-- The shared-reference compiler and the two connector substitutions
transfer the pinned hard phase source back to any roster realizing it. -/
theorem CaiFuUniformPhaseTable.complementInvariant_structuredHard
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {arity : ℕ}
    (source : CaiFuUniformPhaseTable P L arity)
    (invariant : ∀ word, source.table (fun i => word i + 1) = source.table word)
    (outside : ¬ IsCFGWBinaryAffine Complex.I source.complexSignature) :
    CheckedRawCSPStructuredTuringHard P L := by
  let S := fixedTableLanguage source.table
  have fixedInvariant (label : Fin S.signatureCount) (word : Fin (S.arity label) → Fin 2) :
      S.signature label (fun i => word i + 1) = S.signature label word := invariant word
  obtain ⟨scalar, nonzero, actual⟩ := source.exists_scaledDisequality invariant outside
  apply caiFuRelativePin_structuredHard_of_realizedSingleton P L source.table source.actual
    scalar nonzero actual
  intro problem
  obtain ⟨outer⟩ := source.fixedTableWithPins_structuredHard outside problem
  exact ⟨outer.compOfOracleOutputSize (caiFuPinnedRelativeStructuredQuery P S fixedInvariant) []
    (checkedRawCSP_coordinatePolynomialOutputSize P (caiFuRelativePinLanguage S))⟩

/-- A named parity row outside the affine class makes the exact original
right Hadamard roster a structured nonplanar hard source. -/
theorem caiFuNamedParityNonaffine_transformedCSP_structuredHard
    (P : Presentation 2) (label : Fin P.palette.right.length) (parity : Fin 2)
    (supported : let source := P.palette.right.get label; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → source.table word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I ((P.palette.right.get label).map (presentationComplexEmbedding P))) :
    let Q := Holographic.presentation P (caiFuHadamardMatrix (F := P.K))
    CheckedRawCSPStructuredTuringHard Q (languageOfList Q.palette.right) := by
  rcases caiFuNamedParityNonaffine_transformedCSP_hardOrInvariantPhase P label parity supported outside with
    hard | ⟨_, source, invariant, bad⟩
  · exact hard
  · exact source.complementInvariant_structuredHard invariant bad

end SymPlGH.Bridge
