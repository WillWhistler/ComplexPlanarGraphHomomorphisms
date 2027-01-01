module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuChartParityAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePublicIdentity

/-!
# The Cai–Fu matchgate class in the full Hadamard basis

The ordered word equations are those of Cai–Fu (2.5). The checked
algorithm uses the inverse Hadamard transform on the right. Each
ordered identity is homogeneous in the table, so its nonzero
arity-dependent factor can be cancelled.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (HasBinaryMatchgateIdentities binaryToggleAt)

private theorem matchgateIdentities_iff_of_scale
    {K : Type} [Field K] {arity : ℕ} (first second : (Fin arity → Fin 2) → K)
    (scale : K) (scaleNe : scale ≠ 0) (read : ∀ word, first word = scale * second word) :
    HasBinaryMatchgateIdentities (⟨arity, first⟩ : SymPlGH.Statement.Signature K 2) ↔
      HasBinaryMatchgateIdentities (⟨arity, second⟩ : SymPlGH.Statement.Signature K 2) := by
  have factor (m : ℕ) (positions : Fin m → Fin arity) (a b : Fin arity → Fin 2) :
      (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
        first (binaryToggleAt a (positions t)) * first (binaryToggleAt b (positions t))) =
      scale ^ 2 * (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
        second (binaryToggleAt a (positions t)) * second (binaryToggleAt b (positions t))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [read, read]
    ring
  constructor
  · intro identities m positions ordered a b covered
    have zero := identities m positions ordered a b covered
    change (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
      first (binaryToggleAt a (positions t)) * first (binaryToggleAt b (positions t))) = 0 at zero
    rw [factor] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ scaleNe)
  · intro identities m positions ordered a b covered
    change (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
      first (binaryToggleAt a (positions t)) * first (binaryToggleAt b (positions t))) = 0
    rw [factor]
    exact mul_eq_zero.mpr (Or.inr (identities m positions ordered a b covered))

/-- Every ordered row satisfies the matchgate identities after the
same full Boolean Hadamard transform. -/
def FixedLanguageCaiFuH2MIdentityClass
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  ∀ label : Fin language.signatureCount,
    HasBinaryMatchgateIdentities
      (⟨language.arity label, caiFuFullHadamard (language.signature label)⟩ : SymPlGH.Statement.Signature P.K 2)

/-- The paper's full-transform equations characterize the checked
Hadamard chart class at every ordered arity. -/
theorem fixedLanguageCaiFuH2MIdentityClass_iff_chart
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    FixedLanguageCaiFuH2MIdentityClass P language ↔
      FixedLanguageCaiFuH2MChartClass P language := by
  let : CharZero P.K := algebraRat.charZero P.K
  unfold FixedLanguageCaiFuH2MIdentityClass FixedLanguageCaiFuH2MChartClass
  apply forall_congr'
  intro label
  let source := fixedLanguageSymbolSignature P language label
  let target := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) source
  let Q := Holographic.presentation (caiFuCanonicalH2MPresentation P language)
    (caiFuHadamardMatrix (F := P.K))
  have scaleNe : ((2 : P.K)⁻¹) ^ source.arity ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (by norm_num))
  have equations := matchgateIdentities_iff_of_scale target.table
    (caiFuFullHadamard source.table) _ scaleNe (caiFuRightHadamard_eq_scaledFull P source)
  exact equations.symm.trans (caiFuMatchgateChart_iff_hasBinaryMatchgateIdentities Q target).symm

/-- Extending the coefficient field preserves and reflects the
ordered equations on the same table. -/
theorem hasBinaryMatchgateIdentities_map_iff
    {K F : Type} [Field K] [Field F] (map : K →+* F)
    (signature : SymPlGH.Statement.Signature K 2) :
    HasBinaryMatchgateIdentities (signature.map map) ↔ HasBinaryMatchgateIdentities signature := by
  have mapped (m : ℕ) (positions : Fin m → Fin signature.arity) (a b : Fin signature.arity → Fin 2) :
      (∑ t : Fin m, (-1 : F) ^ (t.val + 1) *
        (signature.map map).table (binaryToggleAt a (positions t)) *
        (signature.map map).table (binaryToggleAt b (positions t))) =
      map (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
        signature.table (binaryToggleAt a (positions t)) *
        signature.table (binaryToggleAt b (positions t))) := by
    simp only [SymPlGH.Statement.Signature.map, map_sum, map_mul, map_pow, map_neg, map_one]
  constructor
  · intro identities m positions ordered a b covered
    have zero := identities m positions ordered a b covered
    rw [mapped, ← map_zero map] at zero
    exact map.injective zero
  · intro identities m positions ordered a b covered
    exact (mapped m positions a b).trans (by rw [identities m positions ordered a b covered, map_zero])

end SymPlGH.Bridge
