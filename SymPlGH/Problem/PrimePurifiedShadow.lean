module

public import SymPlGH.Problem.ParallelInterpolationHardness
public import SymPlGH.Problem.RealNonnegativePublicDichotomy

/-!
# Positive shadows of prime-purified interactions

Prime purification makes the magnitude of every entry rational. The
shadow uses these magnitudes in the original exact number field. Equal
products of source entries give equal products of shadow entries, which
allows the shadow to be evaluated by parallel-edge interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem

open SymPlGH.Core

/-- The magnitude of a purified value is its rational prime product
on the support and zero elsewhere. -/
theorem primeGroupPurification_family_norm_eq_ratCast
    {d : ℕ} {I : Type*}
    (P : Statement.Presentation d) (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) → (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification P embedding rowArity family pure)
    (i : I) (assignment : Fin (rowArity i + 1) → Fin d) :
    ∃ r : ℚ, ‖pure (family i assignment)‖ = (r : ℝ) := by
  obtain ⟨ι, J, hι, hJ, prime, hprime, exponent, split, rfl⟩ := hpure
  let : Fintype ι := hι
  let : Fintype J := hJ
  let (i : ι) : NeZero (prime i ^ exponent i) :=
    ⟨pow_ne_zero _ (hprime i).ne_zero⟩
  by_cases hz : family i assignment = 0
  · exact ⟨0, by simp [hz, purificationOfValueGroup_zero]⟩
  let g : familyValueGroup P rowArity family :=
    ⟨Units.mk0 (family i assignment) hz,
      familyValue_mem_group P rowArity family i assignment hz⟩
  let original := embeddedValueGroupCharacter P embedding rowArity family
  rw [purificationOfValueGroup_family_nonzero P embedding rowArity family
    (splitPrimeCharacter J split original) i assignment hz]
  change ∃ r : ℚ, ‖((splitPrimeCharacter J split original g : ℂˣ) : ℂ)‖ = _
  rw [splitPrimeCharacter_norm J split original g, finitePrimeCharacter_norm J]
  exact ⟨_, rfl⟩

end SymPlGH.Problem

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem
open SymPlGH.Reduction.Exact

variable {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
variable (hpure : IsPrimeGroupPurification
  (purificationPresentation P)
  (presentationComplexEmbedding (purificationPresentation P))
  (fun _ : Unit => 1) (binaryFamily P.interaction) pure)

include hpure in
theorem primePurifiedEntry_norm_eq_ratCast (i j : Fin q) :
    ∃ r : ℚ, ‖pure (P.interaction.table i j)‖ = (r : ℝ) := by
  have h := primeGroupPurification_family_norm_eq_ratCast
    (purificationPresentation P)
    (presentationComplexEmbedding (purificationPresentation P))
    (fun _ : Unit => 1) (binaryFamily P.interaction) pure hpure
    () (Fin.snoc (fun _ : Fin 1 => i) j)
  have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
  simpa only [binaryFamily, binaryTable, Fin.snoc_apply_zero, hlast, Fin.snoc_last] using h

noncomputable def primePurifiedShadowRat (i j : Fin q) : ℚ :=
  Classical.choose (primePurifiedEntry_norm_eq_ratCast P pure hpure i j)

theorem primePurifiedShadowRat_cast (i j : Fin q) :
    ((primePurifiedShadowRat P pure hpure i j) : ℝ) =
      ‖pure (P.interaction.table i j)‖ :=
  (Classical.choose_spec (primePurifiedEntry_norm_eq_ratCast P pure hpure i j)).symm

/-- The positive shadow of a prime purification in the source field. -/
def primePurifiedShadowInteraction : SymmetricInteraction P.field.K q where
  table i j := (primePurifiedShadowRat P pure hpure i j : P.field.K)
  symmetric i j := by
    apply congrArg (fun r : ℚ => (r : P.field.K))
    apply Rat.cast_injective (α := ℝ)
    rw [primePurifiedShadowRat_cast P pure hpure i j,
      primePurifiedShadowRat_cast P pure hpure j i, P.interaction.symmetric i j]

/-- The prime purified shadow embeds as the modulus of the purification of each entry. -/
theorem primePurifiedShadow_embeds (i j : Fin q) :
    P.field.complexEmbedding
      ((primePurifiedShadowInteraction P pure hpure).table i j) =
        (‖pure (P.interaction.table i j)‖ : ℝ) := by
  change P.field.complexEmbedding
    ((primePurifiedShadowRat P pure hpure i j) : P.field.K) = _
  rw [map_ratCast, ← RCLike.ofReal_ratCast, primePurifiedShadowRat_cast P pure hpure i j]
  rfl

include hpure in
/-- A purified entry vanishes exactly when the original entry vanishes. -/
theorem primePurifiedEntry_norm_zero_iff (i j : Fin q) :
    ‖pure (P.interaction.table i j)‖ = 0 ↔ P.interaction.table i j = 0 := by
  have h : P.field.complexEmbedding
      ((primePurifiedExactInteraction P pure).table i j) = pure (P.interaction.table i j) :=
    primePurifiedExactInteraction_embeds P pure hpure i j
  rw [norm_eq_zero, ← h, map_eq_zero_iff P.field.complexEmbedding P.field.complexEmbedding.injective]
  exact (primePurifiedExact_zero_iff P pure hpure i j).symm

/-- An entry of the prime purified shadow vanishes exactly when the original entry vanishes. -/
theorem primePurifiedShadow_zero_iff (i j : Fin q) :
    (primePurifiedShadowInteraction P pure hpure).table i j = 0 ↔
      P.interaction.table i j = 0 := by
  rw [← map_eq_zero_iff P.field.complexEmbedding P.field.complexEmbedding.injective,
    primePurifiedShadow_embeds P pure hpure i j, Complex.ofReal_eq_zero]
  exact primePurifiedEntry_norm_zero_iff P pure hpure i j

end SymPlGH.GHStatement
