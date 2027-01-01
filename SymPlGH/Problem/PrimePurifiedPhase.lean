module

public import SymPlGH.Problem.PrimePurifiedShadow
public import SymPlGH.Problem.SupportedPurificationFreshPrime

/-!
# Torsion phase and prime exponents of a purified GH matrix

A common split of the generated entry group gives symmetric phase and
exponent tables. The torsion phase is defined in the original exact
field, and its product with the positive shadow recovers the purified
interaction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH SymPlGH.Problem SymPlGH.Core

/-- On a supported entry, the purified magnitude is the rational
prime product of its chosen free coordinates. -/
theorem primePurifiedEntry_norm_eq_primeCharacter_of_split
    {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    {J T : Type} [Fintype J] [CommGroup T] [Finite T]
    (split : ghBinaryValueGroup P ≃* (J → Multiplicative ℤ) × T)
    (hcharacter : pure = purificationOfValueGroup
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      (splitPrimeCharacter J split
        (embeddedValueGroupCharacter (purificationPresentation P)
          (presentationComplexEmbedding (purificationPresentation P))
          (fun _ : Unit => 1) (binaryFamily P.interaction))))
    (i j : Fin q) (hne : P.interaction.table i j ≠ 0) :
    ‖pure (P.interaction.table i j)‖ =
      (((finiteRationalPrimeCharacter J
        (split (ghBinaryEntryAt P i j hne)).1 : ℚˣ) : ℚ) : ℝ) := by
  let Q := purificationPresentation P
  let embedding := presentationComplexEmbedding Q
  let g := ghBinaryEntryAt P i j hne
  let original := embeddedValueGroupCharacter Q embedding
    (fun _ : Unit => 1) (binaryFamily P.interaction)
  have hval := primePurifiedExact_table_eq_character_at P pure hpure
    J T split hcharacter i j hne
  have h := congrArg Units.val
    (fieldPrimeValueGroupCharacter_toComplex Q embedding
      (fun _ : Unit => 1) (binaryFamily P.interaction) J T split g)
  change embedding (fieldPrimeValueGroupCharacter Q
      (fun _ : Unit => 1) (binaryFamily P.interaction) J T split g).val =
    ((splitPrimeCharacter J split original g : ℂˣ) : ℂ) at h
  have hpurified := primePurifiedExactInteraction_embeds P pure hpure i j
  change embedding ((primePurifiedExactInteraction P pure).table i j) =
    pure (P.interaction.table i j) at hpurified
  change (primePurifiedExactInteraction P pure).table i j =
    (fieldPrimeValueGroupCharacter Q
      (fun _ : Unit => 1) (binaryFamily P.interaction) J T split g).val at hval
  calc
    ‖pure (P.interaction.table i j)‖ = ‖embedding
      ((primePurifiedExactInteraction P pure).table i j)‖ :=
      congrArg norm hpurified.symm
    _ = ‖((splitPrimeCharacter J split original g : ℂˣ) : ℂ)‖ :=
      congrArg norm ((congrArg embedding hval).trans h)
    _ = _ := by
      rw [splitPrimeCharacter_norm J split original g, finitePrimeCharacter_norm J]

/-- The split gives one period for the whole phase table and one set
of prime coordinates for all nonzero shadow entries. -/
theorem primePurifiedExact_phasePrimeCoordinates
    {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    ∃ (J : Type) (_ : Fintype J)
      (exponent : Fin q → Fin q → J → Multiplicative ℤ)
      (phase : Fin q → Fin q → P.field.K) (period : ℕ),
      0 < period ∧
      (∀ i j, exponent i j = exponent j i) ∧
      (∀ i j, phase i j = phase j i) ∧
      (∀ i j, phase i j ^ period = 1) ∧
      (∀ i j, (primePurifiedExactInteraction P pure).table i j =
        phase i j * (primePurifiedShadowInteraction P pure hpure).table i j) ∧
      (∀ i j, P.interaction.table i j ≠ 0 →
        (primePurifiedShadowInteraction P pure hpure).table i j =
          (((finiteRationalPrimeCharacter J (exponent i j) : ℚˣ) : ℚ) : P.field.K)) := by
  classical
  obtain ⟨ι, J, hι, hJ, prime, hprime, power, split, hcharacter⟩ := hpure
  have hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure :=
    ⟨ι, J, hι, hJ, prime, hprime, power, split, hcharacter⟩
  let : Fintype ι := hι
  let : Fintype J := hJ
  let (i : ι) : NeZero (prime i ^ power i) := ⟨pow_ne_zero _ (hprime i).ne_zero⟩
  let T := (i : ι) → Multiplicative (ZMod (prime i ^ power i))
  let t (i j : Fin q) : ghBinaryValueGroup P :=
    split.symm (1, (split (ghBinaryEntryOrOne P (i, j))).2)
  let exponent (i j : Fin q) := (split (ghBinaryEntryOrOne P (i, j))).1
  let phase (i j : Fin q) : P.field.K := (t i j).val.val
  have ht (i j : Fin q) : IsOfFinOrder (t i j) :=
    split.symm.toMonoidHom.isOfFinOrder (IsOfFinOrder.prod_mk IsOfFinOrder.one
      (isOfFinOrder_of_finite ((split (ghBinaryEntryOrOne P (i, j))).2 : T)))
  have hphaseOrder (i j : Fin q) : IsOfFinOrder (phase i j) :=
    (Units.coeHom P.field.K).isOfFinOrder
      ((Subgroup.subtype (ghBinaryValueGroup P)).isOfFinOrder (ht i j))
  obtain ⟨period, hp, hkill⟩ := exists_uniform_pow_eq_one_of_finite
    (fun ij : Fin q × Fin q => phase ij.1 ij.2)
    (fun ij => hphaseOrder ij.1 ij.2)
  have hfactor (i j : Fin q) (hne : P.interaction.table i j ≠ 0) :
      (primePurifiedExactInteraction P pure).table i j =
        phase i j *
          (((finiteRationalPrimeCharacter J (exponent i j) : ℚˣ) : ℚ) : P.field.K) := by
    have hor := primePurifiedExact_table_eq_character_at P pure
      hpure J T split hcharacter i j hne
    have he : ghBinaryEntryAt P i j hne = ghBinaryEntryOrOne P (i, j) := by
      simp [ghBinaryEntryOrOne, hne]
    rw [he] at hor
    change (primePurifiedExactInteraction P pure).table i j = _ at hor
    rw [hor]
    exact congrArg Units.val
      (splitPrimeCharacterExact_factor (purificationPresentation P).K
        (ghBinaryValueGroup P) T J split (Subgroup.subtype (ghBinaryValueGroup P))
        (ghBinaryEntryOrOne P (i, j)))
  have hshadow (i j : Fin q) (hne : P.interaction.table i j ≠ 0) :
      (primePurifiedShadowInteraction P pure hpure).table i j =
        (((finiteRationalPrimeCharacter J (exponent i j) : ℚˣ) : ℚ) : P.field.K) := by
    have hn := primePurifiedEntry_norm_eq_primeCharacter_of_split
      P pure hpure split hcharacter i j hne
    rw [show ghBinaryEntryAt P i j hne = ghBinaryEntryOrOne P (i, j) by
      simp [ghBinaryEntryOrOne, hne]] at hn
    apply P.field.complexEmbedding.injective
    rw [primePurifiedShadow_embeds P pure hpure, hn, map_ratCast]
    exact RCLike.ofReal_ratCast _
  refine ⟨J, hJ, exponent, phase, period, hp, ?_, ?_,
    fun i j => hkill (i, j), ?_, hshadow⟩
  · intro i j
    simp only [exponent, ghBinaryEntryOrOne_symmetric P i j]
  · intro i j
    exact congrArg (fun g : ghBinaryValueGroup P =>
      (split.symm (1, (split g).2)).val.val) (ghBinaryEntryOrOne_symmetric P i j)
  · intro i j
    by_cases hzero : P.interaction.table i j = 0
    · have hpurified : (primePurifiedExactInteraction P pure).table i j = 0 :=
        (primePurifiedExact_zero_iff P pure hpure i j).mp hzero
      rw [hpurified, (primePurifiedShadow_zero_iff P pure hpure i j).mpr hzero, mul_zero]
    · rw [hfactor i j hzero, hshadow i j hzero]

end SymPlGH.GHStatement
