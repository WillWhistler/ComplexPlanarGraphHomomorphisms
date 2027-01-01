module

public import SymPlGH.Paper.Formula.Transport

/-!
# The original entries as images of the purified entries

Lemma 18.4 and Theorem 4.1. Let the entries of a zero-free edge be
`φ_{xy} g^{n_{xy}}` in a splitting of the entry group into a free part with
basis `g` and torsion. The purification replaces `g` by distinct primes `p`.
Then every purified entry is `φ_{xy} p^{n_{xy}}`, a root of unity times a
product of prime powers, and the map `J(ζ p^u) = ζ g^u` sends it back to the
original entry (`exists_purifiedCoordinates`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open SymPlGH.GHStatement SymPlGH SymPlGH.Problem SymPlGH.Core
open scoped BigOperators

/-- Lemma 18.4: every nonzero entry of the purified edge lies in the group
of roots of unity times products of prime powers, and the multiplicative map
`J` back to the free generators sends it to the corresponding original
entry. One map serves all entries. The map `γ` giving `g^u` sends no
nontrivial exponent vector to a root of unity: the generators `g` are a basis
of a free complement of the torsion of the entry group. -/
theorem exists_purifiedCoordinates_of_ne_free {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ),
      (∀ u, IsOfFinOrder (γ u) → u = 1) ∧ ∀ i j,
      P.interaction.table i j ≠ 0 →
      (IsPurified (finiteRationalPrimeCharacter J) (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) ∧
      transport (finiteRationalPrimeCharacter J) γ (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) =
        P.field.complexEmbedding (P.interaction.table i j)) := by
  classical
  obtain ⟨ι', J, hι, hJ, prime, hprime, power, split, hcharacter⟩ := hpure
  have hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure :=
    ⟨ι', J, hι, hJ, prime, hprime, power, split, hcharacter⟩
  let : Fintype ι' := hι
  let : Fintype J := hJ
  let (i : ι') : NeZero (prime i ^ power i) := ⟨pow_ne_zero _ (hprime i).ne_zero⟩
  let T := (i : ι') → Multiplicative (ZMod (prime i ^ power i))
  let σ := P.field.complexEmbedding
  let toK : ghBinaryValueGroup P →* P.field.Kˣ := Subgroup.subtype _
  let γ : (J → Multiplicative ℤ) →* ℂˣ :=
    ((Units.map (σ : P.field.K →* ℂ)).comp toK).comp
      (split.symm.toMonoidHom.comp (MonoidHom.inl _ T))
  refine ⟨J, hJ, γ, fun u hu => ?_, fun i j hne => ?_⟩
  · have injK : Function.Injective (Units.map (σ : P.field.K →* ℂ)) :=
      Units.map_injective σ.injective
    have h1 : IsOfFinOrder ((split.symm.toMonoidHom.comp (MonoidHom.inl _ T)) u) :=
      ((injK.comp (Subgroup.subtype_injective _)).isOfFinOrder_iff (f :=
        (Units.map (σ : P.field.K →* ℂ)).comp toK)).mp hu
    have h2 : IsOfFinOrder ((u, 1) : (J → Multiplicative ℤ) × T) :=
      (split.symm.injective.isOfFinOrder_iff (f := split.symm.toMonoidHom)).mp h1
    have h3 : IsOfFinOrder u := h2.fst
    funext j
    have h4 : IsOfFinOrder (u j) := (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ)
      j).isOfFinOrder h3
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h4
    have h5 : (n : ℤ) * Multiplicative.toAdd (u j) = 0 := by
      have := congrArg Multiplicative.toAdd hpow
      simpa [toAdd_pow] using this
    have h6 : Multiplicative.toAdd (u j) = 0 :=
      (mul_eq_zero.mp h5).resolve_left (by exact_mod_cast hn.ne')
    exact Multiplicative.toAdd.injective (by simpa using h6)
  let g := ghBinaryEntryOrOne P (i, j)
  let t : ghBinaryValueGroup P := split.symm (1, (split g).2)
  let exponent := (split g).1
  let phase : P.field.K := t.val.val
  have ht : IsOfFinOrder t :=
    split.symm.toMonoidHom.isOfFinOrder (IsOfFinOrder.prod_mk IsOfFinOrder.one
      (isOfFinOrder_of_finite ((split g).2 : T)))
  have hphase : IsOfFinOrder (σ phase) :=
    (Units.coeHom ℂ).isOfFinOrder ((Units.map (σ : P.field.K →* ℂ)).isOfFinOrder
      ((Subgroup.subtype (ghBinaryValueGroup P)).isOfFinOrder ht))
  have hfactor : (primePurifiedExactInteraction P pure).table i j =
      phase * (((finiteRationalPrimeCharacter J exponent : ℚˣ) : ℚ) : P.field.K) := by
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
  let gK : P.field.K := (split.symm (exponent, 1) : ghBinaryValueGroup P).val.val
  have horig : P.interaction.table i j = phase * gK := by
    have hval : (g.val.val : P.field.K) = P.interaction.table i j :=
      ghBinaryEntryOrOne_val_of_ne P (i, j) hne
    have hsplit : g = split.symm (exponent, 1) * t := by
      apply split.injective
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      simp [exponent]
    rw [← hval, hsplit]
    simp only [Subgroup.coe_mul, Units.val_mul, phase, t, gK]
    exact mul_comm _ _
  have hB : σ ((primePurifiedExactPresentation P pure).interaction.table i j) =
      σ phase * (((finiteRationalPrimeCharacter J exponent : ℚˣ) : ℚ) : ℂ) := by
    change σ ((primePurifiedExactInteraction P pure).table i j) = _
    rw [hfactor, map_mul, map_ratCast]
  refine ⟨⟨σ phase, hphase, exponent, hB⟩, ?_⟩
  rw [hB, transport_eq (finiteRationalPrimeCharacter_injective J)
    (finiteRationalPrimeCharacter_pos J) hphase, horig, map_mul]
  rfl

/-- Lemma 18.4: every nonzero entry of the purified edge lies in the group
of roots of unity times products of prime powers, and the multiplicative map
`J` back to the free generators sends it to the corresponding original
entry. One map serves all entries. -/
theorem exists_purifiedCoordinates_of_ne {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ), ∀ i j,
      P.interaction.table i j ≠ 0 →
      (IsPurified (finiteRationalPrimeCharacter J) (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) ∧
      transport (finiteRationalPrimeCharacter J) γ (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) =
        P.field.complexEmbedding (P.interaction.table i j)) := by
  obtain ⟨J, hJ, γ, -, h⟩ := exists_purifiedCoordinates_of_ne_free P pure hpure
  exact ⟨J, hJ, γ, h⟩

/-- Lemma 18.4 in coordinates: every nonzero entry of the purified edge is
`ζ p^u` and the original entry is `ζ g^u`, with one root of unity `ζ` and one
exponent vector `u` for both; the map `u ↦ g^u` is injective and sends no
nontrivial exponent vector to a root of unity. -/
theorem exists_purifiedCoordinates_of_ne_coords {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ), Function.Injective γ ∧
      (∀ u, IsOfFinOrder (γ u) → u = 1) ∧ ∀ i j, P.interaction.table i j ≠ 0 →
        ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ u : J → Multiplicative ℤ,
          P.field.complexEmbedding ((primePurifiedExactPresentation P pure).interaction.table i j) =
            ζ * (((finiteRationalPrimeCharacter J u : ℚˣ) : ℚ) : ℂ) ∧
          P.field.complexEmbedding (P.interaction.table i j) = ζ * ((γ u : ℂˣ) : ℂ) := by
  obtain ⟨J, hJ, γ, free, h⟩ := exists_purifiedCoordinates_of_ne_free P pure hpure
  refine ⟨J, hJ, γ, fun u v huv => ?_, free, fun i j hne => ?_⟩
  · have h1 : γ (u / v) = 1 := by rw [map_div, huv, div_self']
    have := free (u / v) (by rw [h1]; exact IsOfFinOrder.one)
    exact div_eq_one.mp this
  · obtain ⟨⟨ζ, hζ, u, hu⟩, ht⟩ := h i j hne
    refine ⟨ζ, hζ, u, hu, ?_⟩
    rw [← ht, hu, transport_eq (finiteRationalPrimeCharacter_injective J)
      (finiteRationalPrimeCharacter_pos J) hζ]

/-- Lemma 18.4 at a zero-free edge, with the free generators: every entry
of the purified edge lies in the group of `J`, `J` sends it to the original
entry, and `γ` sends no nontrivial exponent vector to a root of unity. -/
theorem exists_purifiedCoordinates_free {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ),
      (∀ u, IsOfFinOrder (γ u) → u = 1) ∧ ∀ i j,
      IsPurified (finiteRationalPrimeCharacter J) (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) ∧
      transport (finiteRationalPrimeCharacter J) γ (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) =
        P.field.complexEmbedding (P.interaction.table i j) := by
  obtain ⟨J, hJ, γ, free, h⟩ := exists_purifiedCoordinates_of_ne_free P pure hpure
  exact ⟨J, hJ, γ, free, fun i j => h i j (zeroFree i j)⟩

/-- Lemma 18.4 at a zero-free edge: every entry of the purified edge lies
in the group of `J`, and `J` sends it to the original entry. -/
theorem exists_purifiedCoordinates {q : ℕ} (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (γ : (J → Multiplicative ℤ) →* ℂˣ), ∀ i j,
      IsPurified (finiteRationalPrimeCharacter J) (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) ∧
      transport (finiteRationalPrimeCharacter J) γ (P.field.complexEmbedding
        ((primePurifiedExactPresentation P pure).interaction.table i j)) =
        P.field.complexEmbedding (P.interaction.table i j) := by
  obtain ⟨J, hJ, γ, h⟩ := exists_purifiedCoordinates_of_ne P pure hpure
  exact ⟨J, hJ, γ, fun i j => h i j (zeroFree i j)⟩

end SymPlGH.Paper.Formula
