module

public import SymPlGH.Problem.Nonplanar.NonplanarValueGroupStructure

/-!
# Prime-coordinate purification of a finite family

For a finite family, the generated value group has a finite-rank free
part. Choose a group splitting, send each free coordinate to a distinct
rational prime, and retain the embedded torsion component. This gives
an actual common purification map and the family-wide row and modulus
conclusions under the square-arity finite-frame condition.

The map is noncomputable and is not an encoded polynomial-time
reduction. Distinct prime magnitudes separate all free-coordinate
vectors; using this map in encoded interpolation reductions is a
further obligation.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ} {I : Type*}

/-- The common map induced by a splitting of the finitely generated
value group and distinct rational primes on its free coordinates. -/
def IsPrimeGroupPurification
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ) : Prop :=
  ∃ (ι j : Type) (_ : Fintype ι) (_ : Fintype j)
    (prime : ι → ℕ) (_ : ∀ i, Nat.Prime (prime i))
    (exponent : ι → ℕ)
    (split : familyValueGroup P rowArity family ≃*
      (j → Multiplicative ℤ) ×
        ((i : ι) → Multiplicative (ZMod (prime i ^ exponent i)))),
    pure = purificationOfValueGroup P embedding rowArity family
      (Core.splitPrimeCharacter j split
        (embeddedValueGroupCharacter P embedding rowArity family))

/-- Every finite family admits a common prime-coordinate
purification. -/
theorem exists_primeGroupPurification
    [Finite I]
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K) :
    ∃ pure : P.K → ℂ,
      IsPrimeGroupPurification P embedding rowArity family pure := by
  obtain ⟨ι, j, hι, hj, prime, hprime, exponent, split, _⟩ :=
    familyValueGroup_exists_primeCharacter
      P embedding rowArity family
  refine ⟨purificationOfValueGroup P embedding rowArity family
      (Core.splitPrimeCharacter j split
        (embeddedValueGroupCharacter P embedding rowArity family)), ?_⟩
  exact ⟨ι, j, hι, hj, prime, hprime, exponent, split, rfl⟩

/-- The prime-coordinate purification of a finite family is compatible with roots of unity. -/
theorem primeGroupPurification_rootCompatible
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification
      P embedding rowArity family pure) :
    IsRootCompatibleFamilyPurification
      P embedding rowArity family pure := by
  obtain ⟨ι, j, hι, hj, prime, hprime, exponent, split, rfl⟩ := hpure
  letI : Fintype ι := hι
  letI : Fintype j := hj
  exact rootCompatibleFamily_of_valueGroup
    P embedding rowArity family _
      (splitPrimeValueGroupCharacter_preservesRoots
        P embedding rowArity family j _ split)

/-- Two occurring nonzero values have equal purified magnitude exactly
when their source-field ratio is a root of unity. The forward direction
uses distinct-prime valuation separation; the reverse direction uses
preservation of embedded roots. -/
theorem primeGroupPurification_norm_eq_iff_rootRatio
    (P : Statement.Presentation d)
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (hpure : IsPrimeGroupPurification
      P embedding rowArity family pure)
    (i j : I)
    (first : Fin (rowArity i + 1) → Fin d)
    (second : Fin (rowArity j + 1) → Fin d)
    (hfirst : family i first ≠ 0)
    (hsecond : family j second ≠ 0) :
    ‖pure (family i first)‖ = ‖pure (family j second)‖ ↔
      ∃ k : ℕ, 0 < k ∧
        (family i first / family j second) ^ k = 1 := by
  constructor
  · intro heq
    obtain ⟨ι, free, hι, hfree, prime, hprime,
      exponent, split, rfl⟩ := hpure
    letI : Fintype ι := hι
    letI : Fintype free := hfree
    letI (k : ι) : NeZero (prime k ^ exponent k) :=
      ⟨pow_ne_zero _ (hprime k).ne_zero⟩
    let a := family i first
    let b := family j second
    let ua : P.Kˣ := Units.mk0 a hfirst
    let ub : P.Kˣ := Units.mk0 b hsecond
    have haMem : ua ∈ familyValueGroup P rowArity family :=
      familyValue_mem_group P rowArity family i first hfirst
    have hbMem : ub ∈ familyValueGroup P rowArity family :=
      familyValue_mem_group P rowArity family j second hsecond
    let ga : familyValueGroup P rowArity family := ⟨ua, haMem⟩
    let gb : familyValueGroup P rowArity family := ⟨ub, hbMem⟩
    let character := Core.splitPrimeCharacter free split
      (embeddedValueGroupCharacter P embedding rowArity family)
    have haPure :
        purificationOfValueGroup P embedding rowArity family
          character a = ((character ga : ℂˣ) : ℂ) :=
      purificationOfValueGroup_family_nonzero
        P embedding rowArity family character i first hfirst
    have hbPure :
        purificationOfValueGroup P embedding rowArity family
          character b = ((character gb : ℂˣ) : ℂ) :=
      purificationOfValueGroup_family_nonzero
        P embedding rowArity family character j second hsecond
    have heqChar :
        ‖((character ga : ℂˣ) : ℂ)‖ =
          ‖((character gb : ℂˣ) : ℂ)‖ := by
      change ‖purificationOfValueGroup P embedding rowArity
          family character a‖ =
        ‖purificationOfValueGroup P embedding rowArity
          family character b‖ at heq
      rwa [haPure, hbPure] at heq
    have hfiniteRatio : IsOfFinOrder (ga / gb) :=
      Core.splitPrimeCharacter_ratio_finiteOrder_of_norm_eq
        free split
          (embeddedValueGroupCharacter P embedding rowArity family)
            ga gb heqChar
    obtain ⟨k, hk, hpow⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp hfiniteRatio
    refine ⟨k, hk, ?_⟩
    have hratioValue : (((ga / gb : familyValueGroup
        P rowArity family) : P.Kˣ) : P.K) = a / b := by
      simp [ga, gb, ua, ub, a, b]
    have hfield := congrArg
      (fun g : familyValueGroup P rowArity family =>
        ((g : P.Kˣ) : P.K)) hpow
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Subgroup.coe_one, Units.val_one, hratioValue]
        using hfield
  · intro hroot
    have hcompatible := primeGroupPurification_rootCompatible
      P embedding rowArity family pure hpure
    have hratio := hcompatible.2.2 i j first second
      hfirst hsecond hroot
    rw [hratio, norm_mul]
    obtain ⟨k, hk, hpow⟩ := hroot
    have hcomplexPower :
        (embedding (family i first / family j second)) ^ k = 1 := by
      simpa only [map_pow, map_one] using congrArg embedding hpow
    rw [Complex.norm_eq_one_of_pow_eq_one hcomplexPower hk.ne', mul_one]

/-- Every member of a finite-frame family has the proportional-or-
block-orthogonal row alternative after a common prime-coordinate
purification. This theorem has no purification-existence hypothesis. -/
theorem exists_primePurifiedRows
    [Finite I]
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (embedding : P.K →+* ℂ)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (hactual : ∀ i,
      NonplanarRealizable L (rowArity i + 1) (family i)) :
    ∃ pure : P.K → ℂ,
      IsPrimeGroupPurification P embedding rowArity family pure ∧
      ∀ i (x y : Fin (rowArity i) → Fin d),
        ((∃ scalar : ℂ, scalar ≠ 0 ∧
          ∀ colour : Fin d,
            pure (family i (Fin.snoc x colour)) =
              scalar * pure (family i (Fin.snoc y colour))) ∨
          ComplexBlockOrthogonal
            (fun colour => pure (family i (Fin.snoc x colour)))
            (fun colour => pure (family i (Fin.snoc y colour)))) ∧
        ((∀ colour : Fin d,
          ‖pure (family i (Fin.snoc x colour))‖ =
            ‖pure (family i (Fin.snoc y colour))‖) ∨
          Disjoint (nonplanarRowSupport (family i) x)
            (nonplanarRowSupport (family i) y)) := by
  obtain ⟨pure, hpure⟩ := exists_primeGroupPurification
    P embedding rowArity family
  refine ⟨pure, hpure, ?_⟩
  intro i x y
  have hcompatible := primeGroupPurification_rootCompatible
    P embedding rowArity family pure hpure
  exact ⟨compatibleFamilyPurification_rows
      P L hfinite embedding rowArity family hactual pure
        hcompatible i x y,
    compatibleFamilyPurification_rowModuli
      P L hfinite embedding rowArity family hactual pure
        hcompatible i x y⟩

end SymPlGH.Problem
