module

public import SymPlGH.Problem.CaiChen.CaiChenIntrinsicBOEquivalence

/-!
# Torsion-separated characters for printed purifications

A legal printed purification is induced on occurring nonzero values
by a character of their generated multiplicative group. The character
fixes torsion and separates free coordinates by magnitude. This file
states those two algebraic properties without committing to one
generating-set presentation.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d : ℕ} {I : Type*}

/-- The two properties of a printed purification character used in
the Block Orthogonality comparison. -/
structure TorsionSeparatedCharacter
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K) where
  character : familyValueGroup P rowArity family →* ℂˣ
  preservesRoots : PreservesValueGroupRoots P
    (presentationComplexEmbedding P) rowArity family character
  normEq_finiteOrder : ∀ first second :
      familyValueGroup P rowArity family,
    ‖((character first : ℂˣ) : ℂ)‖ =
      ‖((character second : ℂˣ) : ℂ)‖ →
        IsOfFinOrder (first / second)

/-- Torsion separation and preservation force injectivity. A common
magnitude of two character values makes their quotient torsion; the
character agrees there with the injective coefficient embedding. -/
theorem TorsionSeparatedCharacter.injective
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : TorsionSeparatedCharacter P rowArity family) :
    Function.Injective data.character := by
  intro first second heq
  have hfinite : IsOfFinOrder (first / second) :=
    data.normEq_finiteOrder first second
      (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) heq)
  obtain ⟨order, horder, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp hfinite
  have hfieldPow :
      (((first / second : familyValueGroup P rowArity family)
        : P.Kˣ) : P.K) ^ order = 1 := by
    have h := congrArg
      (fun g : familyValueGroup P rowArity family =>
        ((g : P.Kˣ) : P.K)) hpow
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Subgroup.coe_one, Units.val_one] using h
  have hcharRatio : data.character (first / second) = 1 := by
    simp [map_div, heq]
  have hroot := data.preservesRoots (first / second)
    ⟨order, horder, hfieldPow⟩
  have hembed :
      presentationComplexEmbedding P
        (((first / second : familyValueGroup P rowArity family)
          : P.Kˣ) : P.K) = 1 := by
    rw [← hroot, hcharRatio]
    rfl
  have hvalue :
      (((first / second : familyValueGroup P rowArity family)
        : P.Kˣ) : P.K) = 1 := by
    exact (presentationComplexEmbedding P).injective
      (by simpa using hembed)
  have hgroup : first / second = 1 := by
    apply Subtype.ext
    apply Units.val_injective
    simpa using hvalue
  exact div_eq_one.mp hgroup

/-- For arbitrary nonzero products of occurring values, purified
magnitudes agree exactly when the source quotient is torsion. -/
theorem TorsionSeparatedCharacter.productNorm_eq_iff_rootRatio
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : TorsionSeparatedCharacter P rowArity family)
    (first second : List (FamilyFactor d rowArity))
    (hfirst : ∀ factor ∈ first,
      familyFactorValue P rowArity family factor ≠ 0)
    (hsecond : ∀ factor ∈ second,
      familyFactorValue P rowArity family factor ≠ 0) :
    ‖familyPurifiedProduct P (presentationComplexEmbedding P)
        rowArity family data.character first‖ =
      ‖familyPurifiedProduct P (presentationComplexEmbedding P)
        rowArity family data.character second‖ ↔
      ∃ order : ℕ, 0 < order ∧
        (familySourceProduct P rowArity family first /
          familySourceProduct P rowArity family second) ^ order = 1 := by
  let ga := familyGroupProduct P rowArity family first
  let gb := familyGroupProduct P rowArity family second
  have hpfirst := familyPurifiedProduct_eq_groupProduct
    P (presentationComplexEmbedding P) rowArity family
      data.character first hfirst
  have hpsecond := familyPurifiedProduct_eq_groupProduct
    P (presentationComplexEmbedding P) rowArity family
      data.character second hsecond
  have hsfirst := familySourceProduct_eq_groupProduct
    P rowArity family first hfirst
  have hssecond := familySourceProduct_eq_groupProduct
    P rowArity family second hsecond
  rw [hpfirst, hpsecond, hsfirst, hssecond]
  constructor
  · intro hnorm
    have hfinite := data.normEq_finiteOrder ga gb hnorm
    obtain ⟨order, horder, hpow⟩ :=
      isOfFinOrder_iff_pow_eq_one.mp hfinite
    refine ⟨order, horder, ?_⟩
    have hvalue := congrArg
      (fun g : familyValueGroup P rowArity family =>
        ((g : P.Kˣ) : P.K)) hpow
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Subgroup.coe_one, Units.val_one,
      Subgroup.coe_div, Units.val_div_eq_div_val] using hvalue
  · rintro ⟨order, horder, hpow⟩
    apply Core.character_norm_eq_of_ratio_finiteOrder
      data.character ga gb
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨order, horder, ?_⟩
    apply Subtype.ext
    apply Units.val_injective
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Subgroup.coe_one, Units.val_one,
      Subgroup.coe_div, Units.val_div_eq_div_val] using hpow

/-- The same character preserves and reflects equality of arbitrary
products, including products with zero factors. -/
theorem TorsionSeparatedCharacter.allProducts_eq_iff
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : TorsionSeparatedCharacter P rowArity family)
    (first second : List (FamilyFactor d rowArity)) :
    familySourceProduct P rowArity family first =
        familySourceProduct P rowArity family second ↔
      familyPurifiedProduct P (presentationComplexEmbedding P)
          rowArity family data.character first =
        familyPurifiedProduct P (presentationComplexEmbedding P)
          rowArity family data.character second := by
  have hzeroFirst := familySourceProduct_eq_zero_iff_purifiedProduct_eq_zero
    P (presentationComplexEmbedding P) rowArity family
      data.character first
  have hzeroSecond := familySourceProduct_eq_zero_iff_purifiedProduct_eq_zero
    P (presentationComplexEmbedding P) rowArity family
      data.character second
  by_cases hsfirst : familySourceProduct P rowArity family first = 0
  · by_cases hssecond : familySourceProduct P rowArity family second = 0
    · have hpfirst := hzeroFirst.mp hsfirst
      have hpsecond := hzeroSecond.mp hssecond
      exact ⟨fun _ => hpfirst.trans hpsecond.symm,
        fun _ => hsfirst.trans hssecond.symm⟩
    · have hpfirst := hzeroFirst.mp hsfirst
      have hpsecond : familyPurifiedProduct P
          (presentationComplexEmbedding P) rowArity family
          data.character second ≠ 0 :=
        fun h => hssecond (hzeroSecond.mpr h)
      constructor
      · intro h
        exact False.elim (hssecond (h.symm.trans hsfirst))
      · intro h
        exact False.elim (hpsecond (h.symm.trans hpfirst))
  · by_cases hssecond : familySourceProduct P rowArity family second = 0
    · have hpsecond := hzeroSecond.mp hssecond
      have hpfirst : familyPurifiedProduct P
          (presentationComplexEmbedding P) rowArity family
          data.character first ≠ 0 :=
        fun h => hsfirst (hzeroFirst.mpr h)
      constructor
      · intro h
        exact False.elim (hsfirst (h.trans hssecond))
      · intro h
        exact False.elim (hpfirst (h.trans hpsecond))
    · have hfirst : ∀ factor ∈ first,
          familyFactorValue P rowArity family factor ≠ 0 := by
        intro factor hmem hvalue
        apply hsfirst
        apply List.prod_eq_zero_iff.mpr
        rw [← hvalue]
        exact List.mem_map.mpr ⟨factor, hmem, rfl⟩
      have hsecond : ∀ factor ∈ second,
          familyFactorValue P rowArity family factor ≠ 0 := by
        intro factor hmem hvalue
        apply hssecond
        apply List.prod_eq_zero_iff.mpr
        rw [← hvalue]
        exact List.mem_map.mpr ⟨factor, hmem, rfl⟩
      exact familyProduct_eq_iff_purifiedProduct_eq
        P (presentationComplexEmbedding P) rowArity family
          data.character (data.injective P rowArity family)
          first second hfirst hsecond

/-- Each component of a torsion-separated character satisfies the
intrinsic purification tests, independently of the chosen value-group
generators or free-coordinate basis. -/
theorem TorsionSeparatedCharacter.component_tableTests
    (P : Statement.Presentation d)
    (rowArity : I → ℕ)
    (family : (i : I) →
      (Fin (rowArity i + 1) → Fin d) → P.K)
    (data : TorsionSeparatedCharacter P rowArity family)
    (index : I) :
    PrimePurificationTableTests P (rowArity index)
      (family index)
      (purificationOfValueGroup P (presentationComplexEmbedding P)
        rowArity family data.character) := by
  let pure := purificationOfValueGroup P
    (presentationComplexEmbedding P) rowArity family
      data.character
  have hcompatible := rootCompatibleFamily_of_valueGroup
    P (presentationComplexEmbedding P) rowArity family
      data.character data.preservesRoots
  refine {
    zero_iff := ?_
    norm_eq_iff_rootRatio := ?_
    crossNorm_eq_iff_rootRatio := ?_
    minor_eq_iff := ?_
    root_covariance := ?_
  }
  · intro assignment
    constructor
    · intro hz
      by_contra hvalue
      exact (hcompatible.2.1 index assignment hvalue) hz
    · intro hz
      simp [hz, hcompatible.1]
  · intro first second hfirst hsecond
    let a : FamilyFactor d rowArity := ⟨index, first⟩
    let b : FamilyFactor d rowArity := ⟨index, second⟩
    have h := data.productNorm_eq_iff_rootRatio
      P rowArity family [a] [b]
      (by
        intro factor hfactor
        simp at hfactor
        subst factor
        simpa [a, familyFactorValue] using hfirst)
      (by
        intro factor hfactor
        simp at hfactor
        subst factor
        simpa [b, familyFactorValue] using hsecond)
    simpa [pure, familySourceProduct,
      familyPurifiedProduct, familyFactorValue,
      a, b] using h
  · intro left right first second
      hleftFirst hrightSecond hleftSecond hrightFirst
    let a : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left first⟩
    let b : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right second⟩
    let c : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left second⟩
    let e : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right first⟩
    have h := data.productNorm_eq_iff_rootRatio
      P rowArity family [a, b] [c, e]
      (by
        intro factor hfactor
        simp at hfactor
        rcases hfactor with rfl | rfl
        · exact hleftFirst
        · exact hrightSecond)
      (by
        intro factor hfactor
        simp at hfactor
        rcases hfactor with rfl | rfl
        · exact hleftSecond
        · exact hrightFirst)
    simpa [pure, familySourceProduct,
      familyPurifiedProduct, familyFactorValue,
      a, b, c, e, norm_mul] using h
  · intro left right first second
    let a : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left first⟩
    let b : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right second⟩
    let c : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc left second⟩
    let e : FamilyFactor d rowArity :=
      ⟨index, Fin.snoc right first⟩
    have h := data.allProducts_eq_iff
      P rowArity family [a, b] [c, e]
    simpa [pure, familySourceProduct,
      familyPurifiedProduct, familyFactorValue,
      a, b, c, e] using h
  · intro first second hfirst hsecond hroot
    exact hcompatible.2.2 index index first second
      hfirst hsecond hroot

end SymPlGH.Problem
