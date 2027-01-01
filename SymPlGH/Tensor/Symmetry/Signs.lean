module

public import SymPlGH.Tensor.Symmetry.Pairs
public import SymPlGH.Literature.CompactOpeningOrthogonalSum

/-!
# The sign of a simple object

See Theorem 13.32. For a scalar-simple `X` with conjugate cups, the space of cups
`𝟙 ⟶ X ⊗ X̄` is spanned by `s` (`ConjugatePair.cup_eq_smul`; by bending, each space of cups is a space of
endomorphisms, hence a line), so `c_{X̄,X} r = ε s` for a scalar `ε`.
This scalar is real and nonzero (`ConjugatePair.exists_sign`): the reversed pair
`(c s, c r)` is again a pair, its cups are `ε s` and `ε⁻¹ r`, and its snake forces
`ε = ε̄` (the text normalizes `‖r‖ = ‖s‖`, which makes `|ε| = 1`; the sign is all that is
used).

The trace `t_X(𝟙) = ε ‖s‖²` therefore is a nonzero real number with the sign of `ε`;
it does not depend on the pair (`ConjugatePair.trace_eq`) and it is the same for any two
scalar-simple objects joined by a nonzero arrow (`twist_eq_of_ne_zero`, from
`t_X(vu) = t_Y(uv)`). `IsMinus X` says that it is negative.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The complex value of an endomorphism of a scalar-simple unit. -/
def scal (unit : ScalarSimple (𝟙_ C)) (a : 𝟙_ C ⟶ 𝟙_ C) : ℂ := (unit.scalar a).choose

/-- When the unit object is scalar simple, every scalar endomorphism of the unit is its scalar
    value times the identity. -/
theorem scal_spec (unit : ScalarSimple (𝟙_ C)) (a : 𝟙_ C ⟶ 𝟙_ C) :
    a = scal unit a • 𝟙 (𝟙_ C) := (unit.scalar a).choose_spec

namespace ConjugatePair

variable {X Z : C}

/-- Bending outputs: `g ↦ s (g 1_X̄)`. -/
theorem unbend_eq (P : ConjugatePair d X) (g : X ⟶ Z) :
    P.s ≫ g ▷ P.dual =
      (@tensorRightHomEquiv C _ _ (𝟙_ C) X P.dual Z P.exactPairing) ((λ_ X).hom ≫ g) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight]
  change _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ P.s ≫ _ ≫ _
  monoidal

/-- Bending is injective. -/
theorem unbend_injective (P : ConjugatePair d X) {g h : X ⟶ Z}
    (e : P.s ≫ g ▷ P.dual = P.s ≫ h ▷ P.dual) : g = h := by
  rw [unbend_eq, unbend_eq] at e
  have := (Equiv.injective _) e
  simpa using this

/-- Bending is onto. -/
theorem exists_unbend (P : ConjugatePair d X) (t : 𝟙_ C ⟶ Z ⊗ P.dual) :
    ∃ g : X ⟶ Z, P.s ≫ g ▷ P.dual = t := by
  let e := @tensorRightHomEquiv C _ _ (𝟙_ C) X P.dual Z P.exactPairing
  refine ⟨(λ_ X).inv ≫ e.symm t, ?_⟩
  rw [unbend_eq, Iso.hom_inv_id_assoc]
  exact e.apply_symm_apply t

/-- On a scalar-simple object the cups `𝟙 ⟶ X ⊗ X̄` are the multiples of `s`. -/
theorem cup_eq_smul (P : ConjugatePair d X) (hX : ScalarSimple X) (t : 𝟙_ C ⟶ X ⊗ P.dual) :
    ∃ c : ℂ, t = c • P.s := by
  obtain ⟨g, rfl⟩ := exists_unbend P t
  obtain ⟨c, rfl⟩ := hX.scalar g
  exact ⟨c, by rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, id_whiskerRight,
    Category.comp_id]⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The snake on `X` is not zero on a nonzero object. -/
theorem zag_ne_zero (hX : 𝟙 X ≠ 0) :
    (λ_ X).hom ≫ (ρ_ X).inv ≠ 0 := by
  intro h
  apply hX
  have : (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom = 𝟙 X := by simp
  rw [← this, h]; simp

/-- For a nonzero object the `r` morphism of a conjugate pair is nonzero. -/
theorem r_ne_zero (P : ConjugatePair d X) (hX : 𝟙 X ≠ 0) : P.r ≠ 0 := by
  intro h
  apply zag_ne_zero hX
  rw [← P.zag, h, map_zero, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero,
    Limits.comp_zero]

variable [SymmetricCategory C]

/-- **The sign** (Theorem 13.32): on a scalar-simple object, `c_{X̄,X} r = ε s` with `ε` real
and nonzero. -/
theorem exists_sign (unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv)
    (P : ConjugatePair d X) (hX : ScalarSimple X) :
    ∃ ε : ℝ, ε ≠ 0 ∧ P.r ≫ (β_ P.dual X).hom = (ε : ℂ) • P.s := by
  obtain ⟨c, hc⟩ := P.cup_eq_smul hX (P.r ≫ (β_ P.dual X).hom)
  have c0 : c ≠ 0 := by
    intro z
    rw [z, zero_smul] at hc
    have : P.r = 0 := by
      have := congrArg (· ≫ (β_ X P.dual).hom) hc
      simpa using this
    exact P.r_ne_zero hX.id_ne_zero this
  -- the reversed pair has cups `c s` and `c⁻¹ r`
  have hr : P.s ≫ (β_ X P.dual).hom = c⁻¹ • P.r := by
    have := congrArg (· ≫ (β_ X P.dual).hom) hc
    simp only [Category.assoc, SymmetricCategory.symmetry, Category.comp_id, Linear.smul_comp]
      at this
    rw [this, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have zag := (P.reversed unitary).zag
  change (P.r ≫ (β_ P.dual X).hom) ▷ X ≫ (α_ _ _ _).hom ≫
    X ◁ d.adjoint (P.s ≫ (β_ X P.dual).hom) = _ at zag
  rw [hc, hr, map_smulₛₗ, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, P.zag] at zag
  have real : c * (starRingEnd ℂ) c⁻¹ = 1 := by
    by_contra ne
    apply zag_ne_zero hX.id_ne_zero
    have : (c * (starRingEnd ℂ) c⁻¹ - 1) • ((λ_ X).hom ≫ (ρ_ X).inv) = 0 := by
      rw [sub_smul, zag, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
  have conj : (starRingEnd ℂ) c = c := by
    rw [map_inv₀] at real
    have : (starRingEnd ℂ) c ≠ 0 := by simpa using c0
    field_simp at real
    exact real.symm
  refine ⟨c.re, fun z => c0 ?_, ?_⟩
  · apply Complex.ext
    · simpa using z
    · have := Complex.conj_eq_iff_im.mp conj; simpa using this
  · rw [hc]
    congr 1
    exact (Complex.conj_eq_iff_re.mp conj).symm

end ConjugatePair

end SymPlGH.Tensor.Symmetry
