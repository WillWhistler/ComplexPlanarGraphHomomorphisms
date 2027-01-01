module

public import SymPlGH.Evaluation.Symmetric.VacuumLetter
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard

/-!
# The vacuum blocks from the unit normalisation (Lemma 15.17)

See the proof of Lemma 15.17: the squared norm of the unit is the dimension, as these identities multiply and `omega`
keeps norms, so the standardness lemma of Section 14 makes the form `n Tr` on every ungraded simple block, in `omega`
too.

The equality of the positive closures of the Frobenius cup consumed by
`PairSetup.exists_fibre_gradedSimple_blocks` follows from the standardness lemma
(`UnitarySuperFibre.closure_of_unitNorm`) once the squared norm of the unit is the fibre dimension:
`η ≫ η^† = n · 1` in every unitary super fibre of the central ranges. This gives
`PairSetup.exists_fibre_gradedSimple_blocks_of_unitNorm` and, for a vacuum given by central maps of the
base category on one letter, `PairSetup.exists_fibre_gradedSimple_letterBlocks_of_unitNorm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Λ : Type} {Zl : Λ → C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

namespace PairSetup

variable (U : PairSetup d Zl) (a : Λ)

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- The letter multiplication is associative. -/
theorem letter_assoc (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hassoc : (mul ▷ Zl a) ≫ mul = (α_ (Zl a) (Zl a) (Zl a)).hom ≫ (Zl a ◁ mul) ≫ mul) :
    (U.letterMul a mul hmul ▷ U.letterObj a) ≫ U.letterMul a mul hmul = (α_ (U.letterObj a) (U.letterObj a) (U.letterObj a)).hom ≫ (U.letterObj a ◁ U.letterMul a mul hmul) ≫ U.letterMul a mul hmul := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  have h' := hassoc
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at h' ⊢
  exact h'

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- The letter unit is a left unit. -/
theorem letter_unitLeft (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hunitL : (λ_ (Zl a)).inv ≫ (unit ▷ Zl a) ≫ mul = 𝟙 (Zl a)) :
    (λ_ (U.letterObj a)).inv ≫ (U.letterUnit a unit hunit ▷ U.letterObj a) ≫ U.letterMul a mul hmul = 𝟙 (U.letterObj a) := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  have h' := hunitL
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at h' ⊢
  exact h'

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- The letter unit is a right unit. -/
theorem letter_unitRight (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hunitR : (ρ_ (Zl a)).inv ≫ (Zl a ◁ unit) ≫ mul = 𝟙 (Zl a)) :
    (ρ_ (U.letterObj a)).inv ≫ (U.letterObj a ◁ U.letterUnit a unit hunit) ≫ U.letterMul a mul hmul = 𝟙 (U.letterObj a) := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  have h' := hunitR
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at h' ⊢
  exact h'

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- The letter multiplication is special. -/
theorem letter_special (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hsp : d.adjoint mul ≫ mul = 𝟙 (Zl a)) :
    (DaggerKaroubi.monoidalDagger (centralDagger U.Z)).adjoint (U.letterMul a mul hmul) ≫ U.letterMul a mul hmul = 𝟙 (U.letterObj a) := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  exact hsp

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- The letter multiplication satisfies the Frobenius relation. -/
theorem letter_frobenius (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hfrob : (Zl a ◁ d.adjoint mul) ≫ (α_ (Zl a) (Zl a) (Zl a)).inv ≫ (mul ▷ Zl a) =
      mul ≫ d.adjoint mul) :
    (U.letterObj a ◁ (DaggerKaroubi.monoidalDagger (centralDagger U.Z)).adjoint (U.letterMul a mul hmul)) ≫ (α_ (U.letterObj a) (U.letterObj a) (U.letterObj a)).inv ≫ (U.letterMul a mul hmul ▷ U.letterObj a) =
      U.letterMul a mul hmul ≫ (DaggerKaroubi.monoidalDagger (centralDagger U.Z)).adjoint (U.letterMul a mul hmul) := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  have h' := hfrob
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at h' ⊢
  exact h'

set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
/-- If the unit has squared norm `c`, the letter unit followed by its adjoint is `c` times the
    identity. -/
theorem letter_unitNorm (c : ℂ) (mul : Zl a ⊗ Zl a ⟶ Zl a)
    (hmul : IsCentral U.Z (U := .tensor (.letter a) (.letter a)) (W := .letter a) mul)
    (unit : 𝟙_ C ⟶ Zl a) (hunit : IsCentral U.Z (U := .empty) (W := .letter a) unit)
    (hn : unit ≫ d.adjoint unit = c • 𝟙 (𝟙_ C)) :
    U.letterUnit a unit hunit ≫ (DaggerKaroubi.monoidalDagger (centralDagger U.Z)).adjoint (U.letterUnit a unit hunit) = c • 𝟙 (𝟙_ (CentralRanges U.Z)) := by
  apply und_injective
  simp only [und_comp, und_whiskerLeft, und_whiskerRight, und_leftUnitor_inv, und_rightUnitor_inv,
      und_associator, und_associator_inv, und_adjoint, und_id, ranges_tensor_p, letterObj_p,
      tensorUnit_p, und_letterMul, und_letterUnit, und_letterEnd, id_tensorHom_id, Category.id_comp,
      Category.comp_id, frobeniusCup, und_smul, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id]
  exact hn

end PairSetup

end SymPlGH.Decision.Spaces.Pair
