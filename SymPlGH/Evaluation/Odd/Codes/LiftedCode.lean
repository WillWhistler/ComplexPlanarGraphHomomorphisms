module

public import SymPlGH.Evaluation.Odd.Detectors.Symmetric

/-!
# Lifted codes over one old slot and their multiplicity reading (Lemma 15.17)

Section 15: the bundle of a lifted maximal code is an even
braided-commutative special dagger Frobenius algebra with the symmetry of the bundles; the old slot maps into
it by the relative unit, a unital algebra map, onto in coordinate copies with `s` points over each old
point; the crossings are natural for their flattened algebra products, units and adjoints.

* `LiftedCodeFamily N σ`: codes on members of the symmetric neutral family `N` (with its letters),
  on the opened category, with actual structure maps, crossings natural for the products and units
  of the passing code, braided commutative for their self-crossings, satisfying the braid
  relations, with passages through the letters natural for the products and units, and a relative
  unit of squared norm `s` (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {Λ : Type} {letter : Λ → C}

/-- **Lifted codes on the symmetric neutral family** (Lemma 15.17), on the opened category. -/
structure LiftedCodeFamily (N : SymmetricNeutralFamily act letter) (σ : Type) where
  /-- The member of the family carrying the code `s`. -/
  mem : σ → N.ι
  mul : ∀ s, N.obj (mem s) ⊗ N.obj (mem s) ⟶ N.obj (mem s)
  unit : ∀ s, 𝟙_ C ⟶ N.obj (mem s)
  mul_assoc : ∀ s, (mul s ▷ _) ≫ mul s = (α_ _ _ _).hom ≫ (_ ◁ mul s) ≫ mul s
  unit_mul : ∀ s, (λ_ _).inv ≫ (unit s ▷ _) ≫ mul s = 𝟙 (N.obj (mem s))
  mul_unit : ∀ s, (ρ_ _).inv ≫ (_ ◁ unit s) ≫ mul s = 𝟙 (N.obj (mem s))
  special : ∀ s, d.adjoint (mul s) ≫ mul s = 𝟙 (N.obj (mem s))
  frobenius : ∀ s, (_ ◁ d.adjoint (mul s)) ≫ (α_ _ _ _).inv ≫ (mul s ▷ _) = mul s ≫ d.adjoint (mul s)
  mul_actual : ∀ s, mul s ∈ act.actual
  unit_actual : ∀ s, unit s ∈ act.actual
  /-- Braided commutativity for the self-crossing. -/
  comm : ∀ s, (N.cross (mem s) (mem s)).map ≫ mul s = mul s
  /-- The crossing of `s` through `t` is natural for the product and the unit of `s`. -/
  cross_mul : ∀ s t, (mul s ▷ _) ≫ (N.cross (mem s) (mem t)).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.cross (mem s) (mem t)).map) ≫ (α_ _ _ _).inv ≫
      ((N.cross (mem s) (mem t)).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul s)
  cross_unit : ∀ s t, (λ_ _).inv ≫ (unit s ▷ _) ≫ (N.cross (mem s) (mem t)).map =
    (ρ_ _).inv ≫ (_ ◁ unit s)
  /-- The braid relation of three crossings. -/
  braid : ∀ s t u, ((N.cross (mem s) (mem t)).map ▷ _) ≫ (α_ _ _ _).hom ≫
      (_ ◁ (N.cross (mem s) (mem u)).map) ≫ (α_ _ _ _).inv ≫ ((N.cross (mem t) (mem u)).map ▷ _) ≫
      (α_ _ _ _).hom =
    (α_ _ _ _).hom ≫ (_ ◁ (N.cross (mem t) (mem u)).map) ≫ (α_ _ _ _).inv ≫
      ((N.cross (mem s) (mem u)).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ (N.cross (mem s) (mem t)).map)
  /-- The self-crossing fixes the coproduct. -/
  fixesCopy : ∀ s, d.adjoint (mul s) ≫ (N.cross (mem s) (mem s)).map = d.adjoint (mul s)
  /-- The passages through the letters are natural for the product and the unit. -/
  letter_mul : ∀ s b, (mul s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (α_ _ _ _).hom ≫ (_ ◁ (N.letterPassage (mem s) b).map) ≫ (α_ _ _ _).inv ≫
      ((N.letterPassage (mem s) b).map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ mul s)
  letter_unit : ∀ s b, (λ_ _).inv ≫ (unit s ▷ letter b) ≫ (N.letterPassage (mem s) b).map =
    (ρ_ _).inv ≫ (_ ◁ unit s)
  /-- The relative unit has squared norm `s` (Section 15, `a^* a = s I_A`). -/
  size : σ → ℕ
  unit_norm : ∀ s, unit s ≫ d.adjoint (unit s) = ((size s : ℂ)) • 𝟙 (𝟙_ C)


end SymPlGH.Evaluation.Odd.Codes
