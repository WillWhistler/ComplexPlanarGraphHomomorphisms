module

public import SymPlGH.Evaluation.Odd.Chains.DescendedLaws

/-!
# The descended probe as a special dagger Frobenius algebra (Lemma 15.16)

See Lemma 15.16. The laws of `(P, m_P, η_P)` are checked after tensoring with the wire `M`
(`EndAlgebra.whiskerLeft_injective`), where they become the laws of `D` conjugated by the unitary `χ`.
The factor, the product and the unit are restated on `D ⊗ M` itself (`chiL`, `mulPhiL`, `unitPhiL`),
so that composites reassociate. Proved: `special_p`, `unitP_mul`; `toFrobeniusP` assembles the algebra
from these and the right unit, associativity and Frobenius laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The Morita factor typed on `D ⊗ M`. -/
def chiL : X.DF.obj ⊗ A.M ⟶ A.M ⊗ X.P := X.chi

/-- The left comparison `chiL` of the descended probe is unitary. -/
theorem chiL_unitary : X.chiL ≫ d.adjoint X.chiL = 𝟙 (X.DF.obj ⊗ A.M) ∧
    d.adjoint X.chiL ≫ X.chiL = 𝟙 (A.M ⊗ X.P) := X.chi_unitary

/-- The transported product on `D ⊗ M`. -/
def mulPhiL : A.M ⊗ (X.P ⊗ X.P) ⟶ A.M ⊗ X.P :=
  (((α_ A.M X.P X.P).inv ≫ (d.adjoint X.chiL ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom) ≫
    (X.DF.obj ◁ d.adjoint X.chiL)) ≫ (((α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)) ≫ X.chiL)

/-- The two forms of the transported multiplication agree. -/
theorem mulPhi_eq : X.mulPhi = X.mulPhiL := rfl

/-- The transported unit on `D ⊗ M`. -/
def unitPhiL : A.M ⊗ 𝟙_ C ⟶ A.M ⊗ X.P :=
  ((ρ_ A.M).hom ≫ (λ_ A.M).inv ≫ (X.DF.unit ▷ A.M)) ≫ X.chiL

/-- The two forms of the transported unit agree. -/
theorem unitPhi_eq : X.unitPhi = X.unitPhiL := rfl

/-- For a normalized evaluation, `M ◁ mulP` is the transported multiplication. -/
theorem whiskerLeft_mulPL (he : A.EvNorm) : A.M ◁ X.mulP = X.mulPhiL := X.whiskerLeft_mulP he

/-- For a normalized evaluation, `M ◁ unitP` is the transported unit. -/
theorem whiskerLeft_unitPL (he : A.EvNorm) : A.M ◁ X.unitP = X.unitPhiL := X.whiskerLeft_unitP he

/-- **`P` is special**: `m_P m_P^* = 1`. -/
theorem special_p (he : A.EvNorm) : d.adjoint X.mulP ≫ X.mulP = 𝟙 X.P := by
  apply A.whiskerLeft_injective he
  have cc := X.chiL_unitary.1
  have ca := X.chiL_unitary.2
  rw [MonoidalCategory.whiskerLeft_comp, ← d.adjoint_whiskerLeft, X.whiskerLeft_mulPL he,
    MonoidalCategory.whiskerLeft_id]
  unfold mulPhiL
  have c1 : (X.chiL ▷ X.P) ≫ (d.adjoint X.chiL ▷ X.P) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, cc, MonoidalCategory.id_whiskerRight]
  have c2 : (X.DF.obj ◁ X.chiL) ≫ (X.DF.obj ◁ d.adjoint X.chiL) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, cc, MonoidalCategory.whiskerLeft_id]
  have c3 : (d.adjoint X.DF.mul ▷ A.M) ≫ (X.DF.mul ▷ A.M) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, X.DF.special, MonoidalCategory.id_whiskerRight]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, d.adjoint_adjoint, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% c1, Iso.inv_hom_id_assoc, reassoc_of% c2, reassoc_of% c3]
  exact ca

/-- **The left unit law of `P`.** -/
theorem unitP_mul (he : A.EvNorm) : (λ_ X.P).inv ≫ (X.unitP ▷ X.P) ≫ X.mulP = 𝟙 X.P := by
  apply A.whiskerLeft_injective he
  have cc := X.chiL_unitary.1
  have u : (λ_ (X.DF.obj ⊗ A.M)).inv ≫ (X.DF.unit ▷ (X.DF.obj ⊗ A.M)) ≫
      (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M) = 𝟙 (X.DF.obj ⊗ A.M) := by
    have : (λ_ (X.DF.obj ⊗ A.M)).inv ≫ (X.DF.unit ▷ (X.DF.obj ⊗ A.M)) ≫
        (α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M) =
        ((λ_ X.DF.obj).inv ≫ (X.DF.unit ▷ X.DF.obj) ≫ X.DF.mul) ▷ A.M := by monoidal
    rw [this, X.DF.unit_mul, MonoidalCategory.id_whiskerRight]
  have s : (A.M ◁ (λ_ X.P).inv) ≫ (α_ A.M (𝟙_ C) X.P).inv ≫ ((ρ_ A.M).hom ▷ X.P) ≫
      ((λ_ A.M).inv ▷ X.P) ≫ (α_ (𝟙_ C) A.M X.P).hom ≫ (𝟙_ C ◁ d.adjoint X.chiL) =
      d.adjoint X.chiL ≫ (λ_ (X.DF.obj ⊗ A.M)).inv := by monoidal
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_id, X.whiskerLeft_mulPL he, whiskerLeft_whiskerRight',
    X.whiskerLeft_unitPL he]
  unfold mulPhiL unitPhiL
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc X.chiL, cc, MonoidalCategory.id_whiskerRight,
    Category.id_comp, MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, reassoc_of% s, reassoc_of% u]
  exact X.chiL_unitary.2

/-- **The descended probe as a special dagger Frobenius algebra** (Lemma 15.16), with the left unit law
and specialness proved here and the right unit, associativity and Frobenius laws of `(P, m_P, η_P)` as
hypotheses. -/
def toFrobeniusP (he : A.EvNorm)
    (mul_unit : (ρ_ X.P).inv ≫ (X.P ◁ X.unitP) ≫ X.mulP = 𝟙 X.P)
    (mul_assoc : (X.mulP ▷ X.P) ≫ X.mulP = (α_ X.P X.P X.P).hom ≫ (X.P ◁ X.mulP) ≫ X.mulP)
    (frobenius : (X.P ◁ d.adjoint X.mulP) ≫ (α_ X.P X.P X.P).inv ≫ (X.mulP ▷ X.P) =
      X.mulP ≫ d.adjoint X.mulP) : FrobeniusAlgebra d where
  obj := X.P
  mul := X.mulP
  unit := X.unitP
  mul_assoc := mul_assoc
  unit_mul := X.unitP_mul he
  mul_unit := mul_unit
  special := X.special_p he
  frobenius := frobenius

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
