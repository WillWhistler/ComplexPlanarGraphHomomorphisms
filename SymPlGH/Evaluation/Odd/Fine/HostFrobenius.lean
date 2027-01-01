module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of two fine strands is a special dagger Frobenius algebra (Lemma 15.16)

Lemma 15.16 (`τ` is natural for the COPY of `D_L` and of `D_R`, with both unit
flips; the fine host `C := D_R ⊗ D_L`, with the product `(μ_(D_R) ⊗ μ_(D_L))(I ⊗ τ ⊗ I)` and the
unit `η ⊗ η`; the twisted tensor product of two special algebras
is special, and `C` is a special dagger Frobenius algebra).

`GradedHost.FrobeniusLaws Hs`: the product and the unit of a graded host satisfy the laws of a special
dagger Frobenius algebra (associativity, the two unit laws, specialness `m m^* = 1` and the Frobenius
law).

**The twisted product.** For special dagger Frobenius algebras `A_R`, `A_L` and a unitary
`τ : L ⊗ R → R ⊗ L`, the product `(m_R ⊗ m_L)(I ⊗ τ ⊗ I)` with the unit `η_R ⊗ η_L` (`twistedMul`,
`twistedUnit`) is a special dagger Frobenius algebra on `R ⊗ L` when `τ` passes the product and the unit
of `A_R`, and `τ^*` passes the product and the unit of `A_L` (`TwistPassage`, in the form of the
passages of a detector through a letter and through a product of two letters):

* the unit laws use the unit flips;
* associativity: the left side and the right side are brought to one canonical form, three crossings
  followed by the two triple products; the left side uses the passage of the product of `A_L`
  through `τ` (`TwistPassage.nat_l`, obtained from the passage of `τ^*` by unitarity), the right side
  that of the product of `A_R`, and the triple products are reassociated;
* specialness: `m m^* = (m_R ⊗ m_L)(I ⊗ τ τ^* ⊗ I)(m_R^* ⊗ m_L^*) = I`;
* the Frobenius law: both sides are brought to one canonical form; the right side uses the Frobenius
  laws of `A_R` and `A_L`, the passage of the coproduct of `A_R` through `τ` and of the product of `A_L`
  through `τ^*` (both from the hypotheses by unitarity), and the cancellation `τ τ^* = I`.

`CutStrands.hostFrobeniusLaws`: the host of a pair of opened strands is then a special dagger Frobenius
algebra.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **The laws of a special dagger Frobenius algebra** for the product and the unit of a graded host. -/
structure GradedHost.FrobeniusLaws {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Hs : GradedHost D G) : Prop where
  assoc : (Hs.mul ▷ Hs.H) ≫ Hs.mul = (α_ Hs.H Hs.H Hs.H).hom ≫ (Hs.H ◁ Hs.mul) ≫ Hs.mul
  unit_mul : (λ_ Hs.H).inv ≫ (Hs.unit ▷ Hs.H) ≫ Hs.mul = 𝟙 Hs.H
  mul_unit : (ρ_ Hs.H).inv ≫ (Hs.H ◁ Hs.unit) ≫ Hs.mul = 𝟙 Hs.H
  special : D.adjoint Hs.mul ≫ Hs.mul = 𝟙 Hs.H
  frobenius : (Hs.H ◁ D.adjoint Hs.mul) ≫ (α_ Hs.H Hs.H Hs.H).inv ≫ (Hs.mul ▷ Hs.H) =
    Hs.mul ≫ D.adjoint Hs.mul

/-! ### The twisted product of two Frobenius algebras -/

section Twisted

variable (AR AL : FrobeniusAlgebra D) (τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj)

/-- **The twisted product** `(m_R ⊗ m_L)(I ⊗ τ ⊗ I)` on `R ⊗ L`. -/
abbrev twistedMul : (AR.obj ⊗ AL.obj) ⊗ (AR.obj ⊗ AL.obj) ⟶ AR.obj ⊗ AL.obj :=
  twist AR.obj AL.obj τ ≫ (AR.mul ⊗ₘ AL.mul)

/-- **The unit** `η_R ⊗ η_L` of the twisted product. -/
abbrev twistedUnit : 𝟙_ C ⟶ AR.obj ⊗ AL.obj := (λ_ (𝟙_ C)).inv ≫ (AR.unit ⊗ₘ AL.unit)

/-- **The passage laws of the twist**: `τ` is unitary, `τ` passes the product and the unit of `A_R`,
and `τ^*` passes the product and the unit of `A_L` (Lemma 15.16: `τ` is natural for the COPY of `D_L` and
of `D_R`, with both unit flips), in the form of the passages of a detector through a product of two
letters and through the unit. -/
structure TwistPassage : Prop where
  unitary : D.adjoint τ ≫ τ = 𝟙 _
  unitary' : τ ≫ D.adjoint τ = 𝟙 _
  natR : (AL.obj ◁ AR.mul) ≫ τ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
    (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫ (AR.mul ▷ AL.obj)
  natL' : (AR.obj ◁ AL.mul) ≫ D.adjoint τ = ((α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫
    (α_ AL.obj AR.obj AL.obj).hom ≫ (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv) ≫
      (AL.mul ▷ AR.obj)
  unitR : (AL.obj ◁ AR.unit) ≫ τ = ((ρ_ AL.obj).hom ≫ (λ_ AL.obj).inv) ≫ (AR.unit ▷ AL.obj)
  unitL' : (AR.obj ◁ AL.unit) ≫ D.adjoint τ = ((ρ_ AR.obj).hom ≫ (λ_ AR.obj).inv) ≫ (AL.unit ▷ AR.obj)

namespace TwistPassage

variable {AR AL τ} (h : TwistPassage AR AL τ)
include h

/-- `τ` passes the product of `A_L`, from the passage of `τ^*` by unitarity. -/
theorem nat_l : (AL.mul ▷ AR.obj) ≫ τ = (α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫
    (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom ≫ (AR.obj ◁ AL.mul) := by
  set Q := (α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫ (α_ AL.obj AR.obj AL.obj).inv ≫
    (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom with hQ
  have hQadj : (α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj) ≫ (α_ AL.obj AR.obj AL.obj).hom ≫
      (AL.obj ◁ D.adjoint τ) ≫ (α_ AL.obj AL.obj AR.obj).inv = D.adjoint Q := by
    rw [hQ]
    simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
      adjoint_associator_inv', Category.assoc]
  have hQQ : Q ≫ D.adjoint Q = 𝟙 _ := by
    rw [← hQadj, hQ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.unitary', id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h.unitary', MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id]
  have nL : (AR.obj ◁ AL.mul) ≫ D.adjoint τ = D.adjoint Q ≫ (AL.mul ▷ AR.obj) := by
    rw [h.natL', ← hQadj]
  clear_value Q
  have step : D.adjoint Q ≫ (AL.mul ▷ AR.obj) ≫ τ = AR.obj ◁ AL.mul := by
    rw [← Category.assoc, ← nL, Category.assoc, h.unitary, Category.comp_id]
  calc (AL.mul ▷ AR.obj) ≫ τ = Q ≫ (D.adjoint Q ≫ (AL.mul ▷ AR.obj) ≫ τ) := by
        rw [← Category.assoc Q, hQQ, Category.id_comp]
    _ = Q ≫ AR.obj ◁ AL.mul := by rw [step]
    _ = _ := by rw [hQ]; simp only [Category.assoc]

/-- `τ` passes the unit of `A_L`. -/
theorem unitL : (λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ = (ρ_ AR.obj).inv ≫ (AR.obj ◁ AL.unit) := by
  have e : (AR.obj ◁ AL.unit) = ((ρ_ AR.obj).hom ≫ (λ_ AR.obj).inv) ≫ (AL.unit ▷ AR.obj) ≫ τ := by
    rw [← Category.assoc, ← h.unitL', Category.assoc, h.unitary, Category.comp_id]
  rw [e]
  simp

/-- `τ` passes the unit of `A_R`, in the form of the unit laws. -/
theorem unit_r' : (ρ_ AL.obj).inv ≫ (AL.obj ◁ AR.unit) ≫ τ = (λ_ AL.obj).inv ≫ (AR.unit ▷ AL.obj) := by
  rw [h.unitR]
  simp

/-- `τ` passes the coproduct of `A_R`, from the passage of the product by unitarity. -/
theorem natR_adjoint : τ ≫ (D.adjoint AR.mul ▷ AL.obj) = (AL.obj ◁ D.adjoint AR.mul) ≫
    (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫ (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫
      (α_ AR.obj AR.obj AL.obj).inv := by
  set P := (α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫ (α_ AR.obj AL.obj AR.obj).hom ≫
    (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv with hP
  have adj : D.adjoint τ ≫ (AL.obj ◁ D.adjoint AR.mul) = (D.adjoint AR.mul ▷ AL.obj) ≫ D.adjoint P := by
    have e := congrArg D.adjoint h.natR
    simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, Category.assoc] at e
    rw [e, hP]
    simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
      adjoint_associator_inv', Category.assoc]
  have hPP : D.adjoint P ≫ P = 𝟙 _ := by
    rw [hP]
    simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, D.adjoint_associator,
      adjoint_associator_inv', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.unitary, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h.unitary, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id]
  calc τ ≫ (D.adjoint AR.mul ▷ AL.obj) = τ ≫ (D.adjoint AR.mul ▷ AL.obj) ≫ D.adjoint P ≫ P := by
        rw [hPP, Category.comp_id]
    _ = τ ≫ D.adjoint τ ≫ (AL.obj ◁ D.adjoint AR.mul) ≫ P := by
        rw [← Category.assoc (D.adjoint AR.mul ▷ AL.obj), ← adj, Category.assoc]
    _ = (AL.obj ◁ D.adjoint AR.mul) ≫ P := by rw [← Category.assoc τ, h.unitary', Category.id_comp]

end TwistPassage

/-! #### The unit laws and specialness -/

/-- The twisted unit is a left unit for the twisted multiplication. -/
theorem twisted_unit_mul (unitL : (λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ =
      (ρ_ AR.obj).inv ≫ (AR.obj ◁ AL.unit)) :
    (λ_ (AR.obj ⊗ AL.obj)).inv ≫ (twistedUnit AR AL ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ =
      𝟙 (AR.obj ⊗ AL.obj) := by
  calc (λ_ (AR.obj ⊗ AL.obj)).inv ≫ (twistedUnit AR AL ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ
      = (λ_ AR.obj).inv ▷ AL.obj ≫ (AR.unit ▷ AR.obj) ▷ AL.obj ⊗≫
          AR.obj ◁ ((λ_ AR.obj).inv ≫ (AL.unit ▷ AR.obj) ≫ τ) ▷ AL.obj ⊗≫
          (AR.mul ⊗ₘ AL.mul) := by
        unfold twistedMul twistedUnit twist; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = (((λ_ AR.obj).inv ≫ (AR.unit ▷ AR.obj)) ⊗ₘ ((λ_ AL.obj).inv ≫ (AL.unit ▷ AL.obj))) ≫
          (AR.mul ⊗ₘ AL.mul) := by
        rw [unitL]; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 (AR.obj ⊗ AL.obj) := by
        rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, AR.unit_mul, AL.unit_mul,
          id_tensorHom_id]

/-- The twisted unit is a right unit for the twisted multiplication. -/
theorem twisted_mul_unit (unitR : (ρ_ AL.obj).inv ≫ (AL.obj ◁ AR.unit) ≫ τ =
      (λ_ AL.obj).inv ≫ (AR.unit ▷ AL.obj)) :
    (ρ_ (AR.obj ⊗ AL.obj)).inv ≫ ((AR.obj ⊗ AL.obj) ◁ twistedUnit AR AL) ≫ twistedMul AR AL τ =
      𝟙 (AR.obj ⊗ AL.obj) := by
  calc (ρ_ (AR.obj ⊗ AL.obj)).inv ≫ ((AR.obj ⊗ AL.obj) ◁ twistedUnit AR AL) ≫ twistedMul AR AL τ
      = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ AL.unit ⊗≫
          AR.obj ◁ ((ρ_ AL.obj).inv ≫ (AL.obj ◁ AR.unit) ≫ τ) ▷ AL.obj ⊗≫
          (AR.mul ⊗ₘ AL.mul) := by
        unfold twistedMul twistedUnit twist; simp only [MonoidalCategory.tensorHom_def']; monoidal
    _ = (((ρ_ AR.obj).inv ≫ (AR.obj ◁ AR.unit)) ⊗ₘ ((ρ_ AL.obj).inv ≫ (AL.obj ◁ AL.unit))) ≫
          (AR.mul ⊗ₘ AL.mul) := by
        rw [unitR]; simp only [MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 (AR.obj ⊗ AL.obj) := by
        rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc, AR.mul_unit, AL.mul_unit,
          id_tensorHom_id]

/-- The adjoint of the twisted multiplication is the tensor of the adjoint multiplications followed
    by the adjoint twist. -/
theorem twistedMul_adjoint :
    D.adjoint (twistedMul AR AL τ) =
      (D.adjoint AR.mul ⊗ₘ D.adjoint AL.mul) ≫ twist AR.obj AL.obj (D.adjoint τ) := by
  unfold twistedMul
  rw [D.adjoint_comp, adjoint_tensorHom', twist_adjoint]

/-- For a unitary twist, the twisted algebra is special. -/
theorem twisted_special (hu : D.adjoint τ ≫ τ = 𝟙 _) :
    D.adjoint (twistedMul AR AL τ) ≫ twistedMul AR AL τ = 𝟙 (AR.obj ⊗ AL.obj) := by
  rw [twistedMul_adjoint]
  unfold twistedMul
  rw [Category.assoc, ← Category.assoc (twist _ _ _) (twist _ _ _), twist_comp, hu, twist_id,
    Category.id_comp, tensorHom_comp_tensorHom, AR.special, AL.special, id_tensorHom_id]

/-! #### Associativity -/

/-- The crossings `τ₂₃` and then `τ₁₃` of the two strands of `L ⊗ L` through `R`. -/
abbrev twistCross : (AL.obj ⊗ AL.obj) ⊗ AR.obj ⟶ (AR.obj ⊗ AL.obj) ⊗ AL.obj :=
  (α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫ (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj)

/-- The canonical form of the two sides of associativity: three crossings, then the two triple
products. -/
abbrev twistCanon :
    ((AR.obj ⊗ AL.obj) ⊗ (AR.obj ⊗ AL.obj)) ⊗ (AR.obj ⊗ AL.obj) ⟶ AR.obj ⊗ AL.obj :=
  𝟙 _ ⊗≫ (AR.obj ◁ (τ ▷ AL.obj)) ▷ (AR.obj ⊗ AL.obj) ⊗≫
    ((AR.obj ⊗ AR.obj) ◁ twistCross AR AL τ) ▷ AL.obj ⊗≫
    ((AR.mul ▷ AR.obj ≫ AR.mul) ⊗ₘ (AL.mul ▷ AL.obj ≫ AL.mul))

/-- The canonical form reached from the right side of associativity. -/
abbrev twistCanonR :
    ((AR.obj ⊗ AL.obj) ⊗ (AR.obj ⊗ AL.obj)) ⊗ (AR.obj ⊗ AL.obj) ⟶ AR.obj ⊗ AL.obj :=
  𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (AR.obj ◁ (τ ▷ AL.obj)) ⊗≫ AR.obj ◁ ((τ ▷ AR.obj) ▷ (AL.obj ⊗ AL.obj)) ⊗≫
    (AR.obj ⊗ AR.obj) ◁ (τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
    ((AR.obj ◁ AR.mul ≫ AR.mul) ⊗ₘ (AL.obj ◁ AL.mul ≫ AL.mul))

/-- For a twist natural for the left multiplication, associativity of the twisted product, left
    half. -/
theorem twisted_assoc_left
    (nat_l : (AL.mul ▷ AR.obj) ≫ τ = (α_ AL.obj AL.obj AR.obj).hom ≫ (AL.obj ◁ τ) ≫
      (α_ AL.obj AR.obj AL.obj).inv ≫ (τ ▷ AL.obj) ≫ (α_ AR.obj AL.obj AL.obj).hom ≫ (AR.obj ◁ AL.mul)) :
    (twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ = twistCanon AR AL τ := by
  calc (twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ
      = 𝟙 _ ⊗≫ (AR.obj ◁ (τ ▷ AL.obj)) ▷ (AR.obj ⊗ AL.obj) ⊗≫
          (AR.mul ▷ (AL.obj ⊗ AL.obj)) ▷ (AR.obj ⊗ AL.obj) ⊗≫
          AR.obj ◁ (((AL.mul ▷ AR.obj) ≫ τ) ▷ AL.obj) ⊗≫ (AR.mul ⊗ₘ AL.mul) := by
        unfold twistedMul twist; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ◁ (τ ▷ AL.obj)) ▷ (AR.obj ⊗ AL.obj) ⊗≫
          (AR.mul ⊗ₘ twistCross AR AL τ) ▷ AL.obj ⊗≫
          (AR.obj ⊗ AR.obj) ◁ (AL.mul ▷ AL.obj) ≫ (AR.mul ⊗ₘ AL.mul) := by
        rw [nat_l]; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ◁ (τ ▷ AL.obj)) ▷ (AR.obj ⊗ AL.obj) ⊗≫
          ((AR.obj ⊗ AR.obj) ◁ twistCross AR AL τ ≫ AR.mul ▷ ((AR.obj ⊗ AL.obj) ⊗ AL.obj)) ▷ AL.obj ⊗≫
          (AR.mul ⊗ₘ ((AL.mul ▷ AL.obj) ≫ AL.mul)) := by
        rw [MonoidalCategory.tensorHom_def' AR.mul (twistCross AR AL τ),
          MonoidalCategory.whiskerLeft_comp_tensorHom]
    _ = twistCanon AR AL τ := by
        unfold twistCanon; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- For a twist natural for the right multiplication, associativity of the twisted product, right
    half. -/
theorem twisted_assoc_right
    (natR : (AL.obj ◁ AR.mul) ≫ τ = ((α_ AL.obj AR.obj AR.obj).inv ≫ (τ ▷ AR.obj) ≫
      (α_ AR.obj AL.obj AR.obj).hom ≫ (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv) ≫ (AR.mul ▷ AL.obj)) :
    (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).hom ≫
      ((AR.obj ⊗ AL.obj) ◁ twistedMul AR AL τ) ≫ twistedMul AR AL τ = twistCanonR AR AL τ := by
  calc (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).hom ≫
        ((AR.obj ⊗ AL.obj) ◁ twistedMul AR AL τ) ≫ twistedMul AR AL τ
      = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (AR.obj ◁ (τ ▷ AL.obj)) ⊗≫
          (AR.obj ⊗ AL.obj) ◁ (AR.mul ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          AR.obj ◁ ((AL.obj ⊗ AR.obj) ◁ AL.mul ≫ τ ▷ AL.obj) ⊗≫ (AR.mul ⊗ₘ AL.mul) := by
        unfold twistedMul twist; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (AR.obj ◁ (τ ▷ AL.obj)) ⊗≫
          AR.obj ◁ (((AL.obj ◁ AR.mul) ≫ τ) ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          AR.obj ◁ ((AR.obj ⊗ AL.obj) ◁ AL.mul) ⊗≫ (AR.mul ⊗ₘ AL.mul) := by
        rw [MonoidalCategory.whisker_exchange τ AL.mul]
        simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (AR.obj ◁ (τ ▷ AL.obj)) ⊗≫ AR.obj ◁ ((τ ▷ AR.obj) ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (AR.obj ⊗ AR.obj) ◁ (τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (AR.obj ◁ AR.mul) ▷ (AL.obj ⊗ (AL.obj ⊗ AL.obj)) ≫
          (AR.obj ⊗ AR.obj) ◁ (AL.obj ◁ AL.mul) ≫ (AR.mul ⊗ₘ AL.mul) := by
        rw [natR]; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = twistCanonR AR AL τ := by
        rw [MonoidalCategory.whiskerLeft_comp_tensorHom, MonoidalCategory.whiskerRight_comp_tensorHom]

/-- The two canonical forms of the twist agree. -/
theorem twistCanonR_eq : twistCanonR AR AL τ = twistCanon AR AL τ := by
  have eR : AR.obj ◁ AR.mul ≫ AR.mul = (α_ AR.obj AR.obj AR.obj).inv ≫ AR.mul ▷ AR.obj ≫ AR.mul := by
    rw [AR.mul_assoc, Iso.inv_hom_id_assoc]
  have eL : AL.obj ◁ AL.mul ≫ AL.mul = (α_ AL.obj AL.obj AL.obj).inv ≫ AL.mul ▷ AL.obj ≫ AL.mul := by
    rw [AL.mul_assoc, Iso.inv_hom_id_assoc]
  calc twistCanonR AR AL τ
      = 𝟙 _ ⊗≫ AR.obj ◁ ((AL.obj ⊗ AR.obj) ◁ τ ≫ τ ▷ (AR.obj ⊗ AL.obj)) ▷ AL.obj ⊗≫
          (AR.obj ⊗ AR.obj) ◁ (τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (((α_ AR.obj AR.obj AR.obj).inv ≫ AR.mul ▷ AR.obj ≫ AR.mul) ⊗ₘ
            ((α_ AL.obj AL.obj AL.obj).inv ≫ AL.mul ▷ AL.obj ≫ AL.mul)) := by
        unfold twistCanonR; rw [eR, eL]; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ AR.obj ◁ ((τ ⊗ₘ τ) ▷ AL.obj) ⊗≫
          (AR.obj ⊗ AR.obj) ◁ (τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (((α_ AR.obj AR.obj AR.obj).inv ≫ AR.mul ▷ AR.obj ≫ AR.mul) ⊗ₘ
            ((α_ AL.obj AL.obj AL.obj).inv ≫ AL.mul ▷ AL.obj ≫ AL.mul)) := by
        rw [MonoidalCategory.tensorHom_def' τ τ]
    _ = twistCanon AR AL τ := by
        unfold twistCanon twistCross; simp only [MonoidalCategory.tensorHom_def]; monoidal

/-! #### The Frobenius law -/

/-- The crossing of the first `L` with the first output of the coproduct, and the product on `R`. -/
abbrev frobLeftBlock : AR.obj ⊗ (AL.obj ⊗ AR.obj) ⟶ AR.obj ⊗ AL.obj :=
  (AR.obj ◁ τ) ≫ (α_ AR.obj AR.obj AL.obj).inv ≫ (AR.mul ▷ AL.obj)

/-- The coproduct on `L` and the crossing of the second output on `R` with the first output on `L`. -/
abbrev frobRightBlock : AR.obj ⊗ AL.obj ⟶ (AL.obj ⊗ AR.obj) ⊗ AL.obj :=
  (AR.obj ◁ D.adjoint AL.mul) ≫ (α_ AR.obj AL.obj AL.obj).inv ≫ (D.adjoint τ ▷ AL.obj)

/-- The canonical form of the two sides of the Frobenius law. -/
abbrev frobCanon :
    (AR.obj ⊗ AL.obj) ⊗ (AR.obj ⊗ AL.obj) ⟶ (AR.obj ⊗ AL.obj) ⊗ (AR.obj ⊗ AL.obj) :=
  𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (D.adjoint AR.mul ▷ AL.obj) ⊗≫
    (frobLeftBlock AR AL τ ⊗ₘ frobRightBlock AR AL τ) ⊗≫ AR.obj ◁ (AL.mul ▷ (AR.obj ⊗ AL.obj)) ⊗≫ 𝟙 _

/-- The left Frobenius composite of the twisted algebra is the canonical form. -/
theorem twisted_frobenius_left :
    ((AR.obj ⊗ AL.obj) ◁ D.adjoint (twistedMul AR AL τ)) ≫
      (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).inv ≫
        (twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj)) = frobCanon AR AL τ := by
  rw [twistedMul_adjoint]
  calc ((AR.obj ⊗ AL.obj) ◁ ((D.adjoint AR.mul ⊗ₘ D.adjoint AL.mul) ≫
          twist AR.obj AL.obj (D.adjoint τ))) ≫
        (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).inv ≫
          (twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj))
      = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (D.adjoint AR.mul ▷ AL.obj) ⊗≫
          ((AR.obj ⊗ (AL.obj ⊗ AR.obj)) ◁ frobRightBlock AR AL τ ≫
            frobLeftBlock AR AL τ ▷ ((AL.obj ⊗ AR.obj) ⊗ AL.obj)) ⊗≫
          AR.obj ◁ (AL.mul ▷ (AR.obj ⊗ AL.obj)) ⊗≫ 𝟙 _ := by
        unfold twistedMul twist frobLeftBlock frobRightBlock
        simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = frobCanon AR AL τ := by
        rw [← MonoidalCategory.tensorHom_def' (frobLeftBlock AR AL τ) (frobRightBlock AR AL τ)]

/-- For a twist passage, the right Frobenius composite of the twisted algebra is the canonical
    form. -/
theorem twisted_frobenius_right (h : TwistPassage AR AL τ) :
    twistedMul AR AL τ ≫ D.adjoint (twistedMul AR AL τ) = frobCanon AR AL τ := by
  have nR := h.natR_adjoint
  have nL := h.natL'
  rw [twistedMul_adjoint]
  calc twistedMul AR AL τ ≫ (D.adjoint AR.mul ⊗ₘ D.adjoint AL.mul) ≫ twist AR.obj AL.obj (D.adjoint τ)
      = twist AR.obj AL.obj τ ≫ (((AR.obj ◁ D.adjoint AR.mul) ≫ (α_ AR.obj AR.obj AR.obj).inv ≫
          (AR.mul ▷ AR.obj)) ⊗ₘ ((AL.obj ◁ D.adjoint AL.mul) ≫ (α_ AL.obj AL.obj AL.obj).inv ≫
          (AL.mul ▷ AL.obj))) ≫ twist AR.obj AL.obj (D.adjoint τ) := by
        unfold twistedMul
        rw [Category.assoc, ← Category.assoc (AR.mul ⊗ₘ AL.mul), tensorHom_comp_tensorHom,
          ← AR.frobenius, ← AL.frobenius]
    _ = 𝟙 _ ⊗≫ AR.obj ◁ ((τ ≫ D.adjoint AR.mul ▷ AL.obj) ▷ AL.obj) ⊗≫
          (AR.mul ▷ AR.obj) ▷ (AL.obj ⊗ AL.obj) ⊗≫ (AR.obj ⊗ AR.obj ⊗ AL.obj) ◁ D.adjoint AL.mul ⊗≫
          AR.obj ◁ ((AR.obj ◁ AL.mul ≫ D.adjoint τ) ▷ AL.obj) ⊗≫ 𝟙 _ := by
        unfold twist; simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (D.adjoint AR.mul ▷ AL.obj) ⊗≫ AR.obj ◁ (τ ▷ (AR.obj ⊗ AL.obj)) ⊗≫
          ((AR.obj ⊗ AR.obj) ◁ τ ≫ AR.mul ▷ (AR.obj ⊗ AL.obj)) ▷ AL.obj ⊗≫
          (AR.obj ⊗ (AR.obj ⊗ AL.obj)) ◁ D.adjoint AL.mul ⊗≫ AR.obj ◁ (D.adjoint τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (AR.obj ⊗ AL.obj) ◁ (D.adjoint τ ▷ AL.obj) ⊗≫ AR.obj ◁ (AL.mul ▷ (AR.obj ⊗ AL.obj)) ⊗≫ 𝟙 _ := by
        rw [nR, nL]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (D.adjoint AR.mul ▷ AL.obj) ⊗≫ AR.obj ◁ (τ ▷ (AR.obj ⊗ AL.obj)) ⊗≫
          (AR.mul ▷ (AL.obj ⊗ AR.obj)) ▷ AL.obj ⊗≫ AR.obj ◁ (τ ⊗ₘ D.adjoint AL.mul) ⊗≫
          AR.obj ◁ (D.adjoint τ ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (AR.obj ⊗ AL.obj) ◁ (D.adjoint τ ▷ AL.obj) ⊗≫ AR.obj ◁ (AL.mul ▷ (AR.obj ⊗ AL.obj)) ⊗≫ 𝟙 _ := by
        rw [← MonoidalCategory.tensorHom_def' AR.mul τ, MonoidalCategory.tensorHom_def AR.mul τ]
        simp only [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (AR.obj ⊗ AL.obj) ◁ (D.adjoint AR.mul ▷ AL.obj) ⊗≫ AR.obj ◁ (τ ▷ (AR.obj ⊗ AL.obj)) ⊗≫
          (AR.mul ▷ (AL.obj ⊗ AR.obj)) ▷ AL.obj ⊗≫ (AR.obj ⊗ (AL.obj ⊗ AR.obj)) ◁ D.adjoint AL.mul ⊗≫
          AR.obj ◁ ((τ ≫ D.adjoint τ) ▷ (AL.obj ⊗ AL.obj)) ⊗≫
          (AR.obj ⊗ AL.obj) ◁ (D.adjoint τ ▷ AL.obj) ⊗≫ AR.obj ◁ (AL.mul ▷ (AR.obj ⊗ AL.obj)) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def' τ (D.adjoint AL.mul)]; monoidal
    _ = frobCanon AR AL τ := by
        rw [h.unitary']; unfold frobCanon frobLeftBlock frobRightBlock
        simp only [MonoidalCategory.tensorHom_def]; monoidal

/-- **The twisted product of two special dagger Frobenius algebras through a twist passing both is a
special dagger Frobenius algebra** (Lemma 15.16). -/
theorem TwistPassage.laws (h : TwistPassage AR AL τ) :
    ((twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ =
      (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).hom ≫
        ((AR.obj ⊗ AL.obj) ◁ twistedMul AR AL τ) ≫ twistedMul AR AL τ) ∧
    ((λ_ (AR.obj ⊗ AL.obj)).inv ≫ (twistedUnit AR AL ▷ (AR.obj ⊗ AL.obj)) ≫ twistedMul AR AL τ =
      𝟙 (AR.obj ⊗ AL.obj)) ∧
    ((ρ_ (AR.obj ⊗ AL.obj)).inv ≫ ((AR.obj ⊗ AL.obj) ◁ twistedUnit AR AL) ≫ twistedMul AR AL τ =
      𝟙 (AR.obj ⊗ AL.obj)) ∧
    (D.adjoint (twistedMul AR AL τ) ≫ twistedMul AR AL τ = 𝟙 (AR.obj ⊗ AL.obj)) ∧
    (((AR.obj ⊗ AL.obj) ◁ D.adjoint (twistedMul AR AL τ)) ≫
      (α_ (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj) (AR.obj ⊗ AL.obj)).inv ≫
        (twistedMul AR AL τ ▷ (AR.obj ⊗ AL.obj)) = twistedMul AR AL τ ≫ D.adjoint (twistedMul AR AL τ)) :=
  ⟨by rw [twisted_assoc_left AR AL τ h.nat_l, twisted_assoc_right AR AL τ h.natR, twistCanonR_eq],
    twisted_unit_mul AR AL τ h.unitL, twisted_mul_unit AR AL τ h.unit_r', twisted_special AR AL τ h.unitary,
    by rw [twisted_frobenius_left, twisted_frobenius_right AR AL τ h]⟩

end Twisted

/-! ### The host of a pair of opened strands -/

attribute [local instance] StrandComponent.positionGroup

/-- **The host of two opened strands is a special dagger Frobenius algebra** (Lemma 15.16),
when the passage `τ` passes the product and the unit of `D_R` and its adjoint those of `D_L`. -/
theorem CutStrands.hostFrobeniusLaws {R : PositiveRead D} (K : CutStrands R)
    (h : TwistPassage K.KR.A K.KL.A K.τ) : K.host.FrobeniusLaws := by
  obtain ⟨hassoc, hunitL, hunitR, hsp, hfrob⟩ := h.laws
  exact ⟨hassoc, hunitL, hunitR, hsp, hfrob⟩

end SymPlGH.Evaluation.Odd.Fine
