module

public import SymPlGH.Evaluation.Odd.Fine.CutChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host of the two fine strands at a component (Lemma 15.16)

Lemma 15.16 (the host `D_R ⊗ D_L` with the
product through the passage `τ`).

* `twist φ`: the middle exchange `(A ⊗ X) ⊗ (Y ⊗ B) → (A ⊗ Y') ⊗ (X' ⊗ B)` through a map
  `φ : X ⊗ Y → Y' ⊗ X'`; it is natural for maps whose middle factors `φ` exchanges (`twist_natural`),
  its adjoint is the twist through `φ^*`, and twists compose (`twist_comp`, `twist_id`).
* `CutStrands`: two opened strand components `R` (`D_R`) and `L` (`D_L`) on one unit component and a
  unitary passage `τ : L ⊗ R → R ⊗ L` carrying the opened readers (Lemma 15.16).
* `CutStrands.host`: the graded host `R ⊗ L` with the product `(m_R ⊗ m_L) ∘ twist τ`, the unit
  `e_R ⊗ e_L` and the grades `Π_g ⊗ Π_h` over the product of the two position groups; the fusion
  of both factors and the τ covariance make products of grades graded, and the column identity of
  the host is `(s_R s_L)⁻¹`.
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

attribute [local instance] StrandComponent.positionGroup

section Twist

variable {A B X Y X' Y' : C}

/-- The middle exchange through `φ : X ⊗ Y → Y' ⊗ X'`. -/
def twist (A B : C) (φ : X ⊗ Y ⟶ Y' ⊗ X') : (A ⊗ X) ⊗ (Y ⊗ B) ⟶ (A ⊗ Y') ⊗ (X' ⊗ B) :=
  (α_ A X (Y ⊗ B)).hom ≫ (𝟙 A ⊗ₘ ((α_ X Y B).inv ≫ (φ ⊗ₘ 𝟙 B) ≫ (α_ Y' X' B).hom)) ≫
    (α_ A Y' (X' ⊗ B)).inv

/-- The twist of two factors is natural for maps related by `φ`. -/
theorem twist_natural (φ : X ⊗ Y ⟶ Y' ⊗ X') (f₁ : A ⟶ A) (g₁ : X ⟶ X) (f₂ : Y ⟶ Y) (g₂ : B ⟶ B)
    (f₂' : Y' ⟶ Y') (g₁' : X' ⟶ X') (h : (g₁ ⊗ₘ f₂) ≫ φ = φ ≫ (f₂' ⊗ₘ g₁')) :
    ((f₁ ⊗ₘ g₁) ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ twist A B φ = twist A B φ ≫ ((f₁ ⊗ₘ f₂') ⊗ₘ (g₁' ⊗ₘ g₂)) := by
  have inner : (g₁ ⊗ₘ (f₂ ⊗ₘ g₂)) ≫ ((α_ X Y B).inv ≫ (φ ⊗ₘ 𝟙 B) ≫ (α_ Y' X' B).hom) =
      ((α_ X Y B).inv ≫ (φ ⊗ₘ 𝟙 B) ≫ (α_ Y' X' B).hom) ≫ (f₂' ⊗ₘ (g₁' ⊗ₘ g₂)) := by
    rw [← Category.assoc, associator_inv_naturality, Category.assoc,
      ← Category.assoc ((g₁ ⊗ₘ f₂) ⊗ₘ g₂), tensorHom_comp_tensorHom, h, Category.comp_id,
      ← Category.id_comp g₂, ← tensorHom_comp_tensorHom, Category.id_comp]
    simp only [Category.assoc]
    rw [associator_naturality]
  unfold twist
  rw [← Category.assoc, associator_naturality, Category.assoc, ← Category.assoc (f₁ ⊗ₘ _),
    tensorHom_comp_tensorHom, inner, Category.comp_id]
  conv_lhs => rw [← Category.id_comp f₁, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [associator_inv_naturality]

/-- The adjoint of a twist is the twist of the adjoint. -/
theorem twist_adjoint (φ : X ⊗ Y ⟶ Y' ⊗ X') :
    D.adjoint (twist A B φ) = twist A B (D.adjoint φ) := by
  unfold twist
  simp only [D.adjoint_comp, adjoint_tensorHom', D.adjoint_id, D.adjoint_associator,
    adjoint_associator_inv', Category.assoc]

/-- Twists compose. -/
theorem twist_comp {X'' Y'' : C} (φ : X ⊗ Y ⟶ Y' ⊗ X') (ψ : Y' ⊗ X' ⟶ X'' ⊗ Y'') :
    twist A B φ ≫ twist A B ψ = twist A B (φ ≫ ψ) := by
  unfold twist
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (𝟙 A ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id]
  congr 2
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (φ ⊗ₘ 𝟙 B), tensorHom_comp_tensorHom, Category.comp_id]

/-- The twist by the identity is the identity. -/
theorem twist_id : twist A B (𝟙 (X ⊗ Y)) = 𝟙 _ := by
  simp [twist]

end Twist

/-- **The two opened fine strands on one unit component** (for Lemma 17.27): the components of `D_R` and
`D_L`, and the unitary passage `τ` of `D_L` through `D_R` carrying the opened readers. -/
structure CutStrands (R : PositiveRead D) where
  KR : StrandComponent R
  KL : StrandComponent R
  τ : KL.A.obj ⊗ KR.A.obj ⟶ KR.A.obj ⊗ KL.A.obj
  τ_unitary : D.adjoint τ ≫ τ = 𝟙 _
  τ_cov : ∀ g h, (KL.proj h ⊗ₘ KR.proj g) ≫ τ = τ ≫ (KR.proj g ⊗ₘ KL.proj h)

namespace CutStrands

variable {R : PositiveRead D} (K : CutStrands R)


/-- The host `R ⊗ L`. -/
abbrev hostObj : C := K.KR.A.obj ⊗ K.KL.A.obj

/-- The product of the host, through the passage `τ`. -/
def hostMul : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  twist K.KR.A.obj K.KL.A.obj K.τ ≫ (K.KR.A.mul ⊗ₘ K.KL.A.mul)

/-- The grades of the host. -/
def hostProj (g : K.KR.ι × K.KL.ι) : K.hostObj ⟶ K.hostObj := K.KR.proj g.1 ⊗ₘ K.KL.proj g.2

/-- The adjoint twist of the host is covariant for the grade projections. -/
theorem τ_cov_adjoint (g : K.KR.ι) (h : K.KL.ι) :
    (K.KR.proj g ⊗ₘ K.KL.proj h) ≫ D.adjoint K.τ = D.adjoint K.τ ≫ (K.KL.proj h ⊗ₘ K.KR.proj g) := by
  have e := congrArg D.adjoint (K.τ_cov g h)
  simp only [D.adjoint_comp, adjoint_tensorHom', K.KR.adj, K.KL.adj] at e
  exact e.symm

/-- The adjoint twist is covariant for the right grade projections. -/
theorem τ_cov_adjoint_right (g : K.KR.ι) :
    (K.KR.proj g ⊗ₘ 𝟙 K.KL.A.obj) ≫ D.adjoint K.τ = D.adjoint K.τ ≫ (𝟙 K.KL.A.obj ⊗ₘ K.KR.proj g) := by
  rw [← K.KL.sum, CategoryTheory.tensor_sum, CategoryTheory.sum_tensor, Preadditive.sum_comp,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun h _ => K.τ_cov_adjoint g h

/-- Tensor products of scalar multiples are scalar multiples. -/
theorem smul_tensor_smul {W X Y Z : C} (a b : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
    ← MonoidalCategory.tensorHom_def]

/-- **The graded host of the two strands** (Lemma 15.16). -/
def host : GradedHost D (K.KR.ι × K.KL.ι) where
  H := K.hostObj
  mul := K.hostMul
  unit := (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)
  proj := K.hostProj
  adj g := by simp only [hostProj, adjoint_tensorHom', K.KR.adj, K.KL.adj]
  orth g h := by
    simp only [hostProj, tensorHom_comp_tensorHom, K.KR.mul, K.KL.mul]
    by_cases e : g = h
    · subst e; simp
    · rw [ite_eq_right e]
      by_cases e1 : g.1 = h.1
      · have e2 : g.2 ≠ h.2 := fun e2 => e (Prod.ext e1 e2)
        rw [ite_eq_right e2, MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_zero,
          Limits.comp_zero]
      · rw [ite_eq_right e1, MonoidalCategory.tensorHom_def, MonoidalPreadditive.zero_whiskerRight,
          Limits.zero_comp]
  sum := by
    simp only [hostProj]
    rw [Fintype.sum_prod_type]
    simp_rw [← CategoryTheory.tensor_sum, ← CategoryTheory.sum_tensor, K.KR.sum, K.KL.sum,
      tensorHom_id, id_whiskerRight]
  fusion a b := by
    have nat := twist_natural K.τ (K.KR.proj a.1) (K.KL.proj a.2) (K.KR.proj b.1) (K.KL.proj b.2)
      (K.KR.proj b.1) (K.KL.proj a.2) (K.τ_cov b.1 a.2)
    simp only [hostProj, hostMul, Category.assoc]
    rw [← Category.assoc _ (twist _ _ _), nat]
    simp only [Category.assoc, tensorHom_comp_tensorHom]
    rw [Prod.fst_add, Prod.snd_add, K.KR.fusion_mul, K.KL.fusion_mul, ← Category.assoc _ (twist _ _ _),
      nat, Category.assoc, tensorHom_comp_tensorHom]
  unit_zero := by
    simp only [hostProj, Category.assoc, tensorHom_comp_tensorHom, Prod.fst_zero, Prod.snd_zero]
    rw [K.KR.positionGroup_spec.1, K.KL.positionGroup_spec.1, K.KR.unit_vac, K.KL.unit_vac]
  σ := ((K.KR.s : ℂ))⁻¹ * ((K.KL.s : ℂ))⁻¹
  column b := by
    have adjm : D.adjoint K.hostMul =
        (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
          twist K.KR.A.obj K.KL.A.obj (D.adjoint K.τ) := by
      simp only [hostMul, D.adjoint_comp, adjoint_tensorHom', twist_adjoint]
    rw [adjm]
    simp only [hostProj, Category.assoc]
    have w : (K.hostObj ◁ (K.KR.proj b.1 ⊗ₘ K.KL.proj b.2)) =
        ((𝟙 _ ⊗ₘ 𝟙 _) ⊗ₘ (K.KR.proj b.1 ⊗ₘ K.KL.proj b.2)) := by
      rw [tensorHom_id, id_whiskerRight, id_tensorHom]
    rw [w, ← Category.assoc (twist _ _ _), ← twist_natural (D.adjoint K.τ) (𝟙 _) (K.KR.proj b.1)
      (𝟙 _) (K.KL.proj b.2) (𝟙 _) (K.KR.proj b.1) (K.τ_cov_adjoint_right b.1)]
    simp only [Category.assoc, hostMul]
    rw [← Category.assoc (twist _ _ (D.adjoint K.τ)), twist_comp, K.τ_unitary, twist_id,
      Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      id_tensorHom, id_tensorHom, Category.assoc, Category.assoc, K.KR.exposedRight, K.KL.exposedRight, smul_tensor_smul,
      tensorHom_id, id_whiskerRight]

end CutStrands

/-- **A common unit component of the fine opening with its chart** (Lemma 15.16, Lemma 15.17): the two opened strands
with the passage `τ`, and the chart of their host read by
blocks over the points of the reference (`HostBlockChart`). -/
structure CutComponent (R : PositiveRead D) (B : Codes.BlockReading D) extends CutStrands R where
  chart : HostBlockChart B toCutStrands.host

namespace CutComponent

variable {R : PositiveRead D} {B : Codes.BlockReading D} (K : CutComponent R B)

end CutComponent

end SymPlGH.Evaluation.Odd.Fine
