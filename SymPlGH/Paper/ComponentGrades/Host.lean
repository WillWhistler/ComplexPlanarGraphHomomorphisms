module

public import SymPlGH.Evaluation.Odd.Fine.CutBlockLoops
public import SymPlGH.Paper.ComponentGrades.Strand

/-!
# The doubled wire on a component of the unit is graded by the grades of the two sides

At a component of the unit the two opened strands of the fine classes, `A_R` and `A_L`, with the
unitary passage `τ` of `A_L` through `A_R` keeping the numbers of both sides, form a cut
(`CutStrands`). Its host `A_R ⊗ A_L`, with the product through `τ`, is the doubled wire; its part of
grade `(γ_R, γ_L)` is cut out by `Π_(γ_R) ⊗ Π_(γ_L)` (`CutStrands.hostProj`). The grading group is the
product of the two groups of grades, each constructed on its side and unique
(`StrandComponent.existsUnique_grades`).

* `CutStrands.host_gram`: the product restricted to the parts of grades `g` and `h` is a positive
  multiple of a coisometry onto the part of grade `g + h`:
  `μ (Π_g ⊗ Π_h) μ^* = (s_R s_L)⁻¹ Π_(g+h)`;
* `CutStrands.doubledWire_graded`: **the doubled wire is graded by the grading group**: the grading
  group is the product of the two groups of grades, each the only group law with the fusion rule;
  the projections onto the parts are self-adjoint, orthogonal and sum to the identity; the product
  carries the parts of grades `g` and `h` into the part of grade `g + h` and is there a positive
  multiple of a coisometry; the part of grade `0` is cut out by the projections onto `P_0` of the two
  sides and contains the unit; the cup lies in the sum of the products of parts of opposite grades;
  and the passage in the middle keeps the grades of both its factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ComponentGrades

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

namespace CutStrands

variable (K : SymPlGH.Evaluation.Odd.Fine.CutStrands R)

/-- **The product of the doubled wire is a positive multiple of a coisometry on each pair of
parts**: `μ (Π_g ⊗ Π_h) μ^* = (s_R s_L)⁻¹ Π_(g+h)`, from the fusion rules of the two sides and the
unitarity of the passage in the middle, which keeps the grades. -/
theorem host_gram (a b : K.KR.ι × K.KL.ι) :
    D.adjoint K.hostMul ≫ (K.hostProj a ⊗ₘ K.hostProj b) ≫ K.hostMul =
      (((K.KR.s : ℂ))⁻¹ * ((K.KL.s : ℂ))⁻¹) • K.hostProj (a + b) := by
  have adjm : D.adjoint K.hostMul =
      (D.adjoint K.KR.A.mul ⊗ₘ D.adjoint K.KL.A.mul) ≫
        twist K.KR.A.obj K.KL.A.obj (D.adjoint K.τ) := by
    simp only [SymPlGH.Evaluation.Odd.Fine.CutStrands.hostMul, D.adjoint_comp, adjoint_tensorHom',
      twist_adjoint]
  have nat := twist_natural (D.adjoint K.τ) (K.KR.proj a.1) (K.KR.proj b.1) (K.KL.proj a.2)
    (K.KL.proj b.2) (K.KL.proj a.2) (K.KR.proj b.1) (K.τ_cov_adjoint b.1 a.2)
  rw [adjm]
  simp only [SymPlGH.Evaluation.Odd.Fine.CutStrands.hostProj,
    SymPlGH.Evaluation.Odd.Fine.CutStrands.hostMul, Category.assoc]
  rw [← Category.assoc (twist _ _ (D.adjoint K.τ)), ← nat]
  simp only [Category.assoc]
  rw [← Category.assoc (twist _ _ (D.adjoint K.τ)), twist_comp, K.τ_unitary, twist_id,
    Category.id_comp, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc, StrandComponent.fusion_gram K.KR, StrandComponent.fusion_gram K.KL,
    SymPlGH.Evaluation.Odd.Fine.CutStrands.smul_tensor_smul, Prod.fst_add, Prod.snd_add]

/-- **The doubled wire on a component of the unit is graded by the grading group** (Section 15,
Step 2 of the pieces). -/
theorem doubledWire_graded :
    (∃! G : AddCommGroup K.KR.ι,
      (@OfNat.ofNat K.KR.ι 0 (@Zero.toOfNat0 K.KR.ι G.toZero) = K.KR.vac) ∧
        ∀ a b, D.adjoint K.KR.A.mul ≫ (K.KR.proj a ⊗ₘ K.KR.proj b) ≫ K.KR.A.mul =
          ((K.KR.s : ℂ))⁻¹ • K.KR.proj (@HAdd.hAdd K.KR.ι K.KR.ι K.KR.ι (@instHAdd K.KR.ι G.toAdd) a b)) ∧
      (∃! G : AddCommGroup K.KL.ι,
      (@OfNat.ofNat K.KL.ι 0 (@Zero.toOfNat0 K.KL.ι G.toZero) = K.KL.vac) ∧
        ∀ a b, D.adjoint K.KL.A.mul ≫ (K.KL.proj a ⊗ₘ K.KL.proj b) ≫ K.KL.A.mul =
          ((K.KL.s : ℂ))⁻¹ • K.KL.proj (@HAdd.hAdd K.KL.ι K.KL.ι K.KL.ι (@instHAdd K.KL.ι G.toAdd) a b)) ∧
      (∀ g, D.adjoint (K.hostProj g) = K.hostProj g) ∧
      (∀ g h, K.hostProj g ≫ K.hostProj h = if g = h then K.hostProj g else 0) ∧
      ∑ g, K.hostProj g = 𝟙 K.hostObj ∧
      (∀ g h, (K.hostProj g ⊗ₘ K.hostProj h) ≫ K.hostMul ≫ K.hostProj (g + h) =
        (K.hostProj g ⊗ₘ K.hostProj h) ≫ K.hostMul) ∧
      (∀ g h, D.adjoint K.hostMul ≫ (K.hostProj g ⊗ₘ K.hostProj h) ≫ K.hostMul =
        (((K.KR.s : ℂ))⁻¹ * ((K.KL.s : ℂ))⁻¹) • K.hostProj (g + h)) ∧
      K.hostProj 0 = K.KR.proj K.KR.vac ⊗ₘ K.KL.proj K.KL.vac ∧
      ((λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit)) ≫ K.hostProj 0 =
        (λ_ (𝟙_ C)).inv ≫ (K.KR.A.unit ⊗ₘ K.KL.A.unit) ∧
      (∀ g h : K.KR.ι × K.KL.ι, g + h ≠ 0 → K.host.cup ≫ (K.hostProj g ⊗ₘ K.hostProj h) = 0) ∧
      ∀ (g : K.KR.ι) (h : K.KL.ι), (K.KL.proj h ⊗ₘ K.KR.proj g) ≫ K.τ = K.τ ≫ (K.KR.proj g ⊗ₘ K.KL.proj h) :=
  ⟨StrandComponent.existsUnique_grades K.KR, StrandComponent.existsUnique_grades K.KL,
    K.hostProj_adjoint, K.host.orth, K.host.sum, K.hostProj_fusion, host_gram K, K.hostProj_zero,
    K.hostUnit_proj_zero, fun _ _ h => K.host.cup_proj_zero h, K.τ_cov⟩

end CutStrands

end SymPlGH.Paper.ComponentGrades
