module

public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The grades of one side on a component of the unit (Section 15, Step 4 of the grades)

On a component of the unit the opened strand of the fine classes of one side is a special dagger
Frobenius algebra `A` with the product `μ`, resolved by the self-adjoint orthogonal projections `Π_γ`
indexed by the numbers of the labels, one of them the number `vac` of `P_0` (`StrandComponent`).
The group law on the numbers is constructed from the closed reads (`StrandComponent.positionGroup`,
from `StrandComponent.exists_positionGroup`); it is not part of the data.

* `StrandComponent.fusion_gram`: the fusion rule `μ (Π_γ ⊗ Π_γ') μ^* = s⁻¹ Π_(γ+γ')`;
* `StrandComponent.existsUnique_grades`: **the numbers form an abelian group in exactly one way**
  such that the number of `P_0` is `0` and the fusion rule holds;
* `StrandComponent.unit_grade_zero`: the unit lies in the grade `0`;
* `StrandComponent.cup_opposite_grades`: the cup `μ^* 1` lies in the sum of the products of the parts
  of opposite grades, `(Π_γ ⊗ Π_γ') μ^* 1 = 0` unless `γ + γ' = 0`;
* `StrandComponent.gradeShift_group`: the shifts of the numbers by the grades are the image of an
  injective homomorphism from the grades into the permutations of the numbers;
* `StrandComponent.grades`: the five statements together.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ComponentGrades

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace StrandComponent

open SymPlGH.Evaluation.Odd.Fine.StrandComponent

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable (K : SymPlGH.Evaluation.Odd.Fine.StrandComponent R)

/-- The Gram of the split at two numbers is the product `μ (Π_a ⊗ Π_b) μ^*` for any group law. -/
theorem split_gram (a b : K.ι) :
    K.split a b ≫ D.adjoint (K.split a b) = D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul := by
  let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
  obtain ⟨h1, h2⟩ := tensor_proj_adjoint_idem K.proj K.adj K.mul a b
  simp only [split, D.adjoint_comp, h1, D.adjoint_adjoint, Category.assoc]
  rw [← Category.assoc (K.proj a ⊗ₘ K.proj b) (K.proj a ⊗ₘ K.proj b), h2]

/-- **The fusion rule** on a component: `μ (Π_a ⊗ Π_b) μ^* = s⁻¹ Π_(a+b)` for the constructed group
law. -/
theorem fusion_gram (a b : K.ι) :
    D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul = ((K.s : ℂ))⁻¹ • K.proj (a + b) := by
  rw [← split_gram K, (K.positionGroup_spec).2.2 a b]

/-- Distinct numbers have distinct projections. -/
theorem proj_injective : Function.Injective K.proj := by
  intro a b hab
  by_contra hne
  have h := K.mul a b
  rw [ite_eq_right hne, hab, K.mul b b, ite_eq_left rfl] at h
  exact K.proj_ne_zero b h

/-- **The grades of a side form an abelian group in exactly one way** such that the number of `P_0`
is `0` and the fusion rule `μ (Π_a ⊗ Π_b) μ^* = s⁻¹ Π_(a+b)` holds. -/
theorem existsUnique_grades : ∃! G : AddCommGroup K.ι,
    (@OfNat.ofNat K.ι 0 (@Zero.toOfNat0 K.ι G.toZero) = K.vac) ∧
      ∀ a b, D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul =
        ((K.s : ℂ))⁻¹ • K.proj (@HAdd.hAdd K.ι K.ι K.ι (@instHAdd K.ι G.toAdd) a b) := by
  refine ⟨K.positionGroup, ⟨(K.positionGroup_spec).1, (fusion_gram K)⟩, ?_⟩
  rintro G ⟨-, hG⟩
  have hs : ((K.s : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast K.s_pos.ne')
  refine AddCommGroup.ext ?_
  funext a b
  apply (proj_injective K)
  exact smul_right_injective _ hs ((hG a b).symm.trans ((fusion_gram K) a b))

/-- **The unit has the grade zero.** -/
theorem unit_grade_zero : K.A.unit ≫ K.proj 0 = K.A.unit := by
  rw [(K.positionGroup_spec).1]
  exact K.unit_vac

/-- **The cup lies in the sum of the products of the parts of opposite grades**:
`(Π_a ⊗ Π_b) μ^* 1 = 0` unless `a + b = 0`. -/
theorem cup_opposite_grades {a b : K.ι} (h : a + b ≠ 0) :
    (K.A.unit ≫ D.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj b) = 0 := by
  have e := (K.positionGroup_spec).2.1 a b
  rw [← (unit_grade_zero K), Category.assoc, Category.assoc]
  change K.A.unit ≫ K.proj 0 ≫ K.split a b = 0
  rw [← e, ← Category.assoc (K.proj 0), K.mul, ite_eq_right (fun e' => h e'.symm), Limits.zero_comp,
    Limits.comp_zero]

/-- The shift of the numbers by a grade. -/
def gradeShiftHom : Multiplicative K.ι →* Equiv.Perm K.ι where
  toFun g := Equiv.addRight (Multiplicative.toAdd g)
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    simp only [toAdd_mul, Equiv.coe_addRight, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [add_comm (Multiplicative.toAdd g), add_assoc]

/-- **The shifts by the grades form a group**: they are the image of an injective homomorphism from
the grades into the permutations of the numbers, the shift by `g` carrying `a` to `a + g`. -/
theorem gradeShift_group :
    ∃ φ : Multiplicative K.ι →* Equiv.Perm K.ι, Function.Injective φ ∧
      ∀ (g : K.ι) (a : K.ι), φ (Multiplicative.ofAdd g) a = a + g := by
  refine ⟨(gradeShiftHom K), ?_, fun g a => rfl⟩
  intro g h hgh
  have e := congrArg (fun σ : Equiv.Perm K.ι => σ 0) hgh
  simpa [gradeShiftHom] using e

/-- **The grades on a component of the unit** (Section 15, Step 4): the numbers of a side form an
abelian group in exactly one way with the number of `P_0` as `0` and the fusion rule; for this group
law the unit has the grade zero, the cup lies in the sum of the products of the parts of opposite
grades, and the shifts by the grades form a group of permutations of the numbers. -/
theorem grades :
    (∃! G : AddCommGroup K.ι,
      (@OfNat.ofNat K.ι 0 (@Zero.toOfNat0 K.ι G.toZero) = K.vac) ∧
        ∀ a b, D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul =
          ((K.s : ℂ))⁻¹ • K.proj (@HAdd.hAdd K.ι K.ι K.ι (@instHAdd K.ι G.toAdd) a b)) ∧
      (0 : K.ι) = K.vac ∧
      (∀ a b, D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul = ((K.s : ℂ))⁻¹ • K.proj (a + b)) ∧
      K.A.unit ≫ K.proj 0 = K.A.unit ∧
      (∀ a b : K.ι, a + b ≠ 0 → (K.A.unit ≫ D.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj b) = 0) ∧
      ∃ φ : Multiplicative K.ι →* Equiv.Perm K.ι, Function.Injective φ ∧
        ∀ (g : K.ι) (a : K.ι), φ (Multiplicative.ofAdd g) a = a + g :=
  ⟨(existsUnique_grades K), (K.positionGroup_spec).1, (fusion_gram K), (unit_grade_zero K),
    fun _ _ h => (cup_opposite_grades K) h, (gradeShift_group K)⟩

end StrandComponent

end SymPlGH.Paper.ComponentGrades
