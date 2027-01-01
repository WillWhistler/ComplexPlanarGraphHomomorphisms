module

public import SymPlGH.Evaluation.Odd.Structure.PointSubalgebra
public import SymPlGH.Evaluation.Odd.Structure.PointConjugate
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# The minimal idempotents of the points of a range Frobenius algebra (Lemmas 15.17 and 15.16)

Lemma 15.17 (`J` and the grade code are special dagger Frobenius algebras on the range of a
projection; the diagonal ideals are spanned by the splits of the units in the grades), Lemma 15.16.

A range Frobenius algebra `B` on `H` is unital only on its range: `λ⁻¹ (η ⊗ 1) m = e`. On a space `P` of points of the
range the unit is two-sided (`RangeFrobenius.ptMul_unit_left`, `ptMul_unit_right`). So:

* `RangePointLaws`, `exists_point_idempotents_range`: the minimal idempotents of a commutative product-closed space of
  points on which the unit is two-sided, without nonzero square-zero points;
* `eq_zero_of_normal_range`, `adjoint_ptAct_range`, `red_on_range`: a definite dagger and the conjugate points
  `η L_x†` in `P` give the absence of nonzero square-zero points;
* `RangeFrobenius.exists_grade_idempotents`: **a finite-dimensional space `P` of points of the range of `B`
  containing the unit, closed under the product and under the conjugate points, and commutative, has minimal
  idempotents summing to the unit**, for a definite dagger: the grade points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A : S} (m : A ⊗ A ⟶ A) (η : 𝟙_ S ⟶ A)

/-- The product with the unit on the left is the left unit map. -/
theorem ptMul_unit_left_eq (x : 𝟙_ S ⟶ A) : ptMul m η x = x ≫ (λ_ A).inv ≫ (η ▷ A) ≫ m := by
  unfold ptMul
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]

/-- The product with the unit on the right is the right unit map. -/
theorem ptMul_unit_right_eq (x : 𝟙_ S ⟶ A) : ptMul m x η = x ≫ (ρ_ A).inv ≫ (A ◁ η) ≫ m := by
  unfold ptMul
  rw [MonoidalCategory.tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]

/-- **The laws of a space of points of a range**: the product is associative, `P` contains the unit, is closed under
the product, the product is commutative on `P`, and the unit is a two-sided unit on `P`. -/
structure RangePointLaws (P : Submodule ℂ (𝟙_ S ⟶ A)) : Prop where
  assoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m
  mem_unit : η ∈ P
  mem_mul : ∀ x ∈ P, ∀ y ∈ P, ptMul m x y ∈ P
  comm : ∀ x ∈ P, ∀ y ∈ P, ptMul m x y = ptMul m y x
  one_mul : ∀ x ∈ P, ptMul m η x = x
  mul_one : ∀ x ∈ P, ptMul m x η = x

/-- **The algebra of a space of points of a range.** -/
def RangePoints (P : Submodule ℂ (𝟙_ S ⟶ A)) (_m : A ⊗ A ⟶ A) (_η : 𝟙_ S ⟶ A) : Type v := P

namespace RangePoints

variable {P : Submodule ℂ (𝟙_ S ⟶ A)}

instance : AddCommGroup (RangePoints P m η) := inferInstanceAs (AddCommGroup P)

instance : Module ℂ (RangePoints P m η) := inferInstanceAs (Module ℂ P)

variable {m η}

/-- The point of an element. -/
def val (x : RangePoints P m η) : 𝟙_ S ⟶ A := Subtype.val (show P from x)

/-- Elements of the range points lie in `P`. -/
theorem val_mem (x : RangePoints P m η) : x.val ∈ P := Subtype.property (show P from x)

/-- Range points are determined by their values. -/
theorem ext {x y : RangePoints P m η} (h : x.val = y.val) : x = y := Subtype.ext h

variable [hL : Fact (RangePointLaws m η P)]

/-- **The commutative ring of a space of points of a range.** -/
instance commRing : CommRing (RangePoints P m η) :=
  { (inferInstance : AddCommGroup (RangePoints P m η)) with
    mul := fun x y => (⟨ptMul m x.val y.val, hL.out.mem_mul _ x.val_mem _ y.val_mem⟩ : P)
    one := (⟨η, hL.out.mem_unit⟩ : P)
    mul_assoc := fun x y z => ext (ptMul_assoc hL.out.assoc x.val y.val z.val)
    one_mul := fun x => ext (hL.out.one_mul _ x.val_mem)
    mul_one := fun x => ext (hL.out.mul_one _ x.val_mem)
    left_distrib := fun x y z => ext (ptMul_add_right x.val y.val z.val)
    right_distrib := fun x y z => ext (ptMul_add_left x.val y.val z.val)
    zero_mul := fun x => ext (ptMul_zero_left x.val)
    mul_zero := fun x => ext (ptMul_zero_right x.val)
    mul_comm := fun x y => ext (hL.out.comm _ x.val_mem _ y.val_mem) }

/-- **The complex algebra of a space of points of a range.** -/
instance algebra : Algebra ℂ (RangePoints P m η) :=
  Algebra.ofModule (fun c x y => ext (ptMul_smul_left c x.val y.val))
    (fun c x y => ext (ptMul_smul_right c x.val y.val))

end RangePoints

/-- **A commutative product-closed space of points on which the unit is two-sided, without nonzero square-zero
points, of finite dimension, has minimal idempotents summing to the unit.** -/
theorem exists_point_idempotents_range {P : Submodule ℂ (𝟙_ S ⟶ A)} (L : RangePointLaws m η P)
    (hred : ∀ x ∈ P, ptMul m x x = 0 → x = 0) [FiniteDimensional ℂ P] :
    ∃ (k : ℕ) (e : Fin k → (𝟙_ S ⟶ A)), (∀ i, e i ∈ P) ∧ ∑ i, e i = η ∧
      (∀ i j, i ≠ j → ptMul m (e i) (e j) = 0) ∧ (∀ i, ptMul m (e i) (e i) = e i) ∧ (∀ i, e i ≠ 0) ∧
      ∀ i, ∀ x ∈ P, ∃ c : ℂ, ptMul m (e i) x = c • e i := by
  have : Fact (RangePointLaws m η P) := ⟨L⟩
  have : FiniteDimensional ℂ (RangePoints P m η) := inferInstanceAs (FiniteDimensional ℂ P)
  have : IsReduced (RangePoints P m η) := (isReduced_iff_pow_one_lt 2 (by norm_num)).2 fun x hx => by
    rw [pow_two] at hx
    exact RangePoints.ext (hred x.val x.val_mem (congrArg RangePoints.val hx))
  obtain ⟨k, e, hcoi, hne, hmin⟩ := exists_minimal_idempotents (RangePoints P m η)
  have hval : ∀ (s : Finset (Fin k)), (∑ i ∈ s, e i).val = ∑ i ∈ s, (e i).val := fun s =>
    map_sum (AddMonoidHom.mk' (fun x : RangePoints P m η => x.val) (fun _ _ => rfl)) e s
  refine ⟨k, fun i => (e i).val, fun i => (e i).val_mem, ?_,
    fun i j hij => congrArg RangePoints.val (hcoi.ortho hij), fun i => congrArg RangePoints.val (hcoi.idem i),
    fun i hi => hne i (RangePoints.ext hi), fun i x hx => ?_⟩
  · rw [← hval, hcoi.complete]
    rfl
  · obtain ⟨c, hc⟩ := hmin i (⟨x, hx⟩ : P)
    exact ⟨c, congrArg RangePoints.val hc⟩

variable (D : MonoidalDagger S)

/-- **A point with a normal left multiplication and zero square is zero**, for a definite dagger and a point fixed by
the right unit. -/
theorem eq_zero_of_normal_range (hassoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m)
    (hdef : ∀ f : A ⟶ A, f ≫ D.adjoint f = 0 → f = 0) {x : 𝟙_ S ⟶ A} (hxη : ptMul m x η = x)
    (hn : ptAct m x ≫ D.adjoint (ptAct m x) = D.adjoint (ptAct m x) ≫ ptAct m x)
    (h : ptMul m x x = 0) : x = 0 := by
  have hLL : ptAct m x ≫ ptAct m x = 0 := by
    rw [← ptAct_ptMul m m hassoc, h, ptAct_zero]
  have hN : (ptAct m x ≫ D.adjoint (ptAct m x)) ≫ D.adjoint (ptAct m x ≫ D.adjoint (ptAct m x)) = 0 := by
    rw [D.adjoint_comp, D.adjoint_adjoint]
    calc (ptAct m x ≫ D.adjoint (ptAct m x)) ≫ ptAct m x ≫ D.adjoint (ptAct m x)
        = ptAct m x ≫ (D.adjoint (ptAct m x) ≫ ptAct m x) ≫ D.adjoint (ptAct m x) := by
          simp only [Category.assoc]
      _ = ptAct m x ≫ (ptAct m x ≫ D.adjoint (ptAct m x)) ≫ D.adjoint (ptAct m x) := by rw [hn]
      _ = (ptAct m x ≫ ptAct m x) ≫ D.adjoint (ptAct m x) ≫ D.adjoint (ptAct m x) := by
          simp only [Category.assoc]
      _ = 0 := by rw [hLL, Limits.zero_comp]
  have hL : ptAct m x = 0 := hdef _ (hdef _ hN)
  have hu : η ≫ ptAct m x = x := by
    conv_rhs => rw [← hxη]
    unfold ptAct ptMul
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (𝟙_ S ◁ η),
      ← MonoidalCategory.tensorHom_def']
  rw [← hu, hL, Limits.comp_zero]

/-- **The adjoint of a left multiplication is the left multiplication of the conjugate point** `η L_x†`, for a
product with the Frobenius law, unital onto a self-adjoint projection `e` that the product lands in. -/
theorem adjoint_ptAct_range {e : A ⟶ A} (hunitL : (λ_ A).inv ≫ (η ▷ A) ≫ m = e) (hme : m ≫ e = m)
    (hea : D.adjoint e = e) (hfrob : (A ◁ D.adjoint m) ≫ (α_ A A A).inv ≫ (m ▷ A) = m ≫ D.adjoint m)
    (x : 𝟙_ S ⟶ A) : D.adjoint (ptAct m x) = ptAct m (η ≫ D.adjoint (ptAct m x)) := by
  have hr := adjoint_ptAct_rightLinear m D hfrob x
  have hLe : ptAct m x ≫ e = ptAct m x := by
    unfold ptAct
    simp only [Category.assoc, hme]
  have he : e ≫ D.adjoint (ptAct m x) = D.adjoint (ptAct m x) := by
    have h := congrArg D.adjoint hLe
    rwa [D.adjoint_comp, hea] at h
  generalize D.adjoint (ptAct m x) = f at hr he ⊢
  show f = (λ_ A).inv ≫ ((η ≫ f) ▷ A) ≫ m
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hr, ← Category.assoc (η ▷ A), ← Category.assoc, hunitL,
    he]

/-- **No nonzero square-zero point on a commutative space of points of a range closed under the conjugate points**,
for a definite dagger and a product with the Frobenius law. -/
theorem red_on_range {e : A ⟶ A} (hassoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m)
    (hunitL : (λ_ A).inv ≫ (η ▷ A) ≫ m = e) (hme : m ≫ e = m) (hea : D.adjoint e = e)
    (hfrob : (A ◁ D.adjoint m) ≫ (α_ A A A).inv ≫ (m ▷ A) = m ≫ D.adjoint m)
    (hdef : ∀ f : A ⟶ A, f ≫ D.adjoint f = 0 → f = 0) {P : Submodule ℂ (𝟙_ S ⟶ A)}
    (hcomm : ∀ x ∈ P, ∀ y ∈ P, ptMul m x y = ptMul m y x) (hone : ∀ x ∈ P, ptMul m x η = x)
    (hstar : ∀ x ∈ P, η ≫ D.adjoint (ptAct m x) ∈ P) :
    ∀ x ∈ P, ptMul m x x = 0 → x = 0 := by
  intro x hx h
  have hy := adjoint_ptAct_range m η D hunitL hme hea hfrob x
  exact eq_zero_of_normal_range m η D hassoc hdef (hone x hx)
    (normal_of_adjoint_point m D hassoc hy (hcomm x hx _ (hstar x hx))) h

namespace RangeFrobenius

variable {D} {H : S} (B : RangeFrobenius D H)

/-- On the range, the unit of a range Frobenius algebra is a left unit. -/
theorem ptMul_unit_left {x : 𝟙_ S ⟶ H} (hx : x ≫ B.e = x) : ptMul B.mul B.unit x = x := by
  rw [ptMul_unit_left_eq, B.unit_mul, hx]

/-- On the range, the unit of a range Frobenius algebra is a right unit. -/
theorem ptMul_unit_right {x : 𝟙_ S ⟶ H} (hx : x ≫ B.e = x) : ptMul B.mul x B.unit = x := by
  rw [ptMul_unit_right_eq, B.mul_unit, hx]

/-- **The grade points of a range Frobenius algebra**: a finite-dimensional space `P` of points of the range,
containing the unit, closed under the product and under the conjugate points `η L_x†`, and commutative, has minimal
idempotents summing to the unit, for a definite dagger. -/
theorem exists_grade_idempotents {P : Submodule ℂ (𝟙_ S ⟶ H)} (hP : ∀ x ∈ P, x ≫ B.e = x) (hu : B.unit ∈ P)
    (hmul : ∀ x ∈ P, ∀ y ∈ P, ptMul B.mul x y ∈ P) (hcomm : ∀ x ∈ P, ∀ y ∈ P, ptMul B.mul x y = ptMul B.mul y x)
    (hstar : ∀ x ∈ P, B.unit ≫ D.adjoint (ptAct B.mul x) ∈ P)
    (hdef : ∀ f : H ⟶ H, f ≫ D.adjoint f = 0 → f = 0) [FiniteDimensional ℂ P] :
    ∃ (k : ℕ) (e : Fin k → (𝟙_ S ⟶ H)), (∀ i, e i ∈ P) ∧ ∑ i, e i = B.unit ∧
      (∀ i j, i ≠ j → ptMul B.mul (e i) (e j) = 0) ∧ (∀ i, ptMul B.mul (e i) (e i) = e i) ∧ (∀ i, e i ≠ 0) ∧
      ∀ i, ∀ x ∈ P, ∃ c : ℂ, ptMul B.mul (e i) x = c • e i := by
  have L : RangePointLaws B.mul B.unit P :=
    ⟨B.mul_assoc, hu, hmul, hcomm, fun x hx => B.ptMul_unit_left (hP x hx),
      fun x hx => B.ptMul_unit_right (hP x hx)⟩
  exact exists_point_idempotents_range B.mul B.unit L
    (red_on_range B.mul B.unit D B.mul_assoc B.unit_mul B.mul_proj B.e_adj B.frobenius hdef hcomm
      (fun x hx => B.ptMul_unit_right (hP x hx)) hstar)

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
