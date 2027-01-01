module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPivot

/-!
# Pullback and addition of Boolean mod-four quadratic phases

Local phase functions on ordered constraint ports pull back along the
port-to-variable map. Their sum is again a mod-four quadratic phase,
with the corresponding sum of polar forms.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped BigOperators

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- Pull a Boolean bilinear polar form back along a linear map. -/
noncomputable def BooleanModFourQuadratic.pullbackPolar
    (C : BilinForm (ZMod 2) V) (f : W →ₗ[ZMod 2] V) :
    BilinForm (ZMod 2) W := C.comp f f

/-- Pull a mod-four quadratic phase back along a linear map. -/
noncomputable def BooleanModFourQuadratic.pullback
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (f : W →ₗ[ZMod 2] V) :
    BooleanModFourQuadratic (pullbackPolar C f) where
  toFun x := Q (f x)
  polar x y := by
    simp only [map_add, Q.polar, pullbackPolar,
      LinearMap.BilinForm.comp_apply]

/-- The pullback of a quadratic form along `f` evaluates the form at `f x`. -/
@[simp] theorem BooleanModFourQuadratic.pullback_apply
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (f : W →ₗ[ZMod 2] V) (x : W) :
    Q.pullback f x = Q (f x) := rfl

/-- Sum two quadratic phases and their bilinear polar forms. -/
noncomputable def BooleanModFourQuadratic.add
    {C D : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (R : BooleanModFourQuadratic D) :
    BooleanModFourQuadratic (C + D) where
  toFun x := Q x + R x
  polar x y := by
    rw [Q.polar, R.polar]
    simp only [LinearMap.BilinForm.add_apply, evenLift_add]
    abel

/-- The sum of two mod-four quadratic phases is evaluated pointwise. -/
@[simp] theorem BooleanModFourQuadratic.add_apply
    {C D : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (R : BooleanModFourQuadratic D) (x : V) :
    Q.add R x = Q x + R x := rfl

/-- The even lift of a finite sum is the sum of the even lifts. -/
theorem evenLift_finset_sum
    {I : Type*} [DecidableEq I]
    (s : Finset I) (f : I → ZMod 2) :
    evenLift (∑ i ∈ s, f i) = ∑ i ∈ s, evenLift (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, evenLift_add, ih]

/-- Sum a finite family of quadratic phases on one Boolean carrier. -/
noncomputable def BooleanModFourQuadratic.finsetSum
    {I : Type*} [DecidableEq I]
    (s : Finset I)
    (C : I → BilinForm (ZMod 2) V)
    (Q : ∀ i, BooleanModFourQuadratic (C i)) :
    BooleanModFourQuadratic (∑ i ∈ s, C i) where
  toFun x := ∑ i ∈ s, Q i x
  polar x y := by
    simp only [LinearMap.BilinForm.sum_apply]
    simp_rw [(Q _).polar]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [evenLift_finset_sum]

/-- A finite sum of mod-four quadratic phases is evaluated pointwise. -/
@[simp] theorem BooleanModFourQuadratic.finsetSum_apply
    {I : Type*} [DecidableEq I]
    (s : Finset I)
    (C : I → BilinForm (ZMod 2) V)
    (Q : ∀ i, BooleanModFourQuadratic (C i)) (x : V) :
    finsetSum s C Q x = ∑ i ∈ s, Q i x := rfl

/-- A quadratic phase of an ordered finite vector sum consists of
the unary phases and one polar contribution for each earlier/later
pair. This form counts repeated input vectors as distinct positions. -/
theorem BooleanModFourQuadratic.rangeSum_expansion
    {C : BilinForm (ZMod 2) V}
    (Q : BooleanModFourQuadratic C)
    (vector : ℕ → V) (n : ℕ) :
    Q (∑ p ∈ Finset.range n, vector p) =
      (∑ p ∈ Finset.range n, Q (vector p)) +
        ∑ q ∈ Finset.range n,
          ∑ p ∈ Finset.range q,
            evenLift (C (vector p) (vector q)) := by
  induction n with
  | zero => simp [Q.map_zero]
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [Q.polar, ih]
      have hpolar :
          C (∑ p ∈ Finset.range n, vector p) (vector n) =
            ∑ p ∈ Finset.range n, C (vector p) (vector n) := by
        simp
      rw [hpolar, evenLift_finset_sum]
      abel

end SymPlGH.Core
