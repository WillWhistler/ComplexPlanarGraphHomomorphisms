module

public import SymPlGH.Problem.TwoSorted.TwoSortedUnaryWedge
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Projective torsion of actual unary values

Pointwise powers come from repeated root identification. Finitely
many rays of actual unmarked unary gadgets force finite-order ratios
for every nowhere-zero unary read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.UnmarkedUnary

open SymPlGH SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- The empty wedge, an isolated root. -/
def isolated : UnmarkedUnary R side :=
  wedge (fun i : Empty => i.elim)

/-- The isolated unary has degree zero. -/
@[simp] theorem degree_isolated : (isolated (R := R) (side := side)).degree = 0 := by
  rw [isolated,degree_wedge]
  simp

/-- The isolated unary has value one. -/
@[simp] theorem value_isolated (x : Colour l r side) : (isolated (R := R)).value x = 1 := by
  rw [isolated,value_wedge]
  simp

/-- The wedge of two unaries at their roots. -/
def join (U V : UnmarkedUnary R side) : UnmarkedUnary R side :=
  wedge (fun i : Bool => if i then U else V)

/-- The degree of a joined unary gadget is the sum of the degrees. -/
theorem degree_join (U V : UnmarkedUnary R side) : (U.join V).degree = U.degree + V.degree := by
  rw [join,degree_wedge,Fintype.sum_bool]
  rfl

/-- The value of a joined unary gadget is the product of the values. -/
theorem value_join (U V : UnmarkedUnary R side) (x : Colour l r side) :
    (U.join V).value x = U.value x * V.value x := by
  rw [join,value_wedge,Fintype.prod_bool]
  rfl

/-- The wedge of `copies` copies of a unary. -/
def power (U : UnmarkedUnary R side) (copies : ℕ) : UnmarkedUnary R side :=
  wedge (fun _ : Fin copies => U)

/-- The actual shore reads form a pointwise submonoid. -/
def valueMonoid (R : ResiduePalette P) (side : Bool) : Submonoid (Colour l r side → P.field.K) where
  carrier := Set.range (fun U : UnmarkedUnary R side => U.value)
  one_mem' := ⟨isolated,funext value_isolated⟩
  mul_mem' := by
    rintro _ _ ⟨U,rfl⟩ ⟨V,rfl⟩
    exact ⟨U.join V,funext (U.value_join V)⟩

private def restrictToShore (side : Bool) :
    ((Fin 1 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] (Colour l r side → P.field.K) where
  toFun f x := f (fun _ => x.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finiteness of the actual unmarked unary ray set survives its
restriction to correctly typed colours. -/
theorem finite_valueMonoid_rays
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite) :
    ((valueMonoid R side).projectiveFrame P.field.K).Finite := by
  let restrict := restrictToShore (P := P) side
  apply ((finite.image (fun ray => ray.map restrict)).insert ⊥).subset
  rintro _ ⟨_,⟨U,rfl⟩,rfl⟩
  change projectiveRay P.field.K U.value ∈ _
  by_cases live : U.gadget.tensor = 0
  · have zero : U.value = 0 := by
      change restrict U.gadget.tensor = _
      rw [live,map_zero]
    rw [zero,projectiveRay_zero]
    exact Set.mem_insert _ _
  · apply Set.mem_insert_of_mem
    refine ⟨projectiveRay P.field.K U.gadget.tensor,?_,?_⟩
    · exact ⟨U.gadget.tensor,⟨U.gadget,U.unmarked,live,rfl⟩,rfl⟩
    · exact projectiveRay_map P.field.K restrict U.gadget.tensor

/-- Finitely many actual projective unary values give a common
positive scalar power of any nowhere-zero unary. -/
theorem exists_scalar_power_of_finite_unmarkedRays
    (finite : (unmarkedRays R (fun _ : Fin 1 => side)).Finite)
    (U : UnmarkedUnary R side) (nonzero : ∀ x, U.value x ≠ 0) :
    ∃ order : ℕ, 0 < order ∧ ∃ scale : P.field.K, scale ≠ 0 ∧ ∀ x, U.value x ^ order = scale := by
  have unit : IsUnit U.value := Pi.isUnit_iff.mpr (fun x => isUnit_iff_ne_zero.mpr (nonzero x))
  obtain ⟨order,positive,scale,power⟩ := (valueMonoid R side).exists_projective_torsion
    P.field.K (finite_valueMonoid_rays finite) ⟨U,rfl⟩ unit
  refine ⟨order,positive,scale.val,scale.ne_zero,fun x => ?_⟩
  simpa only [Pi.pow_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using
    congrFun power x

end SymPlGH.TwoSorted.UnmarkedUnary
