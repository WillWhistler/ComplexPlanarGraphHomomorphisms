module

public import SymPlGH.Problem.Ising.IsingActiveCoordinates

/-!
# Nonzero uniform column sums force all active grid sites

A component with constant nonzero column sums cannot have a
minus-one parameter. On the active grid the inverse forces the
aggregated component weights to be equal and nonzero. Consequently
each grid site occurs. If two classes at the same site are
proportional within the component, every site occurs exactly once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K] {d : ℕ}

private theorem isingAggregatedWeights_eq_constant (a : Fin d → K)
    (notOne : ∀ j, a j ≠ 1) (notMinusOne : ∀ j, a j ≠ -1)
    (w : Cube d → K) (total : K)
    (columns : ∀ y, (∑ x, w x * cubeCoordinateProduct a x y) = total) :
    ∀ x, w x = total / ∏ j, (1 + a j) := by
  let M := Matrix.of (cubeCoordinateProduct a)
  have invertible : IsUnit M := cubeCoordinateProduct_matrix_isUnit a
    (fun j => sq_ne_one_iff.mpr ⟨notOne j, notMinusOne j⟩)
  have factor : (∏ j, (1+a j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by
      intro zero
      exact notMinusOne j (eq_neg_of_add_eq_zero_right zero))
  have current : M *ᵥ w = fun _ => total := by
    funext y
    rw [← columns y]
    change (∑ x, cubeCoordinateProduct a y x * w x) = ∑ x, w x * cubeCoordinateProduct a x y
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_comm]
    congr 1
    unfold cubeCoordinateProduct
    apply Finset.prod_congr rfl
    intro j _
    by_cases equal : x j = y j
    · simp only [equal]
    · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal)]
  have readConstant : M *ᵥ (fun _ => total / ∏ j, (1 + a j)) = fun _ => total := by
    funext y
    change (∑ x, cubeCoordinateProduct a y x * (total / ∏ j, (1 + a j))) = total
    rw [← Finset.sum_mul, cubeCoordinateProduct_sum_right]
    exact mul_div_cancel₀ _ factor
  have eq := (Matrix.mulVec_injective_iff_isUnit.mpr invertible) (current.trans readConstant.symm)
  exact congrFun eq

/-- With uniform nonzero column sums, every active site is the active site of some listed site. -/
theorem isingActiveSite_surjective_of_uniformColumnSums [CharZero K]
    {L : Type} [Fintype L] (a : Fin d → K) (site : L → Cube d) (weight : L → K)
    (total : K) (nonzero : total ≠ 0)
    (columns : ∀ y : Cube d, (∑ l, weight l * cubeCoordinateProduct a (site l) y) = total) :
    Function.Surjective (isingActiveSite a ∘ site) := by
  let S := Cube (Fintype.card (ActiveIsingAxes a))
  let tag : L → S := isingActiveSite a ∘ site
  let p := isingActiveParameter a
  have notOne (j) : p j ≠ 1 := (activeIsingAxis a j).property
  have notMinusOne (j) : p j ≠ -1 :=
    isingParameter_ne_neg_one_of_constant_columns a site total nonzero weight columns _
  let w (x : S) := ∑ l : {l : L // tag l = x}, weight l.val
  have aggregate (y : S) : (∑ x : S, w x * cubeCoordinateProduct p x y) = total := by
    obtain ⟨z,rfl⟩ := isingActiveSite_surjective a y
    calc
      _ = ∑ l : L, weight l * cubeCoordinateProduct p (tag l) (isingActiveSite a z) := by
        rw [← Fintype.sum_fiberwise tag]
        apply Finset.sum_congr rfl
        intro x _
        rw [show w x = ∑ l : {l : L // tag l = x}, weight l.val from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by rw [l.property]
      _ = total := by simpa only [cubeCoordinateProduct_eq_active a, tag, p, Function.comp_apply] using columns z
  have constant := isingAggregatedWeights_eq_constant p notOne notMinusOne w total aggregate
  intro x
  by_contra absent
  let : IsEmpty {l : L // tag l = x} := ⟨fun l => absent ⟨l.val,l.property⟩⟩
  have impossible := constant x
  change (∑ l : {l : L // tag l = x}, weight l.val) = _ at impossible
  rw [Finset.sum_of_isEmpty] at impossible
  have factor : (∏ j, (1+p j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by
      intro zero
      exact notMinusOne j (eq_neg_of_add_eq_zero_right zero))
  exact (div_ne_zero nonzero factor) impossible.symm

end SymPlGH.TwoSorted
