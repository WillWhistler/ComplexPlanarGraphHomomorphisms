module

public import SymPlGH.Problem.Directed.DirectedCubePathPolynomial
public import SymPlGH.Problem.IntervalMaximalPhase

/-!
# Counting a Boolean interval

The differing coordinates are free and the agreeing coordinates are
fixed. Changing one of the differing coordinates partitions the
interval and reduces the number of free coordinates by one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ}

/-- The coordinates where two cube points differ. -/
def cubeDifferences (x y : Cube d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => x i ≠ y i)

/-- A coordinate is a difference of two cube points exactly when they differ there. -/
@[simp] theorem mem_cubeDifferences {x y : Cube d} {i : Fin d} :
    i ∈ cubeDifferences x y ↔ x i ≠ y i := by
  simp [cubeDifferences]

/-- The interval between two cube points has `2^k` points, `k` the number of differences. -/
theorem cubeInterval_card (x y : Cube d) :
    (cubeInterval x y).card = 2 ^ (cubeDifferences x y).card := by
  let e : cubeInterval x y ≃ (cubeDifferences x y → Bool) :=
    { toFun := fun z i => z.val i.val
      invFun := fun a => ⟨fun i => if h : i ∈ cubeDifferences x y then a ⟨i, h⟩ else x i, by
        apply mem_cubeInterval.mpr
        intro i
        by_cases h : i ∈ cubeDifferences x y
        · have diff := mem_cubeDifferences.mp h
          simp only [dite_eq_left h]
          cases hx : x i <;> cases hy : y i <;> cases a ⟨i, h⟩ <;> simp_all
        · exact Or.inl (dite_eq_right h)⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext i
        change (if h : i ∈ cubeDifferences x y then z.val i else x i) = z.val i
        by_cases h : i ∈ cubeDifferences x y
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]
          have agree := not_ne_iff.mp (fun ne => h (mem_cubeDifferences.mpr ne))
          exact ((mem_cubeInterval.mp z.property i).elim id (fun hy => hy.trans agree.symm)).symm
      right_inv := by
        intro a
        funext i
        simp [i.property] }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] using Fintype.card_congr e

/-- Updating `x` at a coordinate to agree with `y` removes that coordinate from the differences. -/
theorem cubeDifferences_update (x y : Cube d) (j : Fin d) :
    cubeDifferences (Function.update x j (y j)) y = (cubeDifferences x y).erase j := by
  ext i
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

/-- The weighted distance between distinct cube points with positive weights is positive. -/
theorem cubeWeightDistance_pos_of_ne (weights : Fin d → ℕ) (positive : ∀ j, 0 < weights j)
    {x y : Cube d} (distinct : x ≠ y) : 0 < cubeWeightDistance weights x y := by
  obtain ⟨j, different⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact distinct (funext h)
  have bound := Finset.single_le_sum
    (f := fun i : Fin d => if x i = y i then 0 else weights i)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [ite_eq_right different] at bound
  exact (positive j).trans_le bound

end SymPlGH.TwoSorted
