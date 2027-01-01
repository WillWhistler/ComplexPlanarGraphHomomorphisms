module

public import SymPlGH.Problem.Ising.IsingTensorInverse

/-!
# Deleting trivial coordinates of an Ising tensor

A parameter equal to one contributes a constant factor. Keeping
the other coordinates gives the exact same kernel, and every
assignment of the retained bits extends to a full assignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators

variable {K : Type} [Field K] {d : ℕ}

/-- The coordinates with parameter different from one. -/
abbrev ActiveIsingAxes (a : Fin d → K) := {i : Fin d // a i ≠ 1}

/-- A numbering of the active coordinates. -/
def activeIsingAxis (a : Fin d → K) :
    Fin (Fintype.card (ActiveIsingAxes a)) ≃ ActiveIsingAxes a :=
  (Fintype.equivFin _).symm

/-- The parameter of an active coordinate. -/
def isingActiveParameter (a : Fin d → K) (i : Fin (Fintype.card (ActiveIsingAxes a))) : K :=
  a (activeIsingAxis a i).val

/-- The restriction of a cube point to the active coordinates. -/
def isingActiveSite (a : Fin d → K) (x : Cube d) : Cube (Fintype.card (ActiveIsingAxes a)) :=
  fun i => x (activeIsingAxis a i).val

/-- The active site map is surjective. -/
theorem isingActiveSite_surjective (a : Fin d → K) : Function.Surjective (isingActiveSite a) := by
  intro x
  refine ⟨fun j => if h : a j ≠ 1 then x ((activeIsingAxis a).symm ⟨j,h⟩) else false, ?_⟩
  funext j
  change (if h : a (activeIsingAxis a j).val ≠ 1
    then x ((activeIsingAxis a).symm ⟨(activeIsingAxis a j).val,h⟩) else false) = x j
  rw [dite_eq_left (activeIsingAxis a j).property]
  exact congrArg x ((activeIsingAxis a).symm_apply_apply j)

/-- Delete coordinates where both the reference and the read parameter equal one. -/
theorem cubeCoordinateProduct_eq_keepActive (a b : Fin d → K)
    (keep : ∀ i, a i = 1 → b i = 1) (x y : Cube d) :
    cubeCoordinateProduct b x y =
      cubeCoordinateProduct (fun i => b (activeIsingAxis a i).val)
        (isingActiveSite a x) (isingActiveSite a y) := by
  unfold cubeCoordinateProduct
  let factor (i : Fin d) := if x i = y i then (1 : K) else b i
  calc
    (∏ i, factor i) = ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 1), factor i := by
      symm
      apply Finset.prod_filter_of_ne
      intro i _ different equal
      exact different (by simp [factor, keep i equal])
    _ = ∏ i : ActiveIsingAxes a, factor i.val := by
      simpa only [Finset.subtype_univ] using
        (Finset.prod_subtype_eq_prod_filter (s := Finset.univ) (p := fun j => a j ≠ 1) factor).symm
    _ = _ := ((activeIsingAxis a).prod_comp (fun i => factor i.val)).symm

/-- The coordinate product equals the product over the active coordinates. -/
theorem cubeCoordinateProduct_eq_active (a : Fin d → K) (x y : Cube d) :
    cubeCoordinateProduct a x y =
      cubeCoordinateProduct (isingActiveParameter a) (isingActiveSite a x) (isingActiveSite a y) :=
  cubeCoordinateProduct_eq_keepActive a a (fun _ same => same) x y

end SymPlGH.TwoSorted
