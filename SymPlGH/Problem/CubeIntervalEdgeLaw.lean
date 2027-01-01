module

public import SymPlGH.Problem.ConjugateBridgeIntervalExpansion
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Edge quotients of interval-product tables

For a symmetric cube table with nonzero entries, the four interval
identities on a square give equal squared quotients on opposite
edges. Connectivity by coordinate flips then gives one quotient
per coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ}

/-- Flipping two distinct coordinates of `x` in turn, the intermediate point lies in the cube
    interval between `x` and the final point. -/
theorem cubeWithin_twoFlips (x : Cube d) (i j : Fin d) (different : i ≠ j) :
    InCubeInterval x (cubeFlip x i) (cubeFlip (cubeFlip x i) j) := by
  intro k
  by_cases same : k = j
  · subst k
    exact Or.inl (cubeFlip_away x i j (Ne.symm different))
  · exact Or.inr (cubeFlip_away (cubeFlip x i) j k same).symm

/-- A function invariant under coordinate flips is constant on the cube. -/
theorem cubeFunction_eq_of_flips {V : Type} (f : Cube d → V)
    (invariant : ∀ (x : Cube d) (j : Fin d), f x = f (cubeFlip x j))
    (x y : Cube d) : f x = f y := by
  have equal (n : ℕ) (u v : Cube d) (card : (cubeDifferences u v).card = n) : f u = f v := by
    induction n using Nat.strong_induction_on generalizing u v with
    | ind n smaller =>
      by_cases same : u = v
      · rw [same]
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
        by_contra! no
        exact same (funext no)
      have update : Function.update u j (v j) = cubeFlip u j := by
        funext k
        by_cases same : k = j
        · subst k
          rw [Function.update_self, cubeFlip_at]
          cases H : u j <;> cases V : v j <;> simp_all
        · rw [Function.update_of_ne same, cubeFlip_away u j k same]
      have erase :
          (cubeDifferences (cubeFlip u j) v).card + 1 = (cubeDifferences u v).card := by
        rw [← update, cubeDifferences_update, Finset.card_erase_add_one (mem_cubeDifferences.mpr hj)]
      exact (invariant u j).trans (smaller _ (by omega) (cubeFlip u j) v rfl)
  exact equal _ x y rfl

/-- The cross product of cube edge quotients over intervals. -/
theorem cubeEdgeQuotient_crossMul_of_intervals {A : Type} [CommRing A] [IsDomain A]
    (P : Cube d → Cube d → A)
    (symmetric : ∀ x y, P y x = P x y) (live : ∀ x y, P x y ≠ 0)
    (interval : ∀ x z y, InCubeInterval x z y → P x z * P z y = P x y * P z z)
    (x y : Cube d) (i : Fin d) :
    P x (cubeFlip x i) ^ 2 * (P y y * P (cubeFlip y i) (cubeFlip y i)) =
      P y (cubeFlip y i) ^ 2 * (P x x * P (cubeFlip x i) (cubeFlip x i)) := by
  let F := FractionRing A
  let σ : A →+* F := algebraMap A F
  let q (s : Cube d) : F := σ (P s (cubeFlip s i)^2) /
    σ (P s s * P (cubeFlip s i) (cubeFlip s i))
  have injective : Function.Injective σ := IsFractionRing.injective A F
  have qdenom (s : Cube d) : σ (P s s * P (cubeFlip s i) (cubeFlip s i)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (fun zero => live s s (injective (zero.trans (map_zero σ).symm)))
      (fun zero => live _ _ (injective (zero.trans (map_zero σ).symm)))
  have step (s : Cube d) (j : Fin d) : q s = q (cubeFlip s j) := by
    apply (div_eq_div_iff (qdenom s) (qdenom (cubeFlip s j))).mpr
    rw [← map_mul, ← map_mul]
    apply congrArg σ
    by_cases same : i = j
    · subst j
      rw [cubeFlip_twice, symmetric s (cubeFlip s i), mul_comm (P (cubeFlip s i) (cubeFlip s i))]
    have viaI := interval s (cubeFlip s i) (cubeFlip (cubeFlip s i) j)
      (cubeWithin_twoFlips s i j same)
    have viaJ := interval s (cubeFlip s j) (cubeFlip (cubeFlip s j) i)
      (cubeWithin_twoFlips s j i (Ne.symm same))
    rw [cubeFlip_comm s j i] at viaJ
    have crossViaBase := interval (cubeFlip s i) s (cubeFlip s j)
      (by simpa only [cubeFlip_twice] using cubeWithin_twoFlips (cubeFlip s i) i j same)
    have crossViaFar := interval (cubeFlip s i) (cubeFlip (cubeFlip s i) j) (cubeFlip s j) (by
      have h := cubeWithin_twoFlips (cubeFlip s i) j i (Ne.symm same)
      rw [cubeFlip_comm (cubeFlip s i) j i, cubeFlip_twice] at h
      exact h)
    rw [symmetric s (cubeFlip s i)] at crossViaBase
    rw [symmetric (cubeFlip s j) (cubeFlip (cubeFlip s i) j)] at crossViaFar
    let a := P s (cubeFlip s i)
    let b := P s (cubeFlip s j)
    let c := P (cubeFlip s i) (cubeFlip (cubeFlip s i) j)
    let e := P (cubeFlip s j) (cubeFlip (cubeFlip s i) j)
    let d0 := P s s
    let d1 := P (cubeFlip s i) (cubeFlip s i)
    let d2 := P (cubeFlip s j) (cubeFlip s j)
    let d3 := P (cubeFlip (cubeFlip s i) j) (cubeFlip (cubeFlip s i) j)
    have first : a * c * d2 = b * e * d1 := by
      change a * c = _ * d1 at viaI
      change b * e = _ * d2 at viaJ
      rw [viaI, viaJ]
      ring
    have second : a * b * d3 = c * e * d0 := by
      change a * b = _ * d0 at crossViaBase
      change c * e = _ * d3 at crossViaFar
      rw [crossViaBase, crossViaFar]
      ring
    rw [cubeFlip_comm s j i]
    change a ^ 2 * (d2 * d3) = e ^ 2 * (d0 * d1)
    apply mul_right_cancel₀ (mul_ne_zero (live s (cubeFlip s j)) (live (cubeFlip s i) _))
    calc
      _ = (a * c * d2) * (a * b * d3) := by ring
      _ = (b * e * d1) * (c * e * d0) := by rw [first, second]
      _ = _ := by ring
  have law := (div_eq_div_iff (qdenom x) (qdenom y)).mp (cubeFunction_eq_of_flips q step x y)
  rw [← map_mul, ← map_mul] at law
  exact injective law

end SymPlGH.TwoSorted
