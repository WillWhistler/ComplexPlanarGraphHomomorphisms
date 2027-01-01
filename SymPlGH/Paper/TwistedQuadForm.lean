module

public import SymPlGH.Paper.TwistedQuad

/-!
# The algebraic normal form of a function on `𝔽₂^r`

Every function `g : 𝔽₂^r → 𝔽₂` is a sum of monomials `∏_{i ∈ T} x_i` over sets `T` of
coordinates, with the coefficient `∑_{S ⊆ T} g(1_S)` at `T`, where `1_S` is the indicator vector
of `S`. This coefficient is the derivative of `g` at `0` along the unit vectors of `T`. Here
the derivative of `h` along a set `A` of coordinates at `x` is `∑_{R ⊆ A} h(x + 1_R)`; adding a
coordinate `j` to `A` takes the difference of the derivative along `A` at `x` and at `x + e_j`.
If the derivative along `A` vanishes everywhere, so does the derivative along every larger set.
So a monomial of degree at least four with a nonzero coefficient gives a nonzero derivative
along four coordinates.
-/

@[expose] public section

namespace SymPlGH.Paper.TwistedQuad

open Finset

variable {r : ℕ}

/-- The indicator vector `1_S ∈ 𝔽₂^r` of a set of coordinates. -/
def ind (S : Finset (Fin r)) : Fin r → ZMod 2 := fun i => if i ∈ S then 1 else 0

/-- The unit vector `e_j`. -/
abbrev unit (j : Fin r) : Fin r → ZMod 2 := Pi.single j 1

theorem ind_empty : ind (∅ : Finset (Fin r)) = 0 := by
  funext i; simp [ind]

theorem ind_insert {j : Fin r} {R : Finset (Fin r)} (hj : j ∉ R) :
    ind (insert j R) = ind R + unit j := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [ind, hj]
  · simp [ind, hi]

/-- The derivative of `h` along the unit vectors of a set `A` of coordinates, at `x`:
`∑_{R ⊆ A} h(x + 1_R)`. -/
def iterDeriv (h : (Fin r → ZMod 2) → ZMod 2) (A : Finset (Fin r)) (x : Fin r → ZMod 2) : ZMod 2 :=
  ∑ R ∈ A.powerset, h (x + ind R)

/-- **The coefficient of the monomial `∏_{i ∈ T} x_i`** in the algebraic normal form of `g`:
`∑_{S ⊆ T} g(1_S)`. -/
def anfCoeff (g : (Fin r → ZMod 2) → ZMod 2) (T : Finset (Fin r)) : ZMod 2 :=
  ∑ S ∈ T.powerset, g (ind S)

theorem anfCoeff_eq_iterDeriv (g : (Fin r → ZMod 2) → ZMod 2) (T : Finset (Fin r)) :
    anfCoeff g T = iterDeriv g T 0 := by
  simp only [anfCoeff, iterDeriv, zero_add]

theorem iterDeriv_empty (h : (Fin r → ZMod 2) → ZMod 2) (x : Fin r → ZMod 2) :
    iterDeriv h ∅ x = h x := by
  simp [iterDeriv, ind_empty]

/-- Adding a coordinate `j` to `A` takes the difference along `e_j`. -/
theorem iterDeriv_insert (h : (Fin r → ZMod 2) → ZMod 2) {j : Fin r} {A : Finset (Fin r)}
    (hj : j ∉ A) (x : Fin r → ZMod 2) :
    iterDeriv h (insert j A) x = iterDeriv h A x + iterDeriv h A (x + unit j) := by
  rw [iterDeriv, sum_powerset_insert hj]
  congr 1
  refine sum_congr rfl fun R hR => ?_
  have hjR : j ∉ R := fun h => hj (mem_powerset.mp hR h)
  rw [ind_insert hjR]
  congr 1
  abel

/-- If the derivative along `A` vanishes everywhere, so does the derivative along every set
containing `A`. -/
theorem iterDeriv_union_eq_zero (h : (Fin r → ZMod 2) → ZMod 2) {A : Finset (Fin r)}
    (hA : ∀ y, iterDeriv h A y = 0) (B : Finset (Fin r)) (hAB : Disjoint A B) (x : Fin r → ZMod 2) :
    iterDeriv h (A ∪ B) x = 0 := by
  classical
  induction B using Finset.induction_on generalizing x with
  | empty => rw [union_empty]; exact hA x
  | insert j B hj ih =>
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (subset_insert j B) hAB
    have hjA : j ∉ A := fun h => Finset.disjoint_left.mp hAB h (mem_insert_self j B)
    have hjAB : j ∉ A ∪ B := by
      rw [mem_union]; rintro (h | h)
      · exact hjA h
      · exact hj h
    rw [union_insert, iterDeriv_insert h hjAB, ih hAB', ih hAB', add_zero]

/-- Summing the derivatives along the subsets of `A` gives the value at `x + 1_A`. -/
theorem sum_iterDeriv_powerset (h : (Fin r → ZMod 2) → ZMod 2) (A : Finset (Fin r))
    (x : Fin r → ZMod 2) : ∑ T ∈ A.powerset, iterDeriv h T x = h (x + ind A) := by
  classical
  induction A using Finset.induction_on generalizing x with
  | empty => simp [iterDeriv_empty, ind_empty]
  | insert j A hj ih =>
    rw [sum_powerset_insert hj]
    have h2 : ∑ T ∈ A.powerset, iterDeriv h (insert j T) x =
        ∑ T ∈ A.powerset, iterDeriv h T x + ∑ T ∈ A.powerset, iterDeriv h T (x + unit j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      exact iterDeriv_insert h (fun hjT => hj (mem_powerset.mp hT hjT)) x
    rw [h2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ih, ind_insert hj]
    congr 1
    abel

theorem prod_eq_ite_subset (x : Fin r → ZMod 2) (T : Finset (Fin r)) :
    ∏ i ∈ T, x i = if T ⊆ univ.filter (fun i => x i = 1) then 1 else 0 := by
  split_ifs with hT
  · exact prod_eq_one fun i hi => (mem_filter.mp (hT hi)).2
  · rw [Finset.not_subset] at hT
    obtain ⟨i, hi, hx⟩ := hT
    refine prod_eq_zero hi ?_
    have : ¬ x i = 1 := fun h => hx (mem_filter.mpr ⟨mem_univ i, h⟩)
    revert this; generalize x i = z; revert z; decide

theorem ind_support (x : Fin r → ZMod 2) : ind (univ.filter fun i => x i = 1) = x := by
  funext i
  simp only [ind, mem_filter, mem_univ, true_and]
  split_ifs with h
  · exact h.symm
  · revert h; generalize x i = z; revert z; decide

/-- **The algebraic normal form**: `g(x) = ∑_T c_T ∏_{i ∈ T} x_i` with `c_T = anfCoeff g T`. -/
theorem eq_sum_anfCoeff (g : (Fin r → ZMod 2) → ZMod 2) (x : Fin r → ZMod 2) :
    g x = ∑ T : Finset (Fin r), anfCoeff g T * ∏ i ∈ T, x i := by
  classical
  simp only [prod_eq_ite_subset, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hset : (univ.filter fun T : Finset (Fin r) => T ⊆ univ.filter fun i => x i = 1) =
      (univ.filter fun i => x i = 1).powerset := by
    ext T; simp
  rw [hset]
  simp only [anfCoeff_eq_iterDeriv]
  rw [sum_iterDeriv_powerset, zero_add, ind_support]

/-- A monomial of degree at least four with a nonzero coefficient gives a nonzero derivative along
four coordinates, at some point. -/
theorem exists_iterDeriv_ne_zero_of_anfCoeff {g : (Fin r → ZMod 2) → ZMod 2}
    {T : Finset (Fin r)} (hT : 4 ≤ T.card) (hc : anfCoeff g T ≠ 0) :
    ∃ A : Finset (Fin r), A.card = 4 ∧ ∃ y, iterDeriv g A y ≠ 0 := by
  classical
  obtain ⟨A, hAT, hA⟩ := Finset.exists_subset_card_eq hT
  refine ⟨A, hA, ?_⟩
  by_contra hall
  push Not at hall
  apply hc
  rw [anfCoeff_eq_iterDeriv, ← union_sdiff_of_subset hAT]
  exact iterDeriv_union_eq_zero g hall _ disjoint_sdiff 0

end SymPlGH.Paper.TwistedQuad
