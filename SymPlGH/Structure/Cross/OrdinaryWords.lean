module

public import SymPlGH.Problem.CubePolynomialFrame
public import SymPlGH.Problem.CubeMomentBaseline
public import SymPlGH.Structure.Cross.Sorted
public import SymPlGH.Structure.Grid.Align

@[expose] public section

attribute [local simp] Function.swap

/-!
# Word labellings read from grid tables

See Lemma 24.1: the equal-row classes of
`N` are exactly the fibres of `s_L`, and its equal-column classes exactly the
fibres of `s_R`, since its word matrix is invertible. The same argument for `N^T`
puts a fibre of `s_L` in one fibre of `s_R`, and the common number of
fibres forces equality; so `s_R = π ∘ s_L` for a permutation `π`.

* `cubeCoordinateProduct_row_injective`: distinct words give distinct rows of
  a grid table whose parameters satisfy `κ_j² ≠ 1` (the word matrix is
  invertible).
* `exists_wordPermutation_of_grids`: if a table is a grid in the words
  `(a, b)` and its transpose depends on the row through `b` only, then
  `b = π ∘ a` for a permutation `π` of the cube.
-/

noncomputable section

namespace SymPlGH.Structure.Cross

open SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor W)
open SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open scoped BigOperators

section Rows

variable {K : Type} [Field K] {d : ℕ}

private theorem cubeCoordinateProduct_split (κ : Fin d → K) (k : Fin d) (x u : Cube d) :
    cubeCoordinateProduct κ x u = (if x k = u k then 1 else κ k) *
      ∏ j ∈ Finset.univ.erase k, if x j = u j then 1 else κ j :=
  (Finset.mul_prod_erase _ (fun j => if x j = u j then 1 else κ j) (Finset.mem_univ k)).symm

private theorem prod_erase_update (κ : Fin d → K) (k : Fin d) (x s : Cube d) (v : Bool) :
    (∏ j ∈ Finset.univ.erase k, if x j = Function.update s k v j then (1 : K) else κ j) =
      ∏ j ∈ Finset.univ.erase k, if x j = s j then 1 else κ j := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **(Lemma 24.1).** A grid table with parameters `κ_j ≠ 0`, `κ_j² ≠ 1` has
pairwise distinct rows. -/
theorem cubeCoordinateProduct_row_injective (κ : Fin d → K) (sq : ∀ j, κ j ^ 2 ≠ 1)
    {s s' : Cube d} (h : ∀ u, cubeCoordinateProduct κ s u = cubeCoordinateProduct κ s' u) :
    s = s' := by
  funext k
  by_contra hk
  let u' := Function.update s k (!s k)
  have flip : s' k = !s k := by
    cases hs : s k <;> cases hs' : s' k <;> simp_all
  have e1 := h s
  have e2 := h u'
  rw [cubeCoordinateProduct_split κ k, cubeCoordinateProduct_split κ k s'] at e1 e2
  rw [prod_erase_update, prod_erase_update] at e2
  have hR₀ : (∏ j ∈ Finset.univ.erase k, if s j = s j then (1 : K) else κ j) = 1 :=
    Finset.prod_eq_one fun j _ => by simp
  have ne : ¬ (s k = !s k) := by cases s k <;> decide
  have upd : u' k = !s k := Function.update_self _ _ _
  rw [hR₀] at e1 e2
  have ne' : ¬ ((!s k) = s k) := fun h => ne h.symm
  simp only [ne, ne', upd, flip, ↓reduceIte, one_mul, mul_one] at e1 e2
  have : κ k ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [e2]
    exact e1.symm
  exact sq k this

end Rows

section Permutation

variable {ι : Type} {d : ℕ}

/-- If one labelling determines another and both are onto the cube, the
second is a permutation of the first. -/
theorem exists_wordPermutation (a b : ι → Cube d) (aOnto : Function.Surjective a)
    (bOnto : Function.Surjective b) (determines : ∀ i i', b i = b i' → a i = a i') :
    ∃ π : Cube d ≃ Cube d, ∀ i, b i = π (a i) := by
  classical
  let φ : Cube d → Cube d := fun u => a (bOnto u).choose
  have read (i : ι) : φ (b i) = a i := determines _ _ (bOnto (b i)).choose_spec
  have onto : Function.Surjective φ := fun w => by
    obtain ⟨i, rfl⟩ := aOnto w
    exact ⟨b i, read i⟩
  let e := Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  refine ⟨e.symm, fun i => ?_⟩
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact read i

/-- **(Lemma 24.1).** A table that is a grid in the words `(a, b)` with
parameters `κ_j² ≠ 1`, and whose transpose is a grid in the same words,
has `b = π ∘ a` for a permutation `π`. -/
theorem exists_wordPermutation_of_grids {K : Type} [Field K] (N : ι → ι → K)
    (a b : ι → Cube d) (aOnto : Function.Surjective a) (bOnto : Function.Surjective b)
    (σ : K) (hσ : σ ≠ 0) (κ : Fin d → K) (sq : ∀ j, κ j ^ 2 ≠ 1)
    (grid : ∀ i j, N i j = σ * cubeCoordinateProduct κ (a i) (b j))
    (σ' : K) (κ' : Fin d → K)
    (transposeGrid : ∀ i j, N j i = σ' * cubeCoordinateProduct κ' (a i) (b j)) :
    ∃ π : Cube d ≃ Cube d, ∀ i, b i = π (a i) := by
  refine exists_wordPermutation a b aOnto bOnto fun i i' same => ?_
  apply cubeCoordinateProduct_row_injective κ sq
  intro u
  obtain ⟨j, rfl⟩ := bOnto u
  have row : N i j = N i' j := by
    rw [transposeGrid j i, transposeGrid j i', same]
  rw [grid, grid] at row
  exact mul_left_cancel₀ hσ row

end Permutation

section Real

variable {d : ℕ}

/-- A rational grid table read in the reals is the Ising tensor. -/
theorem ratCast_cubeCoordinateProduct (p : Fin d → ℚ) (s u : Cube d) :
    ((cubeCoordinateProduct p s u : ℚ) : ℝ) = tensor (fun k => (p k : ℝ)) s u := by
  unfold cubeCoordinateProduct tensor W
  push_cast
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

end Real

section Words

variable {d : ℕ}

/-- Cube points and words of the grid are the same data. -/
def cubeWordEquiv : Cube d ≃ Word d where
  toFun := cubeWord
  invFun := wordToCube
  left_inv c := ((cubeWord_eq_iff c (cubeWord c)).mp rfl).symm
  right_inv s := (cubeWord_eq_iff (wordToCube s) s).mpr rfl

/-- Converting a word to a cube point and back returns the word. -/
theorem cubeWord_wordToCube (s : Word d) : cubeWord (wordToCube s) = s :=
  cubeWordEquiv.right_inv s

/-- Converting a cube point to a word and back returns the point. -/
theorem wordToCube_cubeWord (c : Cube d) : wordToCube (cubeWord c) = c :=
  cubeWordEquiv.left_inv c

/-- The cube coordinate product of two points is the grid factor of their words. -/
theorem cubeCoordinateProduct_eq_gridFactor {K : Type} [Field K] (κ : Fin d → K) (c c' : Cube d) :
    cubeCoordinateProduct κ c c' = gridFactor κ (cubeWord c) (cubeWord c') := by
  unfold cubeCoordinateProduct gridFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : c j = c' j
  · have h' := (cubeWord_apply_eq_iff c c' j).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ cubeWord c j = cubeWord c' j := fun e => h ((cubeWord_apply_eq_iff c c' j).mp e)
    simp only [h, h', ↓reduceIte]

/-- The grid factor between the zero word and the unit word at `j` is `κ j`. -/
theorem gridFactor_zero_single {K : Type} [Field K] (κ : Fin d → K) (j : Fin d) :
    gridFactor κ 0 (Pi.single j 1) = κ j := by
  unfold gridFactor
  rw [Finset.prod_eq_single j]
  · simp
  · intro ν _ hν
    simp [hν]
  · simp

/-- Changing coordinate `j` of a word does not change the grid factor when `κ j = 1`. -/
theorem gridFactor_update_of_eq_one {K : Type} [Field K] (κ : Fin d → K) {j : Fin d}
    (one : κ j = 1) (s u : Word d) (x : Fin 2) :
    gridFactor κ (Function.update s j x) u = gridFactor κ s u := by
  unfold gridFactor
  refine Finset.prod_congr rfl fun ν _ => ?_
  by_cases h : ν = j
  · subst h
    rw [one]
    split_ifs <;> rfl
  · rw [Function.update_of_ne h]

/-- Casting a rational grid factor into a field gives the grid factor of the cast parameters. -/
theorem ratCast_gridFactor {K : Type} [Field K] [CharZero K] (p : Fin d → ℚ) (s u : Word d) :
    ((gridFactor p s u : ℚ) : K) = gridFactor (fun j => (p j : K)) s u := by
  unfold gridFactor
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

end Words

end SymPlGH.Structure.Cross
