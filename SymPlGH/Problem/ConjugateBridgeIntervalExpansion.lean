module

public import SymPlGH.Problem.ConjugateBridgePolynomial
public import SymPlGH.Problem.BridgeTieCharacter
public import Mathlib.Algebra.Polynomial.Div

/-!
# Low-degree terms of a conjugate Wheatstone bridge

At or below twice the least coordinate weight, both private states
belong to the boundary interval. Inside that interval the remaining
cross edges are exactly the coordinates on which the two states
differ. This yields the diagonal, edge, and square expansions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {d : ℕ}

/-- The part of the bridge for which both private states lie in the
boundary interval. -/
def bridgeIntervalPolynomial (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) : Polynomial ℂ :=
  ∑ u ∈ cubeInterval x y, ∑ v ∈ cubeInterval x y,
    Polynomial.C (p u * star (p v) * cubeCoordinateProduct ω u v) *
      Polynomial.X ^ cubeWeightDistance weights u v

private theorem bridgeExcess_of_within (x y u v : Bool)
    (hu : u = x ∨ u = y) (hv : v = x ∨ v = y) :
    bridgeCoordinateExcess x y u v = if u = v then 0 else 1 := by
  by_cases agree : x = y
  · subst y
    have ue : u = x := hu.elim id id
    have ve : v = x := hv.elim id id
    simp [bridgeCoordinateExcess, ue, ve]
  · simp [bridgeCoordinateExcess, agree]

private theorem bridgeExcess_outside (weights : Fin d → ℕ) (m : ℕ)
    (least : ∀ j, m ≤ weights j) (x y u v : Cube d)
    (outside : ¬(u ∈ cubeInterval x y ∧ v ∈ cubeInterval x y)) :
    3 * m ≤ bridgeExcessWeight weights x y u v := by
  have bad : ∃ j, x j = y j ∧ (u j ≠ x j ∨ v j ≠ x j) := by
    by_contra! every
    apply outside
    have either (j : Fin d) (a : Bool) (same : x j = y j → a = x j) :
        a = x j ∨ a = y j := by
      by_cases eq : x j = y j
      · exact Or.inl (same eq)
      · cases hx : x j <;> cases hy : y j <;> cases a <;> simp [hx, hy] at eq ⊢
    exact ⟨mem_cubeInterval.mpr (fun j => either j (u j) (fun h => (every j h).1)),
      mem_cubeInterval.mpr (fun j => either j (v j) (fun h => (every j h).2))⟩
  obtain ⟨j, same, different⟩ := bad
  have large : 3 ≤ bridgeCoordinateExcess (x j) (y j) (u j) (v j) := by
    rw [← same]
    rcases different with hu | hv
    · by_cases eq : v j = x j <;> simp [bridgeCoordinateExcess, hu, eq]
    · by_cases eq : u j = x j <;> simp [bridgeCoordinateExcess, eq, hv]
  calc
    3 * m = m * 3 := Nat.mul_comm _ _
    _ ≤ weights j * bridgeCoordinateExcess (x j) (y j) (u j) (v j) :=
      Nat.mul_le_mul (least j) large
    _ ≤ _ := Finset.single_le_sum
      (f := fun k => weights k * bridgeCoordinateExcess (x k) (y k) (u k) (v k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The parts omitted by restricting the private colours to the
interval have degrees at least three times the least weight. -/
theorem bridgeRelativePolynomial_sub_interval_dvd (weights : Fin d → ℕ)
    (m : ℕ) (least : ∀ j, m ≤ weights j) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) :
    Polynomial.X ^ (3 * m) ∣ bridgeRelativePolynomial weights ω p x y -
      bridgeIntervalPolynomial weights ω p x y := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n below
  rw [Polynomial.coeff_sub, sub_eq_zero]
  unfold bridgeRelativePolynomial bridgeIntervalPolynomial
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  let T (u v : Cube d) : ℂ :=
    if n = bridgeExcessWeight weights x y u v then
      p u * star (p v) * ∏ j, ω j ^ bridgeCoordinateExcess (x j) (y j) (u j) (v j)
    else 0
  change (∑ u, ∑ v, T u v) = _
  have vanish (u v : Cube d) (outside : ¬(u ∈ cubeInterval x y ∧ v ∈ cubeInterval x y)) :
      T u v = 0 :=
    ite_eq_right (ne_of_lt (below.trans_le (bridgeExcess_outside weights m least x y u v outside)))
  have shrink (u : Cube d) (hu : u ∈ cubeInterval x y) :
      (∑ v, T u v) = ∑ v ∈ cubeInterval x y, T u v := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    exact vanish u v (fun both => hv both.2)
  rw [← Finset.sum_subset (Finset.subset_univ (cubeInterval x y))]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [shrink u hu]
    apply Finset.sum_congr rfl
    intro v hv
    have formula (j : Fin d) :
        bridgeCoordinateExcess (x j) (y j) (u j) (v j) = if u j = v j then 0 else 1 :=
      bridgeExcess_of_within _ _ _ _ (mem_cubeInterval.mp hu j) (mem_cubeInterval.mp hv j)
    have exponents : bridgeExcessWeight weights x y u v = cubeWeightDistance weights u v := by
      unfold bridgeExcessWeight cubeWeightDistance
      apply Finset.sum_congr rfl
      intro j _
      rw [formula]
      by_cases eq : u j = v j <;> simp [eq]
    have product :
        (∏ j, ω j ^ bridgeCoordinateExcess (x j) (y j) (u j) (v j)) =
          cubeCoordinateProduct ω u v := by
      unfold cubeCoordinateProduct
      apply Finset.prod_congr rfl
      intro j _
      rw [formula]
      by_cases eq : u j = v j <;> simp [eq]
    simp only [T, exponents, product]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    exact vanish u v (fun both => hu both.1)

/-- Flipping a coordinate changes it. -/
theorem cubeFlip_at_ne (x : Cube d) (i : Fin d) : cubeFlip x i i ≠ x i := by
  rw [cubeFlip_at]
  cases x i <;> decide

/-- Flipping a coordinate changes the point. -/
theorem cubeFlip_ne (x : Cube d) (i : Fin d) : cubeFlip x i ≠ x :=
  fun eq => cubeFlip_at_ne x i (congrFun eq i)

private theorem cubeInterval_diag (x : Cube d) : cubeInterval x x = {x} := by
  ext u
  rw [mem_cubeInterval, Finset.mem_singleton]
  simp only [InCubeInterval, or_self]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

private theorem cubeInterval_flip (x : Cube d) (i : Fin d) :
    cubeInterval x (cubeFlip x i) = {x, cubeFlip x i} := by
  ext u
  rw [mem_cubeInterval, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro within
    rcases within i with first | second
    · left
      funext j
      by_cases eq : j = i
      · simpa [eq] using first
      · simpa [cubeFlip_away x i j eq] using within j
    · right
      funext j
      by_cases eq : j = i
      · simpa [eq] using second
      · simpa [cubeFlip_away x i j eq] using within j
  · rintro (rfl | rfl) j
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem cubeInterval_twoFlips (x : Cube d) (i j : Fin d) (ne : i ≠ j) :
    cubeInterval x (cubeFlip (cubeFlip x i) j) =
      {x, cubeFlip x i, cubeFlip x j, cubeFlip (cubeFlip x i) j} := by
  let xi := cubeFlip x i
  let xj := cubeFlip x j
  let xij := cubeFlip xi j
  have atI : xij i = xi i := cubeFlip_away _ _ _ ne
  have atJ : xij j = xj j := by
    change cubeFlip xi j j = cubeFlip x j j
    simp [xi, cubeFlip_away x i j (Ne.symm ne)]
  have outside (k : Fin d) (ki : k ≠ i) (kj : k ≠ j) : xij k = x k := by
    change cubeFlip (cubeFlip x i) j k = x k
    rw [cubeFlip_away _ _ _ kj, cubeFlip_away _ _ _ ki]
  ext u
  change u ∈ cubeInterval x xij ↔ u ∈ ({x, xi, xj, xij} : Finset (Cube d))
  rw [mem_cubeInterval, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro within
    have atOther (k : Fin d) (ki : k ≠ i) (kj : k ≠ j) : u k = x k := by
      simpa [outside k ki kj] using within k
    rcases within i with ui | ui <;> rcases within j with uj | uj
    · left
      funext k
      by_cases ki : k = i
      · simpa [ki] using ui
      · by_cases kj : k = j
        · simpa [kj] using uj
        · exact atOther k ki kj
    · right; right; left
      funext k
      by_cases ki : k = i
      · subst k
        exact ui.trans (cubeFlip_away x j i ne).symm
      · by_cases kj : k = j
        · subst k
          exact uj.trans atJ
        · exact (atOther k ki kj).trans (cubeFlip_away x j k kj).symm
    · right; left
      funext k
      by_cases ki : k = i
      · subst k
        exact ui.trans atI
      · by_cases kj : k = j
        · subst k
          exact uj.trans (cubeFlip_away x i j (Ne.symm ne)).symm
        · exact (atOther k ki kj).trans (cubeFlip_away x i k ki).symm
    · right; right; right
      funext k
      by_cases ki : k = i
      · simpa [ki] using ui
      · by_cases kj : k = j
        · simpa [kj] using uj
        · exact (atOther k ki kj).trans (outside k ki kj).symm
  · rintro (rfl | rfl | rfl | rfl) k
    · exact Or.inl rfl
    · by_cases ki : k = i
      · subst k
        exact Or.inr atI.symm
      · exact Or.inl (cubeFlip_away x i k ki)
    · by_cases kj : k = j
      · subst k
        exact Or.inr atJ.symm
      · exact Or.inl (cubeFlip_away x j k kj)
    · exact Or.inr rfl

private theorem cubeDifferences_flip (x : Cube d) (i : Fin d) : cubeDifferences x (cubeFlip x i) = {i} := by
  ext j
  rw [mem_cubeDifferences, Finset.mem_singleton]
  by_cases eq : j = i
  · subst j
    exact iff_of_true (Ne.symm (cubeFlip_at_ne x i)) rfl
  · simp [eq, cubeFlip_away x i j eq]

private theorem cubeDifferences_twoFlips (x : Cube d) (i j : Fin d) (ne : i ≠ j) :
    cubeDifferences x (cubeFlip (cubeFlip x i) j) = {i, j} := by
  ext k
  rw [mem_cubeDifferences, Finset.mem_insert, Finset.mem_singleton]
  by_cases ki : k = i
  · subst k
    rw [cubeFlip_away _ _ _ ne]
    exact iff_of_true (Ne.symm (cubeFlip_at_ne x i)) (Or.inl rfl)
  · by_cases kj : k = j
    · subst k
      have same : cubeFlip (cubeFlip x i) j j = cubeFlip x j j := by
        simp [cubeFlip_away x i j ki]
      rw [same]
      exact iff_of_true (Ne.symm (cubeFlip_at_ne x j)) (Or.inr rfl)
    · simp [ki, kj, cubeFlip_away x i k ki, cubeFlip_away (cubeFlip x i) j k kj]

private theorem cubeCoordinateProduct_eq_prod_differences (ω : Fin d → ℂ) (x y : Cube d) :
    cubeCoordinateProduct ω x y = ∏ j ∈ cubeDifferences x y, ω j := by
  unfold cubeCoordinateProduct cubeDifferences
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by by_cases eq : x j = y j <;> simp [eq]

private theorem cubeWeightDistance_eq_sum_differences (weights : Fin d → ℕ) (x y : Cube d) :
    cubeWeightDistance weights x y = ∑ j ∈ cubeDifferences x y, weights j := by
  unfold cubeWeightDistance cubeDifferences
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by by_cases eq : x j = y j <;> simp [eq]

private theorem cubeCoordinateProduct_symm (ω : Fin d → ℂ) (x y : Cube d) :
    cubeCoordinateProduct ω y x = cubeCoordinateProduct ω x y := by
  unfold cubeCoordinateProduct
  exact Finset.prod_congr rfl fun j _ => by by_cases eq : x j = y j <;> simp [eq, eq_comm]

private theorem conjugatePair_sum (a b : ℂ) :
    a * star b + b * star a = 2 * ((a * star b).re : ℂ) := by
  have h : b * star a = star (a * star b) := by rw [star_mul, star_star]
  rw [h]
  simpa only [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.add_conj (a * star b)

private def bridgeIntervalTerm (weights : Fin d → ℕ) (ω : Fin d → ℂ) (p : Cube d → ℂ)
    (u v : Cube d) : Polynomial ℂ :=
  Polynomial.C (p u * star (p v) * cubeCoordinateProduct ω u v) *
    Polynomial.X ^ cubeWeightDistance weights u v

private theorem bridgeIntervalTerm_diag (weights : Fin d → ℕ) (ω : Fin d → ℂ) (p : Cube d → ℂ)
    (unit : ∀ x, p x * star (p x) = 1) (u : Cube d) :
    bridgeIntervalTerm weights ω p u u = 1 := by
  have weight : cubeCoordinateProduct ω u u = 1 := by simp [cubeCoordinateProduct]
  have distance : cubeWeightDistance weights u u = 0 := by simp [cubeWeightDistance]
  simp only [bridgeIntervalTerm, weight, distance, unit, mul_one, map_one, pow_zero]

private theorem bridgeIntervalTerm_pair (weights : Fin d → ℕ) (ω : Fin d → ℂ) (p : Cube d → ℂ)
    (u v : Cube d) :
    bridgeIntervalTerm weights ω p u v + bridgeIntervalTerm weights ω p v u =
      Polynomial.C (2 * ((p u * star (p v)).re : ℂ) * cubeCoordinateProduct ω u v) *
        Polynomial.X ^ cubeWeightDistance weights u v := by
  unfold bridgeIntervalTerm
  rw [cubeWeightDistance_symm weights u v, cubeCoordinateProduct_symm ω u v, ← add_mul, ← map_add,
    ← add_mul, conjugatePair_sum]

/-- If `p` takes unit-modulus values, the bridge interval polynomial from `x` to itself is `1`. -/
theorem bridgeIntervalPolynomial_diag (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) :
    bridgeIntervalPolynomial weights ω p x x = 1 := by
  change (∑ u ∈ cubeInterval x x, ∑ v ∈ cubeInterval x x,
    bridgeIntervalTerm weights ω p u v) = 1
  rw [cubeInterval_diag, Finset.sum_singleton, Finset.sum_singleton, bridgeIntervalTerm_diag _ _ _ unit]

private theorem bridgeIntervalTerm_edgePair (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x : Cube d) (j : Fin d) :
    bridgeIntervalTerm weights ω p x (cubeFlip x j) +
      bridgeIntervalTerm weights ω p (cubeFlip x j) x =
      Polynomial.C (2 * ω j * (bridgeEdgeReal p x j : ℂ)) * Polynomial.X ^ weights j := by
  rw [bridgeIntervalTerm_pair, cubeCoordinateProduct_eq_prod_differences,
    cubeWeightDistance_eq_sum_differences, cubeDifferences_flip, Finset.prod_singleton,
    Finset.sum_singleton, bridgeEdgeReal]
  ac_rfl

/-- If `p` takes unit-modulus values, the bridge interval polynomial from `x` to its flip at `j` is
    `2 + 2 ω_j b_j(x) X ^ (weights j)`, with `b_j(x)` the real bridge edge value. -/
theorem bridgeIntervalPolynomial_flip (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1) (x : Cube d) (j : Fin d) :
    bridgeIntervalPolynomial weights ω p x (cubeFlip x j) =
      2 + Polynomial.C (2 * ω j * (bridgeEdgeReal p x j : ℂ)) * Polynomial.X ^ weights j := by
  change (∑ u ∈ cubeInterval x (cubeFlip x j), ∑ v ∈ cubeInterval x (cubeFlip x j),
    bridgeIntervalTerm weights ω p u v) = _
  rw [cubeInterval_flip]
  have different : x ∉ ({cubeFlip x j} : Finset (Cube d)) := by
    simpa only [Finset.mem_singleton] using Ne.symm (cubeFlip_ne x j)
  simp only [Finset.sum_insert different, Finset.sum_singleton, bridgeIntervalTerm_diag _ _ _ unit]
  rw [show (1 : Polynomial ℂ) + bridgeIntervalTerm weights ω p x (cubeFlip x j) +
        (bridgeIntervalTerm weights ω p (cubeFlip x j) x + 1) =
      2 + (bridgeIntervalTerm weights ω p x (cubeFlip x j) +
        bridgeIntervalTerm weights ω p (cubeFlip x j) x) by ring, bridgeIntervalTerm_edgePair]

private theorem bridgeIntervalTerm_diagonalPair (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (x y : Cube d) (i j : Fin d) (distinct : i ≠ j)
    (diff : cubeDifferences x y = {i, j}) :
    bridgeIntervalTerm weights ω p x y + bridgeIntervalTerm weights ω p y x =
      Polynomial.C (2 * (ω i * ω j) * ((p x * star (p y)).re : ℂ)) *
        Polynomial.X ^ (weights i + weights j) := by
  rw [bridgeIntervalTerm_pair, cubeCoordinateProduct_eq_prod_differences,
    cubeWeightDistance_eq_sum_differences, diff]
  have outside : i ∉ ({j} : Finset (Fin d)) := by simpa using distinct
  rw [Finset.prod_insert outside, Finset.prod_singleton,
    Finset.sum_insert outside, Finset.sum_singleton]
  ac_rfl

/-- If `p` takes unit-modulus values and `i ≠ j`, the bridge interval polynomial from `x` to its
    flip at `i` and `j` is `4` plus degree `weights i` and `weights j` terms from the bridge edge
    values and a degree `weights i + weights j` term from the bridge square value. -/
theorem bridgeIntervalPolynomial_twoFlips (weights : Fin d → ℕ) (ω : Fin d → ℂ)
    (p : Cube d → ℂ) (unit : ∀ x, p x * star (p x) = 1)
    (x : Cube d) (i j : Fin d) (different : i ≠ j) :
    bridgeIntervalPolynomial weights ω p x (cubeFlip (cubeFlip x i) j) =
      4 +
        Polynomial.C (2 * ω i * ((bridgeEdgeReal p x i +
          bridgeEdgeReal p (cubeFlip x j) i : ℝ) : ℂ)) * Polynomial.X ^ weights i +
        Polynomial.C (2 * ω j * ((bridgeEdgeReal p x j +
          bridgeEdgeReal p (cubeFlip x i) j : ℝ) : ℂ)) * Polynomial.X ^ weights j +
        Polynomial.C (2 * ω i * ω j * (bridgeSquareReal p x i j : ℂ)) *
          Polynomial.X ^ (weights i + weights j) := by
  let xi := cubeFlip x i
  let xj := cubeFlip x j
  let y := cubeFlip xi j
  let T := bridgeIntervalTerm weights ω p
  have xiNe : xi ≠ x := cubeFlip_ne x i
  have xjNe : xj ≠ x := cubeFlip_ne x j
  have yNeI : y ≠ xi := cubeFlip_ne xi j
  have stepI : cubeFlip xj i = y := (cubeFlip_comm x i j).symm
  have yNeJ : y ≠ xj := stepI ▸ cubeFlip_ne xj i
  have iNeJ : xi ≠ xj := by
    intro eq
    have h := congrFun eq i
    rw [show xj i = x i from cubeFlip_away x j i different] at h
    exact cubeFlip_at_ne x i h
  have yNe : y ≠ x := by
    intro eq
    have h := congrFun eq i
    rw [show y i = xi i from cubeFlip_away xi j i different] at h
    exact cubeFlip_at_ne x i h
  have xAway : x ∉ ({xi, xj, y} : Finset (Cube d)) := by
    simp [Ne.symm xiNe, Ne.symm xjNe, Ne.symm yNe]
  have xiAway : xi ∉ ({xj, y} : Finset (Cube d)) := by simp [iNeJ, Ne.symm yNeI]
  have xjAway : xj ∉ ({y} : Finset (Cube d)) := by simp [Ne.symm yNeJ]
  change (∑ u ∈ cubeInterval x y, ∑ v ∈ cubeInterval x y, T u v) = _
  rw [show cubeInterval x y = {x, xi, xj, y} from cubeInterval_twoFlips x i j different]
  have diag (u : Cube d) : T u u = 1 := bridgeIntervalTerm_diag weights ω p unit u
  have edgeX (u : Cube d) (k : Fin d) :
      T u (cubeFlip u k) + T (cubeFlip u k) u =
        Polynomial.C (2 * ω k * (bridgeEdgeReal p u k : ℂ)) * Polynomial.X ^ weights k :=
    bridgeIntervalTerm_edgePair weights ω p u k
  have otherEdgeI := edgeX xj i
  rw [stepI] at otherEdgeI
  have opposite1 := bridgeIntervalTerm_diagonalPair weights ω p x y i j different
    (cubeDifferences_twoFlips x i j different)
  have opposite2 := bridgeIntervalTerm_diagonalPair weights ω p xi xj i j different
    (by simpa only [cubeFlip_twice] using cubeDifferences_twoFlips (cubeFlip x i) i j different)
  change T x y + T y x = _ at opposite1
  change T xi xj + T xj xi = _ at opposite2
  calc
    _ = 4 + (T x xi + T xi x) + (T xj y + T y xj) +
        (T x xj + T xj x) + (T xi y + T y xi) +
        (T x y + T y x) + (T xi xj + T xj xi) := by
      simp only [Finset.sum_insert xAway, Finset.sum_insert xiAway,
        Finset.sum_insert xjAway, Finset.sum_singleton, diag]
      ring
    _ = _ := by
      rw [show T x xi + T xi x = _ from edgeX x i, otherEdgeI,
        show T x xj + T xj x = _ from edgeX x j, show T xi y + T y xi = _ from edgeX xi j,
        opposite1, opposite2]
      simp only [bridgeSquareReal, Complex.ofReal_add, left_distrib, map_add, add_mul]
      dsimp only [y, xi, xj]
      ring

end SymPlGH.TwoSorted
