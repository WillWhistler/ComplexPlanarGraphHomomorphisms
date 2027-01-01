module

public import SymPlGH.Paper.OrderEightFamily.CoreSearch

/-!
# Soundness of the staged search over dephased cores

`search_sound`: if the search of `CoreSearch` succeeds from the first `r` rows of a matrix of
exponents that has the shape (symmetric, each entry `base x y` or `base x y + 2` modulo `4`), whose
rows are accepted by `keep` and pairwise orthogonal or equal, then the final test holds for that
matrix. The remaining lemmas state what the tests at the end of the search check.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

/-- Row `x` of a matrix of exponents of order `n`. -/
def rowOf (n : ℕ) (E : ℕ → ℕ → ℕ) (x : ℕ) : List ℕ := (List.range n).map (E x)

/-- The first `r` rows of a matrix of exponents of order `n`. -/
def rowsOf (n : ℕ) (E : ℕ → ℕ → ℕ) (r : ℕ) : List (List ℕ) := (List.range r).map (rowOf n E)

theorem getD_rowOf {n : ℕ} {E : ℕ → ℕ → ℕ} {x y : ℕ} (hy : y < n) :
    (rowOf n E x).getD y 0 = E x y := by
  simp [rowOf, List.getD_eq_getElem?_getD, List.getElem?_range hy]

theorem getD_rowsOf {n r : ℕ} {E : ℕ → ℕ → ℕ} {x : ℕ} (hx : x < r) :
    (rowsOf n E r).getD x [] = rowOf n E x := by
  simp [rowsOf, List.getD_eq_getElem?_getD, List.getElem?_range hx]

theorem entry_rowsOf {n r : ℕ} {E : ℕ → ℕ → ℕ} {x y : ℕ} (hx : x < r) (hy : y < n) :
    entry (rowsOf n E r) x y = E x y := by
  rw [entry, getD_rowsOf hx, getD_rowOf hy]

theorem rowsOf_succ (n r : ℕ) (E : ℕ → ℕ → ℕ) :
    rowsOf n E (r + 1) = rowsOf n E r ++ [rowOf n E r] := by
  simp [rowsOf, List.range_succ]

theorem rowsOf_one {n : ℕ} {E : ℕ → ℕ → ℕ} (h : ∀ y, y < n → E 0 y = 0) :
    rowsOf n E 1 = start n := by
  simp only [rowsOf, start, List.range_one, List.map_cons, List.map_nil, rowOf, List.cons.injEq,
    and_true]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [h i h1]

/-- The code of the bits `T z, T (z + 1), …`, `k` of them. -/
def codeOf (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, z => T z + 2 * codeOf T k (z + 1)

theorem codeOf_lt {T : ℕ → ℕ} (hT : ∀ z, T z < 2) : ∀ k z, codeOf T k z < 2 ^ k
  | 0, _ => by simp [codeOf]
  | k + 1, z => by
    have := codeOf_lt hT k (z + 1)
    have := hT z
    rw [codeOf, pow_succ]
    omega

theorem suffix_codeOf (base : ℕ → ℕ → ℕ) (r : ℕ) {T : ℕ → ℕ} (hT : ∀ z, T z < 2) :
    ∀ k z, suffix base r k z (codeOf T k z) =
      (List.range k).map fun j => (base r (z + j) + 2 * T (z + j)) % 4
  | 0, z => by simp [suffix]
  | k + 1, z => by
    have h2 := hT z
    have hmod : (T z + 2 * codeOf T k (z + 1)) % 2 = T z := by omega
    have hdiv : (T z + 2 * codeOf T k (z + 1)) / 2 = codeOf T k (z + 1) := by omega
    rw [suffix, codeOf, hmod, hdiv, suffix_codeOf base r hT k (z + 1), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro j _
    simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]

/-- **Soundness of the search.** -/
theorem search_sound (base : ℕ → ℕ → ℕ) (keep : ℕ → List ℕ → Bool)
    (leaf : List (List ℕ) → Bool) (n : ℕ) (E : ℕ → ℕ → ℕ)
    (hsymm : ∀ x y, x < n → y < n → E x y = E y x)
    (hbase : ∀ x y, x < n → y < n → E x y = base x y % 4 ∨ E x y = (base x y + 2) % 4)
    (hkeep : ∀ x, x < n → keep x (rowOf n E x) = true)
    (hcomp : ∀ x y, x < n → y < n → rowsCompatible (rowOf n E x) (rowOf n E y) = true) :
    ∀ k r, r + k = n → search base keep leaf k r (rowsOf n E r) = true →
      leaf (rowsOf n E n) = true := by
  intro k
  induction k with
  | zero =>
    intro r hr h
    simp only [Nat.add_zero] at hr
    subst hr
    simpa [search] using h
  | succ k ih =>
    intro r hr h
    have hrn : r < n := by omega
    let T : ℕ → ℕ := fun z => if E r z = base r z % 4 then 0 else 1
    have hT : ∀ z, T z < 2 := fun z => by simp only [T]; split <;> omega
    have hTE : ∀ z, z < n → (base r z + 2 * T z) % 4 = E r z := by
      intro z hz
      simp only [T]
      split
      · next h => simp [h]
      · next h =>
        rcases hbase r z hrn hz with h' | h'
        · exact absurd h' h
        · simp [h']
    have hrow : newRow base r k (rowsOf n E r) (codeOf T (k + 1) r) = rowOf n E r := by
      rw [newRow, suffix_codeOf base r hT]
      have hpre : (rowsOf n E r).map (fun q => q.getD r 0) = (List.range r).map (E r) := by
        simp only [rowsOf, List.map_map]
        apply List.map_congr_left
        intro q hq
        simp only [Function.comp, getD_rowOf hrn]
        exact hsymm q r (by simp at hq; omega) hrn
      rw [hpre, rowOf, ← hr, List.range_add (n := r) (m := k + 1), List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp]
      exact hTE (r + j) (by simp at hj; omega)
    rw [search, List.all_eq_true] at h
    have hc := h (codeOf T (k + 1) r) (List.mem_range.2 (codeOf_lt hT _ _))
    rw [hrow, hkeep r hrn] at hc
    have hall : ((rowsOf n E r).all fun q => rowsCompatible q (rowOf n E r)) = true := by
      rw [List.all_eq_true]
      intro q hq
      simp only [rowsOf, List.mem_map, List.mem_range] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      exact hcomp x r (by omega) hrn
    rw [hall] at hc
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hc
    rw [← rowsOf_succ] at hc
    exact ih (r + 1) (by omega) hc

/-! ### The tests at the end -/

/-- What `verifyArrangement` checks. -/
theorem verifyArrangement_spec {n : ℕ} {rows : List (List ℕ)} {m : ℕ} {F : ℕ → ℕ → ℕ}
    {π : List ℕ} (h : verifyArrangement n rows m F π = true) :
    π.length = n ∧ (∀ x ∈ π, x < n) ∧ (∀ x, x < n → x ∈ π) ∧ π.getD 0 0 = 0 ∧ n % m = 0 ∧
      ∀ x y, x < n → y < n → entry rows (π.getD x 0) (π.getD y 0) = F (x % m) (y % m) := by
  simp only [verifyArrangement, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun x y hx hy => h6 x hx y hy⟩

theorem realLeaf_spec {n : ℕ} {rows : List (List ℕ)} (h : realLeaf n rows = true) :
    ∃ kp ∈ [0, 1, 2, 3], ∃ form ∈ formsOf kp, ∃ π,
      verifyArrangement n rows (2 ^ kp) (fun u v => 2 * realForm kp form u v) π = true := by
  simp only [realLeaf, List.any_eq_true] at h
  obtain ⟨kp, hkp, form, hform, h⟩ := h
  refine ⟨kp, hkp, form, hform, ?_⟩
  split at h
  · exact ⟨_, h⟩
  · exact absurd h (by simp)

theorem phaseLeaf_spec {n : ℕ} {rows : List (List ℕ)} (h : phaseLeaf n rows = true) :
    (∃ bm ∈ twelveForms, ∃ π, verifyArrangement n rows bm.2 (bitForm bm.1) π = true) ∨
      loopPathFails n rows = true := by
  simp only [phaseLeaf, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨bm, hbm, h⟩ | h
  · left
    refine ⟨bm, hbm, ?_⟩
    split at h
    · exact ⟨_, h⟩
    · exact absurd h (by simp)
  · exact Or.inr h

theorem loopPathFails_spec {n : ℕ} {rows : List (List ℕ)} (h : loopPathFails n rows = true) :
    ∃ y y', y < n ∧ y' < n ∧ loopPathRow n rows y ≠ (0, 0) ∧ loopPathRow n rows y' ≠ (0, 0) ∧
      (loopPathRow n rows y).1 * (loopPathRow n rows y).1 +
          (loopPathRow n rows y).2 * (loopPathRow n rows y).2 ≠
        (loopPathRow n rows y').1 * (loopPathRow n rows y').1 +
          (loopPathRow n rows y').2 * (loopPathRow n rows y').2 := by
  simp only [loopPathFails, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨y, hy, y', hy', ⟨h1, h2⟩, h3⟩ := h
  exact ⟨y, y', hy, hy', h1, h2, h3⟩

theorem loopPathRow_eq (n : ℕ) (rows : List (List ℕ)) (y : ℕ) :
    loopPathRow n rows y =
      ((((List.range n).map fun z => entry rows 0 z + entry rows y z + entry rows z z).map
          ipowRe).sum,
        (((List.range n).map fun z => entry rows 0 z + entry rows y z + entry rows z z).map
          ipowIm).sum) := by
  rw [loopPathRow]
  generalize ((List.range n).map fun z => entry rows 0 z + entry rows y z + entry rows z z) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, add_comm]

end SymPlGH.Paper.OrderEightFamily.Cores
