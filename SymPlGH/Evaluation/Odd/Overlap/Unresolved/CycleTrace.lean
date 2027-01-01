module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWalks

/-!
# The overlap of a canonical cycle as a trace

See Lemma 10.8.

For a canonical cycle of `k ≥ 1` pairs on the word `t_0 :: ts`, the sum of `cycleTerm` over the
lists of basis indices is the closed path sum of the functions `cycleFuns` (the first-list
coordinates, the first one with the sign `(-1)^{p(a)(Π + 1)}`, alternating with the conjugated
second-list coordinates), hence the trace of the product of the padded matrices
(`sum_cycleTerm_eq_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The function at step `i` of a canonical cycle: `a_j` at even steps (with the sign at step `0`)
and `conj b_j` at odd steps, `j = i / 2`. -/
def cycleFun (spinors : SpinorList L S) (conj : L.K →+* L.K) (t₀ : Fin S.types) (tot : ZMod 2)
    {k : ℕ} (as bs : Fin k → Fin spinors.size) (i : ℕ) : ℕ → ℕ → L.K :=
  if h : i / 2 < k then
    if i % 2 = 0 then
      fun a b => (if i = 0 then signOf L (S.parity t₀ a * (tot + 1)) else 1) *
        spinors.coeff (as ⟨i / 2, h⟩) [a, b]
    else fun a b => conj (spinors.coeff (bs ⟨i / 2, h⟩) [a, b])
  else fun _ _ => 0

/-- The functions along a canonical cycle. -/
def cycleFuns (spinors : SpinorList L S) (conj : L.K →+* L.K) (t₀ : Fin S.types) (tot : ZMod 2)
    {k : ℕ} (as bs : Fin k → Fin spinors.size) : List (ℕ → ℕ → L.K) :=
  (List.range (2 * k)).map (cycleFun spinors conj t₀ tot as bs)

/-- Reading the cycle function list at `i` gives the `i`-th cycle function. -/
theorem getD_cycleFuns (spinors : SpinorList L S) (conj : L.K →+* L.K) (t₀ : Fin S.types)
    (tot : ZMod 2) {k : ℕ} (as bs : Fin k → Fin spinors.size) {i : ℕ} (hi : i < 2 * k)
    (d : ℕ → ℕ → L.K) :
    (cycleFuns spinors conj t₀ tot as bs).getD i d = cycleFun spinors conj t₀ tot as bs i := by
  unfold cycleFuns
  rw [List.getD_eq_getElem _ _ (by simp; exact hi)]
  simp

/-- A product over `2k` terms is the product over `j < k` of the consecutive pairs `f (2j) * f (2j
    + 1)`. -/
theorem prod_range_two_mul {M : Type} [CommMonoid M] (f : ℕ → M) :
    ∀ k, ∏ i ∈ Finset.range (2 * k), f i = ∏ j ∈ Finset.range k, (f (2 * j) * f (2 * j + 1))
  | 0 => rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ (fun j => f (2 * j) * f (2 * j + 1)), prod_range_two_mul f k]
    exact mul_assoc _ _ _

/-- The term of a canonical cycle is the chain product along the closed path. -/
theorem cycleTerm_eq_chainProd (spinors : SpinorList L S) (conj : L.K →+* L.K) (t₀ : Fin S.types)
    (ts : List (Fin S.types)) (tot : ZMod 2) {k : ℕ} (hk : 0 < k) (hlen : ts.length + 1 = 2 * k)
    (as bs : Fin k → Fin spinors.size) (a : ℕ) (y : List ℕ) (hy : y.length = ts.length) :
    cycleTerm spinors conj (t₀ :: ts) tot as bs (a :: y) =
      chainProd (cycleFuns spinors conj t₀ tot as bs) (a :: y ++ [a]) := by
  unfold cycleTerm chainProd cycleFuns
  rw [List.length_map, List.length_range, prod_range_two_mul]
  have hz : ∀ i, i < 2 * k → (a :: y ++ [a]).getD i 0 = (a :: y).getD i 0 := by
    intro i hi
    rw [List.getD_append _ _ _ _ (by simp; omega)]
  have hz2 : (a :: y ++ [a]).getD (2 * k) 0 = a := by
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp [show 2 * k - (y.length + 1) = 0 by omega]
  have hpar : parL (t₀ :: ts) (a :: y) 0 = S.parity t₀ a := by simp [parL]
  rw [hpar, ← Fin.prod_univ_eq_prod_range]
  have key : ∀ j : Fin k,
      ((List.range (2 * k)).map (cycleFun spinors conj t₀ tot as bs)).getD (2 * j) (fun _ _ => 0)
          ((a :: y ++ [a]).getD (2 * j) 0) ((a :: y ++ [a]).getD (2 * j + 1) 0) *
        ((List.range (2 * k)).map (cycleFun spinors conj t₀ tot as bs)).getD (2 * j + 1) (fun _ _ => 0)
          ((a :: y ++ [a]).getD (2 * j + 1) 0) ((a :: y ++ [a]).getD (2 * j + 2) 0) =
      (if j = ⟨0, hk⟩ then signOf L (S.parity t₀ a * (tot + 1)) else 1) *
        (spinors.coeff (as j) [(a :: y).getD (2 * j) 0, (a :: y).getD (2 * j + 1) 0] *
          conj (spinors.coeff (bs j) [(a :: y).getD (2 * j + 1) 0,
            (a :: y).getD ((2 * j + 2) % (2 * k)) 0])) := by
    intro j
    have hj := j.isLt
    have hc := getD_cycleFuns spinors conj t₀ tot as bs (i := 2 * j.val) (by omega) (fun _ _ => 0)
    have hc' := getD_cycleFuns spinors conj t₀ tot as bs (i := 2 * j.val + 1) (by omega) (fun _ _ => 0)
    unfold cycleFuns at hc hc'
    rw [hc, hc']
    have e1 : (2 * j.val) / 2 < k := by omega
    have e2 : (2 * j.val + 1) / 2 < k := by omega
    unfold cycleFun
    simp only [e1, e2, ↓reduceDIte]
    have f1 : (2 * j.val) % 2 = 0 := by omega
    have f2 : (2 * j.val + 1) % 2 ≠ 0 := by omega
    have g1 : (⟨(2 * j.val) / 2, e1⟩ : Fin k) = j := Fin.ext (by simp)
    have g2 : (⟨(2 * j.val + 1) / 2, e2⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [f1, f2, ↓reduceIte, g1, g2]
    rw [hz _ (by omega), hz _ (by omega)]
    have hlast : (a :: y ++ [a]).getD (2 * j.val + 2) 0 =
        (a :: y).getD ((2 * j.val + 2) % (2 * k)) 0 := by
      by_cases h : 2 * j.val + 2 < 2 * k
      · rw [Nat.mod_eq_of_lt h, hz _ h]
      · have : 2 * j.val + 2 = 2 * k := by omega
        rw [this, hz2, Nat.mod_self]
        simp
    rw [hlast]
    by_cases h : j = ⟨0, hk⟩
    · subst h; simp; ring
    · have : 2 * j.val ≠ 0 := fun h' => h (Fin.ext (by simp; omega))
      simp [h, this]
  rw [Finset.prod_congr rfl fun j _ => key j,
    Finset.prod_mul_distrib (f := fun j : Fin k => if j = ⟨0, hk⟩ then
      signOf L (S.parity t₀ a * (tot + 1)) else 1),
    Finset.prod_ite_eq' Finset.univ (⟨0, hk⟩ : Fin k) (fun _ => signOf L (S.parity t₀ a * (tot + 1)))]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.prod_mul_distrib]

/-- The product of a padded path vanishes on rows beyond the first block. -/
theorem padPath_prod_row_zero {K : Type} [CommRing K] (n r : ℕ) (f : ℕ → ℕ → K)
    (fs : List (ℕ → ℕ → K)) (ts : List (Fin S.types)) (last : ℕ) (a b : Fin n) (ha : ¬ a.val < r)
    (hlen : fs.length = ts.length) :
    (padPath n r (f :: fs) ts last).prod a b = 0 := by
  cases fs with
  | nil =>
    cases ts with
    | nil => simp [padPath, padMatrix, ha]
    | cons t ts => simp at hlen
  | cons g fs =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [padPath, List.prod_cons, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      simp [padMatrix, ha]

/-- **The overlap sum of a canonical cycle is the trace of the product of its padded matrices.** -/
theorem sum_cycleTerm_eq_trace (spinors : SpinorList L S) (conj : L.K →+* L.K) (t₀ : Fin S.types)
    (ts : List (Fin S.types)) (tot : ZMod 2) {k : ℕ} (hk : 0 < k) (hlen : ts.length + 1 = 2 * k)
    (as bs : Fin k → Fin spinors.size) (n : ℕ) (hn : ∀ t ∈ t₀ :: ts, S.spin t ≤ n) :
    ∑ y ∈ Factor.validLists (t₀ :: ts), cycleTerm spinors conj (t₀ :: ts) tot as bs y =
      Matrix.trace (padPath n (S.spin t₀) (cycleFuns spinors conj t₀ tot as bs) ts (S.spin t₀)).prod := by
  have hfs : (cycleFuns spinors conj t₀ tot as bs).length = ts.length + 1 := by
    simp [cycleFuns, hlen]
  rw [sum_validLists_cons]
  have step : ∀ a ∈ Finset.range (S.spin t₀),
      ∑ y ∈ Factor.validLists ts, cycleTerm spinors conj (t₀ :: ts) tot as bs (a :: y) =
        pathSum (S := S) (cycleFuns spinors conj t₀ tot as bs) ts a a := by
    intro a _
    rw [pathSum_eq_sum _ _ _ _ hfs]
    apply Finset.sum_congr rfl
    intro y hy
    have hyl := ((Factor.mem_validLists ts y).mp hy).1
    rw [cycleTerm_eq_chainProd spinors conj t₀ ts tot hk hlen as bs a y hyl]
  rw [Finset.sum_congr rfl step]
  unfold Matrix.trace
  have ht0 : S.spin t₀ ≤ n := hn t₀ (by simp)
  have hts : ∀ t ∈ ts, S.spin t ≤ n := fun t h => hn t (List.mem_cons_of_mem _ h)
  have key : ∀ a : Fin n, Matrix.diag (padPath n (S.spin t₀) (cycleFuns spinors conj t₀ tot as bs) ts
      (S.spin t₀)).prod a = if a.val < S.spin t₀ then
        pathSum (S := S) (cycleFuns spinors conj t₀ tot as bs) ts a a else 0 := by
    intro a
    by_cases ha : a.val < S.spin t₀
    · simp only [ha, ↓reduceIte, Matrix.diag]
      exact (pathSum_eq_prod n _ ts _ _ hfs hts a a ha ha).symm
    · simp only [ha, ↓reduceIte, Matrix.diag]
      obtain ⟨f, fs, hf⟩ : ∃ f fs, cycleFuns spinors conj t₀ tot as bs = f :: fs := by
        rcases h : cycleFuns spinors conj t₀ tot as bs with _ | ⟨f, fs⟩
        · rw [h] at hfs; simp at hfs
        · exact ⟨f, fs, rfl⟩
      rw [hf]
      have : fs.length = ts.length := by rw [hf] at hfs; simpa using hfs
      exact padPath_prod_row_zero n _ f fs ts _ a a ha this
  rw [Finset.sum_congr rfl fun a _ => key a,
    Fin.sum_univ_eq_sum_range (fun a => if a < S.spin t₀ then
      pathSum (S := S) (cycleFuns spinors conj t₀ tot as bs) ts a a else 0) n, ← Finset.sum_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end SymPlGH.Evaluation.Odd.Overlap
