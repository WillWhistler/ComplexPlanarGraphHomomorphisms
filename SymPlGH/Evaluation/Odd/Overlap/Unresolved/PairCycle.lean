module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PathSum

/-!
# The overlap of a canonical cycle of pairs

See Lemma 10.8 and Theorem 15.22.

A canonical cycle of `k ≥ 1` pairs occupies the positions `0, …, 2k - 1`: the first list has the
blocks `[2j, 2j + 1]` with spinors `a_j`, the second the blocks `[2j + 1, 2j + 2]` (the last one
`[2k - 1, 0]`) with spinors `b_j`. Its overlap is a sum along the closed path
`y_0, y_1, …, y_{2k-1}, y_0` of the matrices `a_0, conj b_0, a_1, …, conj b_{k-1}`, the first one
multiplied by the sign `(-1)^{p(y_0)(Π + 1)}`, `Π` the sum of the parities of the `a_j`
(`overlapValue_cycle`): the only inversions of the second list are those of the position `0`,
listed last, with all the others, and on the support of the first product the parities of all
positions add up to `Π`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The first block list of a canonical cycle of `k` pairs. -/
def cycleA {m k : ℕ} (as : Fin k → Fin m) : List (Block m) :=
  List.ofFn fun j => (as j, [2 * j.val, 2 * j.val + 1])

/-- The second block list of a canonical cycle of `k` pairs. -/
def cycleB {m k : ℕ} (bs : Fin k → Fin m) : List (Block m) :=
  List.ofFn fun j => (bs j, [2 * j.val + 1, (2 * j.val + 2) % (2 * k)])

/-- A flat map over `ofFn` as a flat map over the range. -/
theorem flatMap_ofFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → List β) :
    (List.ofFn f).flatMap g = (List.range n).flatMap fun j => if h : j < n then g (f ⟨j, h⟩) else [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatMap_append, List.range_succ,
      List.flatMap_append, ih]
    congr 1
    · apply List.flatMap_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      simp [hj', show j < n + 1 by omega]
    · simp
      rfl

/-- The positions of the ket cycle blocks are `0, …, 2k - 1`. -/
theorem positions_cycleA {m k : ℕ} (as : Fin k → Fin m) :
    positions (cycleA as) = List.range (2 * k) := by
  unfold positions cycleA
  rw [flatMap_ofFn]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      List.range_succ, List.range_succ, List.append_assoc]
    have e := ih (fun j => as j.castSucc)
    rw [← e]
    congr 1
    · apply List.flatMap_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      simp [hj', show j < k + 1 by omega]
    · simp

/-- Listing `2j + 1, 2j + 2` for `j < n` gives the range from one of length `2n`. -/
theorem range'_one_two_mul : ∀ n : ℕ,
    (List.range n).flatMap (fun j => [2 * j + 1, 2 * j + 2]) = List.range' 1 (2 * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, range'_one_two_mul n,
      show 2 * (n + 1) = 2 * n + 2 by ring, ← List.range'_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range', List.cons.injEq,
      and_true]
    omega

/-- The positions of the bra cycle blocks are `1, …, 2k - 1, 0`. -/
theorem positions_cycleB {m k : ℕ} (bs : Fin k → Fin m) (hk : 0 < k) :
    positions (cycleB bs) = List.range' 1 (2 * k - 1) ++ [0] := by
  unfold positions cycleB
  rw [flatMap_ofFn]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ, List.flatMap_append]
  have e : (List.range n).flatMap (fun j => if h : j < n + 1 then
      [2 * (⟨j, h⟩ : Fin (n + 1)).val + 1, (2 * (⟨j, h⟩ : Fin (n + 1)).val + 2) % (2 * (n + 1))] else []) =
      (List.range n).flatMap (fun j => [2 * j + 1, 2 * j + 2]) := by
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [show j < n + 1 by omega, ↓reduceDIte]
    rw [Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [e, range'_one_two_mul]
  simp only [show n < n + 1 by omega, ↓reduceDIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show (2 * n + 2) % (2 * (n + 1)) = 0 by rw [show 2 * n + 2 = 2 * (n + 1) by ring]; simp,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, List.range'_concat]
  simp [Nat.add_comm]

/-- A list sum over the range is a finset sum. -/
theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
      Finset.sum_range_succ]; simp

/-- A sum over `2k` terms grouped in consecutive pairs. -/
theorem sum_range_two_mul {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ k, ∑ i ∈ Finset.range (2 * k), f i = ∑ j ∈ Finset.range k, (f (2 * j) + f (2 * j + 1))
  | 0 => rfl
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun j => f (2 * j) + f (2 * j + 1)), sum_range_two_mul f k]
    abel

/-- The Koszul sign of the positions `1, …, n` followed by `0` is `q 0` times the sum of the
    parities `q 1, …, q n`. -/
theorem kz_range'_zero (q : ℕ → ZMod 2) (n : ℕ) :
    kz q (List.range' 1 n ++ [0]) = q 0 * ((List.range' 1 n).map q).sum := by
  rw [kz_append, kz_eq_zero_of_sorted q (List.pairwise_lt_range' (s := 1) (n := n))]
  simp only [kz, List.map_nil, List.sum_nil, add_zero, zero_add, crossR, List.map_cons]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x hx
  have : 0 < x := by have := List.mem_range'.mp hx; omega
  simp [this, mul_comm]

/-- The term of the overlap of a canonical cycle at a list of basis indices. -/
def cycleTerm (spinors : SpinorList L S) (conj : L.K →+* L.K) (cw : List (Fin S.types))
    (tot : ZMod 2) {k : ℕ} (as bs : Fin k → Fin spinors.size) (y : List ℕ) : L.K :=
  signOf L (parL cw y 0 * (tot + 1)) *
    ∏ j : Fin k, (spinors.coeff (as j) [y.getD (2 * j) 0, y.getD (2 * j + 1) 0] *
      conj (spinors.coeff (bs j) [y.getD (2 * j + 1) 0, y.getD ((2 * j + 2) % (2 * k)) 0]))

/-- **The overlap of a canonical cycle of pairs.** -/
theorem overlapValue_cycle (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {cw : List (Fin S.types)} {k : ℕ} (hk : 0 < k) (as bs : Fin k → Fin spinors.size)
    (hv : OverlapValid spinors (cw, cycleA as, cycleB bs)) :
    overlapValue spinors conj (cw, cycleA as, cycleB bs) =
      ∑ y ∈ Factor.validLists cw, cycleTerm spinors conj cw (∑ j, par (as j)) as bs y := by
  rw [overlapValue_eq_sum_lists]
  apply Finset.sum_congr rfl
  intro y hy
  have hA : productValueL spinors cw (cycleA as) y =
      ∏ j : Fin k, spinors.coeff (as j) [y.getD (2 * j) 0, y.getD (2 * j + 1) 0] := by
    unfold productValueL
    rw [positions_cycleA, kz_eq_zero_of_sorted _ List.pairwise_lt_range]
    simp [signOf, cycleA, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  have hB : productValueL spinors cw (cycleB bs) y =
      signOf L (parL cw y 0 * ((List.range' 1 (2 * k - 1)).map (parL cw y)).sum) *
        ∏ j : Fin k, spinors.coeff (bs j)
          [y.getD (2 * j + 1) 0, y.getD ((2 * j + 2) % (2 * k)) 0] := by
    unfold productValueL
    rw [positions_cycleB bs hk, kz_range'_zero]
    congr 1
    simp only [cycleB, List.map_ofFn, List.prod_ofFn, Function.comp_def, List.map_cons, List.map_nil]
  set q := parL cw y
  simp only [hA, hB, map_mul, signOf_conj, map_prod]
  unfold cycleTerm
  rw [Finset.prod_mul_distrib]
  by_cases hz : ∏ j : Fin k, spinors.coeff (as j) [y.getD (2 * j) 0, y.getD (2 * j + 1) 0] = 0
  · rw [hz]; ring
  · have hnz : ∀ j : Fin k, spinors.coeff (as j) [y.getD (2 * j) 0, y.getD (2 * j + 1) 0] ≠ 0 :=
      fun j h0 => hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hblock : ∀ j : Fin k, q (2 * j) + q (2 * j + 1) = par (as j) := by
      intro j
      have hβ : (as j, [2 * j.val, 2 * j.val + 1]) ∈ cycleA as := by
        unfold cycleA; exact List.mem_ofFn.mpr ⟨j, rfl⟩
      have hfit := hv.1.1.2 _ hβ
      have := hpar (as j) _ (letters_mem_fits hy hfit) (hnz j)
      rw [← this, ← parL_sum_fits y _ _ hfit]
      simp [q]
    have htot : ((List.range' 1 (2 * k - 1)).map q).sum = (∑ j, par (as j)) + q 0 := by
      have h1 : ((List.range (2 * k)).map q).sum = q 0 + ((List.range' 1 (2 * k - 1)).map q).sum := by
        rw [List.range_eq_range', show 2 * k = (2 * k - 1) + 1 by omega, List.range'_succ]
        simp [show 2 * k - 1 + 1 - 1 = 2 * k - 1 by omega]
      have h2 : ((List.range (2 * k)).map q).sum = ∑ j, par (as j) := by
        rw [list_sum_range, sum_range_two_mul, ← Fin.sum_univ_eq_sum_range
          (fun j => q (2 * j) + q (2 * j + 1)) k]
        exact Finset.sum_congr rfl fun j _ => hblock j
      have key : ∀ a b c : ZMod 2, a = b + c → c = a + b := by decide
      exact key _ _ _ (h1.symm.trans h2).symm
    rw [htot]
    have hsq : q 0 * (∑ j, par (as j) + q 0) = q 0 * (∑ j, par (as j) + 1) := by
      have : ∀ a b : ZMod 2, a * (b + a) = a * (b + 1) := by decide
      exact this _ _
    rw [hsq]
    ring

end SymPlGH.Evaluation.Odd.Overlap
