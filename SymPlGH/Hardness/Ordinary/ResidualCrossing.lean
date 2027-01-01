module

public import SymPlGH.Hardness.Ordinary.ClosedUnits

/-!
# A plane calculus with a literal crossing

Lemma 37.2 and Section 34 (the literal
crossings of code wires) and Section 38.

In a plane calculus containing a literal crossing
`χ(a, b, c, d) = [a = c] [b = d]` at four slots:

* the last two slots of a member can be exchanged (`swapEnd_mem`), so every
  permutation of slots keeps membership;
* the last two slots can be identified (`mergeEnd_mem`, by the three-slot
  equality, without the crossing);
* the pointwise product of two members on the same word is a member
  (`hadamard_mem`), hence all pointwise powers (`pow_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [Fintype A] (P : PlaneCalculus A)

/-- A literal crossing: `χ(a, b, c, d) = [a = c] [b = d]` on words of length
four. -/
def IsCrossing (χ : List A → ℂ) : Prop :=
  ∀ a b c d : A, χ [a, b, c, d] = if a = c ∧ b = d then 1 else 0

omit [Fintype A] in
/-- A list of length `m + 2` is `r ++ [a, b]` with `r` of length `m`. -/
theorem exists_split_two {m : ℕ} {l : List A} (hl : l.length = m + 2) :
    ∃ r a b, l = r ++ [a, b] ∧ r.length = m := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (l.drop m).length = 2 by simp; omega)
  exact ⟨l.take m, a, b, by rw [← hab, List.take_append_drop], by simp; omega⟩

omit [Fintype A] in
/-- Taking and dropping `m + 1` entries of `r ++ x :: t`, with `r` of length `m`, gives `r ++ [x]`
    and `t`. -/
theorem take_drop_split (r : List A) (x : A) (t : List A) {m : ℕ} (hr : r.length = m) :
    (r ++ x :: t).take (m + 1) = r ++ [x] ∧ (r ++ x :: t).drop (m + 1) = t := by
  have e : r ++ x :: t = (r ++ [x]) ++ t := by simp
  have hl : (r ++ [x]).length = m + 1 := by simp [hr]
  rw [e, List.take_left' hl, List.drop_left' hl]
  exact ⟨rfl, rfl⟩

/-- **Exchanging the last two slots** through a literal crossing. -/
theorem swapEnd_mem {χ : List A → ℂ} (hχ : χ ∈ P.mem 4) (cross : IsCrossing χ) {m : ℕ}
    {f : List A → ℂ} (hf : f ∈ P.mem (m + 2)) :
    (fun l => f (l.take m ++ (l.drop m).reverse)) ∈ P.mem (m + 2) := by
  have j := P.juxt hf hχ
  have c1 := P.contract (m := m + 1) (k := 3) (P.mem_cast j (by omega : m + 2 + 4 = m + 1 + 2 + 3))
  have c2 := P.contract (m := m) (k := 2) (P.mem_cast c1 (by omega : m + 1 + 3 = m + 2 + 2))
  refine P.congr c2 fun l hl => ?_
  obtain ⟨r, c, d, rfl, hr⟩ := exists_split_two hl
  simp only [List.take_left' hr, List.drop_left' hr]
  have e : ∀ z z1 : A,
      (r ++ z :: z :: [c, d]).take (m + 1) ++ z1 :: z1 :: (r ++ z :: z :: [c, d]).drop (m + 1) =
        (r ++ [z]) ++ z1 :: (z1 :: z :: [c, d]) := fun z z1 => by
    rw [(take_drop_split r z (z :: [c, d]) hr).1, (take_drop_split r z (z :: [c, d]) hr).2]
  simp only [e]
  have e2 : ∀ z z1 : A, ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).take (m + 2) = (r ++ [z]) ++ [z1] ∧
      ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).drop (m + 2) = z1 :: z :: [c, d] := fun z z1 =>
    take_drop_split (r ++ [z]) z1 _ (by simp [hr])
  simp only [fun z z1 => (e2 z z1).1, fun z z1 => (e2 z z1).2]
  have hc : ∀ z z1 : A, χ [z1, z, c, d] = if z1 = c ∧ z = d then 1 else 0 := fun z z1 => cross z1 z c d
  simp only [hc, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single d (fun z _ hz => Finset.sum_eq_zero fun z1 _ => by simp [hz])
    (fun h => absurd (Finset.mem_univ d) h)]
  rw [Finset.sum_eq_single c (fun z1 _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ c) h)]
  simp

/-- **Identifying the last two slots** by the three-slot equality. -/
theorem mergeEnd_mem {m : ℕ} {f : List A → ℂ} (hf : f ∈ P.mem (m + 2)) :
    (fun l => f (l ++ l.drop m)) ∈ P.mem (m + 1) := by
  have j := P.juxt hf P.equality
  have c1 := P.contract (m := m + 1) (k := 2) (P.mem_cast j (by omega : m + 2 + 3 = m + 1 + 2 + 2))
  have c2 := P.contract (m := m) (k := 1) (P.mem_cast c1 (by omega : m + 1 + 2 = m + 2 + 1))
  refine P.congr c2 fun l hl => ?_
  obtain ⟨r, e, rfl⟩ : ∃ r e, l = r ++ [e] := ⟨l.dropLast, l.getLast (by
    intro h; rw [h] at hl; simp at hl), (List.dropLast_append_getLast _).symm⟩
  have hr : r.length = m := by simp at hl; omega
  simp only [List.take_left' hr, List.drop_left' hr]
  have e1 : ∀ z : A, (r ++ z :: z :: [e]).take (m + 1) = r ++ [z] ∧
      (r ++ z :: z :: [e]).drop (m + 1) = z :: [e] := fun z => take_drop_split r z _ hr
  simp only [fun z => (e1 z).1, fun z => (e1 z).2]
  have e2 : ∀ z z1 : A, ((r ++ [z]) ++ z1 :: (z1 :: z :: [e])).take (m + 2) = (r ++ [z]) ++ [z1] ∧
      ((r ++ [z]) ++ z1 :: (z1 :: z :: [e])).drop (m + 2) = z1 :: z :: [e] := fun z z1 =>
    take_drop_split (r ++ [z]) z1 _ (by simp [hr])
  simp only [fun z z1 => (e2 z z1).1, fun z z1 => (e2 z z1).2]
  have hq : ∀ z z1 : A, (eqThree [z1, z, e] : ℂ) = if z1 = z ∧ z = e then 1 else 0 := fun _ _ => rfl
  simp only [hq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single e (fun z _ hz => Finset.sum_eq_zero fun z1 _ => by simp [hz])
    (fun h => absurd (Finset.mem_univ e) h)]
  rw [Finset.sum_eq_single e (fun z1 _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ e) h)]
  simp

/-! ### Permutations of slots -/

/-- A list of length `n` with its entries permuted by `σ`. -/
def permList {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List A) : List A :=
  if h : l.length = n then List.ofFn fun i => l.get (Fin.cast h.symm (σ i)) else l

omit [Fintype A] in
/-- Permuting a list preserves its length. -/
theorem permList_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List A) :
    (permList σ l).length = l.length := by
  unfold permList
  split_ifs with h
  · simp [h]
  · rfl

omit [Fintype A] in
/-- Entry `i` of the permuted list is the entry of the original list at the permuted index. -/
theorem permList_getElem {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : List A) (hl : l.length = n) (i : ℕ)
    (hi : i < (permList σ l).length) :
    (permList σ l)[i] = l[(σ ⟨i, by rw [permList_length, hl] at hi; exact hi⟩ : Fin n).val]'(by
      have := (σ ⟨i, by rw [permList_length, hl] at hi; exact hi⟩).isLt; omega) := by
  subst hl
  simp [permList]

omit [Fintype A] in
/-- Permuting by a product is permuting in turn. -/
theorem permList_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (l : List A) (hl : l.length = n) :
    permList (σ * τ) l = permList τ (permList σ l) := by
  have h2 : (permList σ l).length = n := by rw [permList_length, hl]
  apply List.ext_getElem (by rw [permList_length, permList_length, permList_length])
  intro i h1 h3
  rw [permList_getElem _ _ hl, permList_getElem _ _ h2, permList_getElem _ _ hl]
  simp [Equiv.Perm.mul_apply]

omit [Fintype A] in
/-- Permuting by the identity leaves the list unchanged. -/
theorem permList_one {n : ℕ} (l : List A) (hl : l.length = n) : permList (1 : Equiv.Perm (Fin n)) l = l := by
  apply List.ext_getElem (by rw [permList_length])
  intro i h1 h2
  rw [permList_getElem _ _ hl]
  simp

/-- Membership is kept under the permutation `σ` of slots. -/
def PermKeeps {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ f ∈ P.mem n, (fun l => f (permList σ l)) ∈ P.mem n

/-- The identity permutation keeps the calculus. -/
theorem permKeeps_one {n : ℕ} : PermKeeps P (1 : Equiv.Perm (Fin n)) := fun f hf =>
  P.congr hf fun l hl => by rw [permList_one l hl]

/-- The product of two permutations keeping the calculus keeps it. -/
theorem permKeeps_mul {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (hσ : PermKeeps P σ) (hτ : PermKeeps P τ) :
    PermKeeps P (σ * τ) := fun f hf =>
  P.congr (hσ _ (hτ f hf)) fun l hl => by rw [permList_mul σ τ l hl]

/-- Every power of a permutation keeping the calculus keeps it. -/
theorem permKeeps_pow {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : PermKeeps P σ) :
    ∀ k : ℕ, PermKeeps P (σ ^ k)
  | 0 => by rw [pow_zero]; exact permKeeps_one P
  | k + 1 => by rw [pow_succ]; exact permKeeps_mul P (permKeeps_pow hσ k) hσ

/-- The inverse of a permutation keeping the calculus keeps it. -/
theorem permKeeps_inv {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : PermKeeps P σ) : PermKeeps P σ⁻¹ := by
  have h : σ⁻¹ = σ ^ (orderOf σ - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
      pow_orderOf_eq_one]
  rw [h]
  exact permKeeps_pow P hσ _

omit [Fintype A] in
/-- Entries at equal indices are equal. -/
theorem getElem_idx_eq (l : List A) {j k : ℕ} (h : j = k) (hj : j < l.length) (hk : k < l.length) :
    l[j] = l[k] := by
  subst h; rfl

omit [Fintype A] in
/-- Permuting by the rotation of `Fin (n + 2)` is rotation by one. -/
theorem permList_finRotate {n : ℕ} (l : List A) (hl : l.length = n + 2) :
    permList (finRotate (n + 2)) l = l.rotate 1 := by
  apply List.ext_getElem (by rw [permList_length, List.length_rotate])
  intro i h1 h2
  rw [permList_getElem _ _ hl, List.getElem_rotate]
  have hi : i < n + 2 := by rw [permList_length, hl] at h1; exact h1
  apply getElem_idx_eq
  have := coe_finRotate (n := n + 1) ⟨i, hi⟩
  rw [this]
  conv_rhs => rw [hl]
  split_ifs with h
  · have hi' : i = n + 1 := by simpa [Fin.ext_iff] using h
    subst hi'
    simp
  · have hi' : i ≠ n + 1 := fun e => h (Fin.ext (by simp [e]))
    rw [Nat.mod_eq_of_lt (by omega)]

omit [Fintype A] in
/-- Permuting by the end swap reverses the last two entries. -/
theorem permList_swapEnd {n : ℕ} (l : List A) (hl : l.length = n + 2) :
    permList (Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) (finRotate (n + 2) ⟨n, by omega⟩)) l =
      l.take n ++ (l.drop n).reverse := by
  have hrot : finRotate (n + 2) ⟨n, by omega⟩ = ⟨n + 1, by omega⟩ := by
    apply Fin.ext
    rw [coe_finRotate (n := n + 1)]
    split_ifs with h
    · simp [Fin.ext_iff] at h
    · rfl
  rw [hrot]
  obtain ⟨r, a, b, rfl, hr⟩ := exists_split_two hl
  apply List.ext_getElem (by rw [permList_length]; simp [hr])
  intro i h1 h2
  rw [permList_getElem _ _ hl]
  have hi : i < n + 2 := by rw [permList_length, hl] at h1; exact h1
  simp only [List.take_left' hr, List.drop_left' hr, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rcases lt_trichotomy i n with h | rfl | h
  · have hv : ((Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩) ⟨i, hi⟩ : ℕ) = i := by
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    rw [getElem_idx_eq _ hv _ (by simp [hr]; omega)]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  · have hv : ((Equiv.swap (⟨i, by omega⟩ : Fin (i + 2)) ⟨i + 1, by omega⟩) ⟨i, hi⟩ : ℕ) = i + 1 := by
      rw [Equiv.swap_apply_left]
    rw [getElem_idx_eq _ hv _ (by simp [hr])]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp [hr]
  · have hi' : i = n + 1 := by omega
    subst hi'
    have hv : ((Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, by omega⟩) ⟨n + 1, hi⟩ : ℕ) = n := by
      rw [Equiv.swap_apply_right]
    rw [getElem_idx_eq _ hv _ (by simp [hr])]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp [hr]

/-- **Every permutation of slots keeps membership** in a plane calculus with
a literal crossing (the rotation and the exchange of the last two slots
generate all permutations). -/
theorem permKeeps_all {χ : List A → ℂ} (hχ : χ ∈ P.mem 4) (cross : IsCrossing χ) {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) : PermKeeps P σ := by
  let x : Fin (n + 2) := ⟨n, by omega⟩
  have hcl := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := n)) supportFinset_finRotate x
  have hσ : σ ∈ Subgroup.closure {finRotate (n + 2), Equiv.swap x (finRotate (n + 2) x)} := by
    rw [hcl]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · intro f hf
      exact P.congr (P.rotate hf) fun l hl => by rw [permList_finRotate l hl]
    · intro f hf
      exact P.congr (swapEnd_mem P hχ cross hf) fun l hl => by rw [permList_swapEnd l hl]
  | one => exact permKeeps_one P
  | mul _ _ _ _ h1 h2 => exact permKeeps_mul P h1 h2
  | inv _ _ h => exact permKeeps_inv P h

/-! ### Pointwise products -/

/-- The entries at even positions. -/
def evens : List A → List A
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

/-- The entries at odd positions. -/
def odds : List A → List A
  | [] => []
  | [_] => []
  | _ :: b :: t => b :: odds t

omit [Fintype A] in
/-- Appending a pair adds one entry to the even and odd parts. -/
theorem evens_odds_append_pair : ∀ (j : ℕ) (w : List A), w.length = 2 * j → ∀ a b : A,
    evens (w ++ [a, b]) = evens w ++ [a] ∧ odds (w ++ [a, b]) = odds w ++ [b]
  | 0, w, hw, a, b => by
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]
    simp [evens, odds]
  | j + 1, c :: d :: t, hw, a, b => by
    obtain ⟨h1, h2⟩ := evens_odds_append_pair j t (by simp at hw; omega) a b
    simp [evens, odds, h1, h2]
  | j + 1, [], hw, _, _ => by simp at hw
  | j + 1, [_], hw, _, _ => by simp at hw; omega

omit [Fintype A] in
/-- A list of length `2 j` has even and odd parts of length `j`. -/
theorem length_evens_odds : ∀ (j : ℕ) (w : List A), w.length = 2 * j →
    (evens w).length = j ∧ (odds w).length = j
  | 0, w, hw => by rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]; simp [evens, odds]
  | j + 1, c :: d :: t, hw => by
    obtain ⟨h1, h2⟩ := length_evens_odds j t (by simp at hw; omega)
    simp [evens, odds, h1, h2]
  | j + 1, [], hw => by simp at hw
  | j + 1, [_], hw => by simp at hw; omega

omit [Fintype A] in
/-- Entry `i` of the even part is entry `2 i` of the list. -/
theorem getElem_evens : ∀ (j : ℕ) (w : List A) (hw : w.length = 2 * j) (i : ℕ) (hi : i < j),
    (evens w)[i]'(by rw [(length_evens_odds j w hw).1]; exact hi) = w[2 * i]'(by omega)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, c :: d :: t, hw, 0, _ => by simp [evens]
  | j + 1, c :: d :: t, hw, i + 1, hi => by
    have := getElem_evens j t (by simp at hw; omega) i (by omega)
    simp only [evens, List.getElem_cons_succ]
    rw [this]
    simp [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
  | j + 1, [], hw, _, _ => by simp at hw
  | j + 1, [_], hw, _, _ => by simp at hw; omega

omit [Fintype A] in
/-- Entry `i` of the odd part is entry `2 i + 1` of the list. -/
theorem getElem_odds : ∀ (j : ℕ) (w : List A) (hw : w.length = 2 * j) (i : ℕ) (hi : i < j),
    (odds w)[i]'(by rw [(length_evens_odds j w hw).2]; exact hi) = w[2 * i + 1]'(by omega)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, c :: d :: t, hw, 0, _ => by simp [odds]
  | j + 1, c :: d :: t, hw, i + 1, hi => by
    have := getElem_odds j t (by simp at hw; omega) i (by omega)
    simp only [odds, List.getElem_cons_succ]
    rw [this, getElem_idx_eq (d :: t) (show 2 * (i + 1) = 2 * i + 1 + 1 by omega) _
      (by simp at hw ⊢; omega)]
    rfl
  | j + 1, [], hw, _, _ => by simp at hw
  | j + 1, [_], hw, _, _ => by simp at hw; omega

/-- The unshuffle: the even positions followed by the odd positions. -/
def unshuffle (j : ℕ) : Equiv.Perm (Fin (2 * j)) where
  toFun i := if h : i.val < j then ⟨2 * i.val, by omega⟩ else ⟨2 * (i.val - j) + 1, by omega⟩
  invFun p := if h : p.val % 2 = 0 then ⟨p.val / 2, by omega⟩ else ⟨j + p.val / 2, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < j
    · simp [h]
    · simp only [h, ↓reduceDIte]
      split_ifs with h2
      · omega
      · simp; omega
  right_inv p := by
    apply Fin.ext
    by_cases h : p.val % 2 = 0
    · simp only [h, ↓reduceDIte]
      split_ifs with h2
      · simp; omega
      · omega
    · simp only [h, ↓reduceDIte]
      split_ifs with h2
      · omega
      · simp; omega

omit [Fintype A] in
/-- Permuting by the unshuffle gives the even part followed by the odd part. -/
theorem permList_unshuffle (j : ℕ) (w : List A) (hw : w.length = 2 * j) :
    permList (unshuffle j) w = evens w ++ odds w := by
  obtain ⟨he, ho⟩ := length_evens_odds j w hw
  apply List.ext_getElem (by rw [permList_length, List.length_append, he, ho, hw]; ring)
  intro i h1 h2
  rw [permList_getElem _ _ hw]
  have hi : i < 2 * j := by rw [permList_length, hw] at h1; exact h1
  by_cases h : i < j
  · rw [List.getElem_append_left (by omega), getElem_evens j w hw i h]
    apply getElem_idx_eq
    simp [unshuffle, h]
  · rw [List.getElem_append_right (by omega)]
    rw [getElem_odds j w hw (i - (evens w).length) (by omega)]
    apply getElem_idx_eq
    simp [unshuffle, h, he]

/-- **Pointwise products** of members in a plane calculus with a literal
crossing. -/
theorem hadamard_mem {χ : List A → ℂ} (hχ : χ ∈ P.mem 4) (cross : IsCrossing χ) {n : ℕ}
    {f g : List A → ℂ} (hf : f ∈ P.mem n) (hg : g ∈ P.mem n) :
    (fun l => f l * g l) ∈ P.mem n := by
  have hH := P.juxt hf hg
  -- the interleaved start
  have T0 : (fun l => f (evens l) * g (odds l)) ∈ P.mem (0 + 2 * (n - 0)) := by
    rcases n with _ | n
    · refine P.congr (P.mem_cast hH (by omega)) fun l hl => ?_
      rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)]
      simp [evens, odds]
    · have hk : PermKeeps P (unshuffle (n + 1)) := permKeeps_all P hχ cross (n := 2 * n) (unshuffle (n + 1))
      have h1 := hk _ (P.mem_cast hH (by omega : n + 1 + (n + 1) = 2 * (n + 1)))
      refine P.mem_cast (P.congr h1 fun l hl => ?_) (by omega)
      rw [permList_unshuffle (n + 1) l hl]
      obtain ⟨he, ho⟩ := length_evens_odds (n + 1) l hl
      simp [List.take_left' he, List.drop_left' he]
  have step : ∀ k, k ≤ n → (fun l => f (evens (l.drop k) ++ l.take k) * g (odds (l.drop k) ++ l.take k)) ∈
      P.mem (k + 2 * (n - k)) := by
    intro k
    induction k with
    | zero => intro _; exact P.congr T0 fun l _ => by simp
    | succ k ih =>
      intro hk
      have hT := ih (by omega)
      have hm := mergeEnd_mem P (m := k + 2 * (n - k - 1)) (P.mem_cast hT (by omega))
      have hr := P.rotate hm
      refine P.mem_cast (P.congr hr fun l hl => ?_) (by omega)
      obtain ⟨z, u, rfl⟩ : ∃ z u, l = z :: u := by
        cases l with
        | nil => simp at hl
        | cons z u => exact ⟨z, u, rfl⟩
      have hu : u.length = k + 2 * (n - k - 1) := by simp at hl; omega
      have hdu : (u.drop k).length = 2 * (n - k - 1) := by simp [hu]
      have hrot : (z :: u).rotate 1 = u ++ [z] := by simp [List.rotate_cons_succ]
      simp only [hrot, List.drop_left' hu]
      rw [List.append_assoc, show [z] ++ [z] = [z, z] from rfl,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      obtain ⟨h1, h2⟩ := evens_odds_append_pair (n - k - 1) (u.drop k) hdu z z
      rw [h1, h2]
      simp
  have fin := step n le_rfl
  refine P.mem_cast (P.congr fin fun l hl => ?_) (by omega)
  have hl' : l.length = n := by omega
  simp [List.drop_eq_nil_of_le (by omega : l.length ≤ n), List.take_of_length_le (by omega : l.length ≤ n),
    evens, odds]

/-- **Pointwise powers** of members in a plane calculus with a literal
crossing. -/
theorem pow_mem {χ : List A → ℂ} (hχ : χ ∈ P.mem 4) (cross : IsCrossing χ) {n : ℕ}
    {f : List A → ℂ} (hf : f ∈ P.mem n) : ∀ N : ℕ, (fun l => f l ^ (N + 1)) ∈ P.mem n
  | 0 => P.congr hf fun l _ => by simp
  | N + 1 => P.congr (hadamard_mem P hχ cross (pow_mem hχ cross hf N) hf) fun l _ => by ring

end SymPlGH.Hardness.Ordinary.Residual
