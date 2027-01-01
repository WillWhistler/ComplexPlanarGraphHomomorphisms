module

public import SymPlGH.Decision.Bounds.Tree
public import SymPlGH.Decision.Bounded.Stable

/-!
# The height of the stabilisation tree

Lemma 43.8 bounds the height of the tree of the sequences `(v_1, …, v_a)` of vectors of `ℕ^n` of which none
is coordinatewise at most a later one and the `a`th of which has coordinate sum at most `f(a)`, for a strictly
increasing `f ≥ 1`. The bound is `dk_n(1) - 1`, where `dk_0(t) = t + 1` and `dk_k(t) = dk_(k-1)^[f(t)](t + 1)`,
the upper index being the number of times `dk_(k-1)` is applied (`dk`).

The proof is the step "The height of the tree" of Lemma 43.8. It proves more: for a finite disjoint union of
copies of the `ℕ^k`, with `q_k` copies of `ℕ^k`, two members being compared only within one copy, a sequence
of which no member is at most a later one and the `a`th member (counted from zero) has coordinate sum at most
`f(t + a)` has at most `dk_q(t) - t` members (`admissible_length_le`), where `dk_q` applies `q_0` times `dk_0`,
then `q_1` times `dk_1`, and so on (`dkQ`). The first member `y_1`, of coordinate sum `s`, in a copy of `ℕ^k`,
splits that copy: a later member of the copy is smaller than `y_1` at some coordinate `j`, with a value
`c < y_1[j]`, and it goes, with the coordinate `j` deleted, to a copy of `ℕ^(k-1)` attached to the pair
`(j, c)`; there are `s` such pairs (`exists_split`). The exchange inequality `dk_q'(t + 1) ≤ dk_q(t)` for the new
counts `q' = q - e_k + s e_(k-1)` (`dkQ_exchange`) uses that `f` is strictly increasing.

The bound for the tree is `validList_length_add_one_le` (every sequence of the tree has at most
`dk_n(1) - 1` members), `treeHeight_le_dk` (the first empty level is at most `dk_n(1)`) and `finite_tree`
(the tree is finite). At the lengths `len_j` of Lemma 43.8, `f(t) = len_(ϱ + t)`
(`treeHeight_mseq_le_dk`).
-/

@[expose] public section

namespace SymPlGH.Paper.StabilisationTree

open Finset SymPlGH.Decision.Bounds

/-! ### Iterates -/

theorem le_iterate_add {g : ℕ → ℕ} (hg : ∀ x, x + 1 ≤ g x) (m x : ℕ) : x + m ≤ g^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (g x)
    have h2 := hg x
    omega

theorem le_iterate {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (m x : ℕ) : x ≤ g^[m] x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact (hg x).trans (ih (g x))

theorem iterate_le_iterate_of_le {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) {m m' : ℕ} (h : m ≤ m') (x : ℕ) :
    g^[m] x ≤ g^[m'] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm m d, Function.iterate_add_apply]
  exact le_iterate hg d _

theorem iterate_le_iterate_of_pointwise {g h : ℕ → ℕ} (hgh : ∀ x, g x ≤ h x) (hh : Monotone h) (m x : ℕ) :
    g^[m] x ≤ h^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hgh _).trans (hh ih)

theorem add_le_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) (t c : ℕ) : f t + c ≤ f (t + c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have := hf (show t + c < t + c + 1 by omega)
    rw [show t + (c + 1) = t + c + 1 by omega]
    omega

/-! ### The functions `dk_k` -/

variable (f : ℕ → ℕ)

/-- **The functions of Lemma 43.8**: `dk_0(t) = t + 1` and `dk_k(t) = dk_(k-1)^[f(t)](t + 1)`, the upper index
being the number of times that `dk_(k-1)` is applied. -/
def dk : ℕ → ℕ → ℕ
  | 0, t => t + 1
  | k + 1, t => (dk k)^[f t] (t + 1)

theorem dk_zero (t : ℕ) : dk f 0 t = t + 1 := rfl

theorem dk_succ (k t : ℕ) : dk f (k + 1) t = (dk f k)^[f t] (t + 1) := rfl

variable {f}

theorem succ_le_dk (k t : ℕ) : t + 1 ≤ dk f k t := by
  induction k generalizing t with
  | zero => simp [dk]
  | succ k ih =>
    rw [dk_succ]
    have := le_iterate_add (fun x => ih x) (f t) (t + 1)
    omega

theorem le_dk (k t : ℕ) : t ≤ dk f k t := (Nat.le_succ t).trans (succ_le_dk k t)

theorem dk_zero_iterate (m x : ℕ) : (dk f 0)^[m] x = x + m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, dk_zero]
    omega

theorem dk_mono (hf : Monotone f) (k : ℕ) : Monotone (dk f k) := by
  induction k with
  | zero => intro a b h; simp only [dk_zero]; omega
  | succ k ih =>
    intro a b h
    rw [dk_succ, dk_succ]
    calc (dk f k)^[f a] (a + 1) ≤ (dk f k)^[f a] (b + 1) := (ih.iterate _) (by omega)
      _ ≤ (dk f k)^[f b] (b + 1) := iterate_le_iterate_of_le (le_dk k) (hf h) _

theorem dk_le_dk_succ (hf : Monotone f) (hf1 : ∀ t, 1 ≤ f t) (k t : ℕ) : dk f k t ≤ dk f (k + 1) t :=
  calc dk f k t ≤ dk f k (t + 1) := dk_mono hf k (Nat.le_succ t)
    _ = (dk f k)^[1] (t + 1) := rfl
    _ ≤ (dk f k)^[f t] (t + 1) := iterate_le_iterate_of_le (le_dk k) (hf1 t) _
    _ = dk f (k + 1) t := rfl

theorem dk_le_dk (hf : Monotone f) (hf1 : ∀ t, 1 ≤ f t) {i K : ℕ} (h : i ≤ K) (t : ℕ) :
    dk f i t ≤ dk f K t := by
  induction K, h using Nat.le_induction with
  | base => exact le_rfl
  | succ K _ ih => exact ih.trans (dk_le_dk_succ hf hf1 K t)

/-! ### The composites `dk_q` -/

variable (f)

/-- The composite of the levels `a, a + 1, …, a + m - 1`, the level `i` being `dk_i` applied `q_i` times, the
levels of lower index being applied first. -/
def seg (q : ℕ → ℕ) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => (dk f (a + m))^[q (a + m)] (seg q a m x)

/-- **The function `dk_q` of Lemma 43.8** for counts `q_0, …, q_n`: `dk_n^[q_n] ∘ ⋯ ∘ dk_1^[q_1] ∘ dk_0^[q_0]`,
the functions of lower index being applied first. -/
def dkQ (q : ℕ → ℕ) (n t : ℕ) : ℕ := seg f q 0 (n + 1) t

variable {f}

theorem seg_succ (q : ℕ → ℕ) (a m x : ℕ) :
    seg f q a (m + 1) x = (dk f (a + m))^[q (a + m)] (seg f q a m x) := rfl

theorem seg_add (q : ℕ → ℕ) (a m₁ m₂ x : ℕ) :
    seg f q a (m₁ + m₂) x = seg f q (a + m₁) m₂ (seg f q a m₁ x) := by
  induction m₂ with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, seg_succ, seg_succ, ih, Nat.add_assoc a m₁ m]

theorem seg_congr {q q' : ℕ → ℕ} {a m : ℕ} (h : ∀ i, a ≤ i → i < a + m → q i = q' i) (x : ℕ) :
    seg f q a m x = seg f q' a m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seg_succ, seg_succ, ih (fun i h1 h2 => h i h1 (by omega)), h (a + m) (by omega) (by omega)]

theorem seg_eq_self {q : ℕ → ℕ} {a m : ℕ} (h : ∀ i, a ≤ i → i < a + m → q i = 0) (x : ℕ) :
    seg f q a m x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [seg_succ, ih (fun i h1 h2 => h i h1 (by omega)), h (a + m) (by omega) (by omega),
      Function.iterate_zero_apply]

theorem seg_mono (hf : Monotone f) (q : ℕ → ℕ) (a m : ℕ) : Monotone (seg f q a m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact fun x y h => (dk_mono hf _).iterate _ (ih h)

theorem le_seg (q : ℕ → ℕ) (a m x : ℕ) : x + ∑ i ∈ range m, q (a + i) ≤ seg f q a m x := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    rw [seg_succ, sum_range_succ]
    have := le_iterate_add (fun y => succ_le_dk (f := f) (a + m) y) (q (a + m)) (seg f q a m x)
    omega

theorem seg_le_iterate (hf : Monotone f) (hf1 : ∀ t, 1 ≤ f t) (q : ℕ → ℕ) {a m K : ℕ}
    (hK : a + m ≤ K + 1) (x : ℕ) : seg f q a m x ≤ (dk f K)^[∑ i ∈ range m, q (a + i)] x := by
  induction m with
  | zero => simp [seg]
  | succ m ih =>
    rw [seg_succ, sum_range_succ, Nat.add_comm (∑ i ∈ range m, q (a + i)) (q (a + m)),
      Function.iterate_add_apply]
    calc (dk f (a + m))^[q (a + m)] (seg f q a m x)
        ≤ (dk f (a + m))^[q (a + m)] ((dk f K)^[∑ i ∈ range m, q (a + i)] x) :=
          ((dk_mono hf _).iterate _) (ih (by omega))
      _ ≤ _ := iterate_le_iterate_of_pointwise (dk_le_dk hf hf1 (by omega)) (dk_mono hf K) _ _

/-- **The exchange inequality** of Lemma 43.8: `dk_q'(t + 1) ≤ dk_q(t)` for `q' = q - e_k + s e_(k-1)`, where
`q_k ≥ 1` and `s ≤ f(t)` (and `s` counts nothing when `k = 0`). Lowest dimension first is worst. -/
theorem dkQ_exchange (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) {q q' : ℕ → ℕ} {k n s t : ℕ} (hk : k ≤ n)
    (hqk : 1 ≤ q k) (hs : s ≤ f t)
    (hq' : ∀ i, q' i + (if i = k then 1 else 0) = q i + (if i + 1 = k then s else 0)) :
    dkQ f q' n (t + 1) ≤ dkQ f q n t := by
  have hm := hf.monotone
  unfold dkQ
  cases k with
  | zero =>
    have h0 : q' 0 + 1 = q 0 := by have := hq' 0; simp at this; omega
    rw [show n + 1 = 1 + n by omega, seg_add q' 0 1 n (t + 1), seg_add q 0 1 n t]
    have hup : ∀ y, seg f q' (0 + 1) n y = seg f q (0 + 1) n y := fun y =>
      seg_congr (fun i h1 _ => by
        have := hq' i
        simp [show i ≠ 0 by omega] at this
        omega) y
    have hin : seg f q' 0 1 (t + 1) = seg f q 0 1 t := by
      show (dk f 0)^[q' 0] (t + 1) = (dk f 0)^[q 0] t
      rw [dk_zero_iterate, dk_zero_iterate]
      omega
    rw [hup, hin]
  | succ j =>
    have hj1 : q (j + 1) = q' (j + 1) + 1 := by have := hq' (j + 1); simp at this; omega
    have hj : q' j = q j + s := by have := hq' j; simp at this; omega
    rw [show n + 1 = (j + 1 + 1) + (n - j - 1) by omega, seg_add q' 0 (j + 1 + 1) (n - j - 1) (t + 1),
      seg_add q 0 (j + 1 + 1) (n - j - 1) t]
    have hup : ∀ y, seg f q' (0 + (j + 1 + 1)) (n - j - 1) y = seg f q (0 + (j + 1 + 1)) (n - j - 1) y :=
      fun y => seg_congr (fun i h1 _ => by
        have := hq' i
        simp [show i ≠ j + 1 by omega, show i ≠ j by omega] at this
        omega) y
    rw [hup]
    refine seg_mono hm q _ _ ?_
    have e1 : seg f q' 0 (j + 1) (t + 1) = (dk f j)^[q j + s] (seg f q 0 j (t + 1)) := by
      rw [seg_succ, Nat.zero_add, hj, seg_congr (q := q') (q' := q) (a := 0) (m := j) (fun i _ h2 => by
        have := hq' i
        simp [show i ≠ j + 1 by omega, show i ≠ j by omega] at this
        omega)]
    rw [seg_succ q' 0 (j + 1), seg_succ q 0 (j + 1), Nat.zero_add, e1, hj1, Function.iterate_succ_apply]
    refine (dk_mono hm _).iterate _ ?_
    have hAs : ∀ x, seg f q 0 (j + 1) x = (dk f j)^[q j] (seg f q 0 j x) := fun x => by
      rw [seg_succ, Nat.zero_add]
    have hAle : ∀ x, seg f q 0 (j + 1) x ≤ (dk f j)^[∑ i ∈ range (j + 1), q (0 + i)] x :=
      fun x => seg_le_iterate hm hf1 q (by omega) x
    have hAge : t + ∑ i ∈ range (j + 1), q (0 + i) ≤ seg f q 0 (j + 1) t := le_seg q 0 (j + 1) t
    generalize ∑ i ∈ range (j + 1), q (0 + i) = c₀ at hAle hAge
    have hfA : f t + c₀ ≤ f (seg f q 0 (j + 1) t) := (add_le_of_strictMono hf t c₀).trans (hm hAge)
    rw [Nat.add_comm (q j) s, Function.iterate_add_apply, ← hAs (t + 1), dk_succ]
    calc (dk f j)^[s] (seg f q 0 (j + 1) (t + 1))
        ≤ (dk f j)^[s] ((dk f j)^[c₀] (t + 1)) := ((dk_mono hm j).iterate _) (hAle _)
      _ = (dk f j)^[s + c₀] (t + 1) := (Function.iterate_add_apply _ _ _ _).symm
      _ ≤ (dk f j)^[s + c₀] (seg f q 0 (j + 1) t + 1) := ((dk_mono hm j).iterate _) (by omega)
      _ ≤ (dk f j)^[f (seg f q 0 (j + 1) t)] (seg f q 0 (j + 1) t + 1) :=
          iterate_le_iterate_of_le (le_dk j) (by omega) _

/-! ### Admissible sequences in a disjoint union of copies -/

/-- The number of copies of `ℕ^i` in a disjoint union of copies indexed by `ι`, the copy `c` being `ℕ^(D c)`. -/
def cnt {ι : Type} [Fintype ι] (D : ι → ℕ) (i : ℕ) : ℕ := ∑ c, if D c = i then 1 else 0

variable (f)

/-- **A sequence admissible from `t`** in the disjoint union of copies `ℕ^(D c)`: a member is a copy `c` and a
vector `ℕ → ℕ` vanishing from the coordinate `D c` on; no member is coordinatewise at most a later one of its
copy; and the coordinate sum of the `a`th member, counted from zero, is at most `f(t + a)`. -/
structure Admissible {ι : Type} (D : ι → ℕ) (t : ℕ) {ℓ : ℕ} (y : Fin ℓ → ι × (ℕ → ℕ)) : Prop where
  supp : ∀ a x, D (y a).1 ≤ x → (y a).2 x = 0
  bad : ∀ a b, a < b → (y a).1 = (y b).1 → ¬ (y a).2 ≤ (y b).2
  deg : ∀ a : Fin ℓ, ∑ x ∈ range (D (y a).1), (y a).2 x ≤ f (t + a)

variable {f}

/-- The vector `v` with its coordinate `j` deleted. -/
def del (j : ℕ) (v : ℕ → ℕ) : ℕ → ℕ := fun x => if x < j then v x else v (x + 1)

theorem sum_del_add (v : ℕ → ℕ) {j m : ℕ} (hj : j ≤ m) :
    ∑ x ∈ range m, del j v x + v j = ∑ x ∈ range (m + 1), v x := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    rcases Nat.lt_or_ge m j with h | h
    · obtain rfl : j = m + 1 := by omega
      rw [sum_range_succ v (m + 1)]
      congr 1
      exact sum_congr rfl fun x hx => by
        simp only [mem_range] at hx
        simp [del, hx]
    · rw [sum_range_succ (del j v) m, sum_range_succ v (m + 1), ← ih h,
        show del j v m = v (m + 1) by simp [del, show ¬ m < j by omega]]
      omega

theorem le_of_del_le {j : ℕ} {v w : ℕ → ℕ} (hj : v j = w j) (h : del j v ≤ del j w) : v ≤ w := by
  intro x
  rcases lt_trichotomy x j with hx | rfl | hx
  · have := h x
    simpa [del, hx] using this
  · exact hj.le
  · have := h (x - 1)
    simpa [del, show ¬ x - 1 < j by omega, show x - 1 + 1 = x by omega] using this

/-- **The split of the first member's copy** (Lemma 43.8): the rest of an admissible sequence of length `ℓ + 1`
is admissible from `t + 1` in a union of copies with the counts `q' = q - e_k + s e_(k-1)`, where the first member
lies in a copy of `ℕ^k` and has coordinate sum `s ≤ f(t)`. -/
theorem exists_split {ι : Type} [Fintype ι] {n : ℕ} (D : ι → ℕ) (hD : ∀ c, D c ≤ n) {t ℓ : ℕ}
    (y : Fin (ℓ + 1) → ι × (ℕ → ℕ)) (hy : Admissible f D t y) :
    ∃ (ι' : Type) (_ : Fintype ι') (D' : ι' → ℕ) (y' : Fin ℓ → ι' × (ℕ → ℕ)) (k s : ℕ),
      (∀ c, D' c ≤ n) ∧ Admissible f D' (t + 1) y' ∧ k ≤ n ∧ 1 ≤ cnt D k ∧ s ≤ f t ∧
      ∀ i, cnt D' i + (if i = k then 1 else 0) = cnt D i + (if i + 1 = k then s else 0) := by
  classical
  obtain ⟨⟨c₀, u⟩, hy0⟩ : ∃ p, y 0 = p := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, D c₀ = k := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, ∑ x ∈ range k, u x = s := ⟨_, rfl⟩
  have hex : ∀ a : Fin ℓ, ∃ x, (y a.succ).1 = c₀ → x < k ∧ (y a.succ).2 x < u x := by
    intro a
    by_cases h : (y a.succ).1 = c₀
    · have hb := hy.bad 0 a.succ (Fin.succ_pos a) (by rw [hy0, h])
      simp only [hy0, Pi.le_def, not_forall, not_le] at hb
      obtain ⟨x, hx⟩ := hb
      refine ⟨x, fun _ => ⟨?_, hx⟩⟩
      by_contra hxk
      have := hy.supp 0 x
      simp only [hy0, hk] at this
      have := this (by omega)
      omega
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using hex
  let ι' : Type := {c // c ≠ c₀} ⊕ (Σ j : Fin k, Fin (u j))
  let D' : ι' → ℕ := Sum.elim (fun c => D c.1) (fun _ => k - 1)
  let y' : Fin ℓ → ι' × (ℕ → ℕ) := fun a =>
    if h : (y a.succ).1 = c₀ then
      (Sum.inr ⟨⟨J a, (hJ a h).1⟩, ⟨(y a.succ).2 (J a), (hJ a h).2⟩⟩, del (J a) (y a.succ).2)
    else (Sum.inl ⟨(y a.succ).1, h⟩, (y a.succ).2)
  have hy'p : ∀ a (h : (y a.succ).1 = c₀),
      y' a = (Sum.inr ⟨⟨J a, (hJ a h).1⟩, ⟨(y a.succ).2 (J a), (hJ a h).2⟩⟩, del (J a) (y a.succ).2) :=
    fun a h => dite_eq_left h
  have hy'n : ∀ a (h : ¬ (y a.succ).1 = c₀), y' a = (Sum.inl ⟨(y a.succ).1, h⟩, (y a.succ).2) :=
    fun a h => dite_eq_right h
  refine ⟨ι', inferInstance, D', y', k, s, ?_, ?_, hk ▸ hD c₀, ?_, ?_, ?_⟩
  · rintro (c | c)
    · exact hD c.1
    · exact (Nat.sub_le _ _).trans (hk ▸ hD c₀)
  · refine ⟨?_, ?_, ?_⟩
    · intro a x hx
      by_cases h : (y a.succ).1 = c₀
      · rw [hy'p a h] at hx ⊢
        have hx' : k - 1 ≤ x := hx
        have hJk := (hJ a h).1
        show del (J a) (y a.succ).2 x = 0
        simp only [del]
        rw [ite_eq_right (show ¬ x < J a by omega)]
        exact hy.supp a.succ (x + 1) (by rw [h, hk]; omega)
      · rw [hy'n a h] at hx ⊢
        exact hy.supp a.succ x hx
    · intro a b hab heq hle
      have hab' : a.succ < b.succ := Fin.succ_lt_succ_iff.2 hab
      by_cases ha : (y a.succ).1 = c₀ <;> by_cases hb : (y b.succ).1 = c₀
      · rw [hy'p a ha, hy'p b hb] at heq hle
        have h1 := Sum.inr.inj heq
        have hJab : J a = J b := congrArg (fun p : (Σ j : Fin k, Fin (u j)) => p.1.val) h1
        have hv : (y a.succ).2 (J a) = (y b.succ).2 (J b) :=
          congrArg (fun p : (Σ j : Fin k, Fin (u j)) => p.2.val) h1
        have hle' : del (J a) (y a.succ).2 ≤ del (J b) (y b.succ).2 := hle
        rw [← hJab] at hle'
        have hv' : (y a.succ).2 (J a) = (y b.succ).2 (J a) := by rw [hv, hJab]
        exact hy.bad a.succ b.succ hab' (ha.trans hb.symm) (le_of_del_le hv' hle')
      · rw [hy'p a ha, hy'n b hb] at heq
        simp at heq
      · rw [hy'n a ha, hy'p b hb] at heq
        simp at heq
      · rw [hy'n a ha, hy'n b hb] at heq hle
        exact hy.bad a.succ b.succ hab' (congrArg Subtype.val (Sum.inl.inj heq)) hle
    · intro a
      have hdeg := hy.deg a.succ
      rw [Fin.val_succ, show t + (↑a + 1) = t + 1 + ↑a by omega] at hdeg
      by_cases h : (y a.succ).1 = c₀
      · rw [hy'p a h]
        show ∑ x ∈ range (k - 1), del (J a) (y a.succ).2 x ≤ f (t + 1 + ↑a)
        have hJk := (hJ a h).1
        have h1 := sum_del_add (y a.succ).2 (show J a ≤ k - 1 by omega)
        rw [show k - 1 + 1 = k by omega] at h1
        have h2 : ∑ x ∈ range k, (y a.succ).2 x ≤ f (t + 1 + ↑a) := by
          rw [← hk, ← h]; exact hdeg
        exact (Nat.le.intro h1).trans h2
      · rw [hy'n a h]
        exact hdeg
  · exact le_trans (by simp [hk])
      (single_le_sum (f := fun c => if D c = k then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ c₀))
  · have := hy.deg 0
    simp only [hy0, hk, hs, Fin.val_zero, Nat.add_zero] at this
    exact this
  · intro i
    have hsplit : ∀ g : ι → ℕ, ∑ c : {c // c ≠ c₀}, g c.1 + g c₀ = ∑ c, g c := fun g => by
      rw [← sum_erase_add univ g (mem_univ c₀)]
      congr 1
      exact (sum_subtype (univ.erase c₀) (fun c => by simp) g).symm
    have hsig : ∑ c : (Σ j : Fin k, Fin (u j)), (if D' (Sum.inr c) = i then 1 else 0) =
        if i + 1 = k then s else 0 := by
      show ∑ _c : (Σ j : Fin k, Fin (u j)), (if k - 1 = i then 1 else 0) = _
      rw [sum_const, card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin, smul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun j => u j) k, hs]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · have : s = 0 := by rw [← hs, hk0]; simp
        simp [this, hk0]
      · by_cases hi : i + 1 = k
        · simp [hi, show k - 1 = i by omega]
        · simp [hi, show k - 1 ≠ i by omega]
    have hs2 := hsplit (fun c => if D c = i then 1 else 0)
    beta_reduce at hs2
    rw [hk] at hs2
    unfold cnt
    rw [Fintype.sum_sum_type, hsig, show (∑ c : {c // c ≠ c₀}, if D' (Sum.inl c) = i then 1 else 0) =
      ∑ c : {c // c ≠ c₀}, if D c.1 = i then 1 else 0 from rfl, ← hs2]
    split_ifs <;> omega

/-- **The bound for admissible sequences** (Lemma 43.8, the step "The height of the tree"): in a finite disjoint
union of copies of `ℕ^k`, `k ≤ n`, with `cnt D k` copies of `ℕ^k`, a sequence admissible from `t` has at most
`dk_q(t) - t` members, `q` being the counts. -/
theorem admissible_length_le (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) (n : ℕ) (ℓ : ℕ) :
    ∀ (ι : Type) [Fintype ι] (D : ι → ℕ), (∀ c, D c ≤ n) → ∀ (t : ℕ) (y : Fin ℓ → ι × (ℕ → ℕ)),
      Admissible f D t y → t + ℓ ≤ dkQ f (cnt D) n t := by
  induction ℓ with
  | zero =>
    intro ι _ D _ t _ _
    have := le_seg (f := f) (cnt D) 0 (n + 1) t
    unfold dkQ
    omega
  | succ ℓ ih =>
    intro ι _ D hD t y hy
    obtain ⟨ι', _, D', y', k, s, hD', hy', hk, hqk, hs, hq'⟩ := exists_split D hD y hy
    have h1 := ih ι' D' hD' (t + 1) y' hy'
    have h2 := dkQ_exchange hf hf1 hk hqk hs hq'
    omega

/-! ### The tree -/

theorem dkQ_single (K t : ℕ) : dkQ f (fun i => if K = i then 1 else 0) K t = dk f K t := by
  unfold dkQ
  rw [seg_succ, Nat.zero_add, seg_eq_self (a := 0) (m := K) (fun i _ h2 => by
    show (if K = i then 1 else 0) = 0
    rw [ite_eq_right (by omega)])]
  show (dk f K)^[if K = K then 1 else 0] t = dk f K t
  rw [ite_eq_left rfl]
  rfl

/-- **Every sequence of the tree has at most `dk_K(1) - 1` members** (Lemma 43.8): a list of `ℓ` vectors of
`ℕ^K` of which none is coordinatewise at most a later one, the `j`th (counted from zero) of coordinate sum at most
`f(j + 1)`, has `ℓ + 1 ≤ dk_K(1)`. -/
theorem validList_length_add_one_le (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) {K ℓ : ℕ}
    (v : ValidList K (fun j => f (j + 1)) ℓ) : ℓ + 1 ≤ dk f K 1 := by
  classical
  let D : Unit → ℕ := fun _ => K
  let y : Fin ℓ → Unit × (ℕ → ℕ) := fun a => ((), fun x => if h : x < K then v.1 a ⟨x, h⟩ else 0)
  have hy : Admissible f D 1 y := by
    refine ⟨?_, ?_, ?_⟩
    · intro a x hx
      have hx' : K ≤ x := hx
      show (if h : x < K then v.1 a ⟨x, h⟩ else 0) = 0
      exact dite_eq_right (by omega)
    · intro a b hab _ hle
      refine v.2.1 a b hab fun c => ?_
      have := hle c.1
      simp only [y, dite_eq_left c.2] at this
      exact this
    · intro a
      have h : ∑ c, v.1 a c ≤ f (↑a + 1) := v.2.2 a
      have e : ∑ x ∈ range K, (if h : x < K then v.1 a ⟨x, h⟩ else 0) = ∑ c : Fin K, v.1 a c := by
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun c _ => dite_eq_left c.2
      show ∑ x ∈ range K, (if h : x < K then v.1 a ⟨x, h⟩ else 0) ≤ f (1 + ↑a)
      rw [e, Nat.add_comm 1]
      exact h
  have h := admissible_length_le hf hf1 K ℓ Unit D (fun _ => le_rfl) 1 y hy
  have hc : cnt D = fun i => if K = i then 1 else 0 := by
    funext i
    simp only [cnt, D, Fintype.univ_unit, sum_singleton]
  rw [hc, dkQ_single] at h
  omega

/-- **The height of the tree is at most `dk_K(1) - 1`** (Lemma 43.8): every list of the tree has at most
`dk_K(1) - 1` members. -/
theorem validList_length_le (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) {K ℓ : ℕ}
    (h : Nonempty (ValidList K (fun j => f (j + 1)) ℓ)) : ℓ ≤ dk f K 1 - 1 := by
  obtain ⟨v⟩ := h
  have := validList_length_add_one_le hf hf1 v
  omega

/-- The level `dk_K(1)` of the tree is empty. -/
theorem isEmpty_validList_dk (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) (K : ℕ) :
    IsEmpty (ValidList K (fun j => f (j + 1)) (dk f K 1)) :=
  ⟨fun v => by have := validList_length_add_one_le hf hf1 v; omega⟩

/-- **The first empty level of the tree is at most `dk_K(1)`** (Lemma 43.8). -/
theorem treeHeight_le_dk (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) (K : ℕ) :
    treeHeight K (fun j => f (j + 1)) ≤ dk f K 1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : ¬ IsEmpty (ValidList K (fun j => f (j + 1)) (dk f K 1)) := by
    unfold treeHeight at hlt
    exact Nat.find_min _ hlt
  exact hne (isEmpty_validList_dk hf hf1 K)

/-- **The tree is finite** (Lemma 43.8): there are finitely many lists of the tree, of all lengths. -/
theorem finite_tree (hf : StrictMono f) (hf1 : ∀ t, 1 ≤ f t) (K : ℕ) :
    Finite (Σ ℓ, ValidList K (fun j => f (j + 1)) ℓ) := by
  refine Finite.of_surjective
    (fun p : (Σ ℓ : Fin (dk f K 1), ValidList K (fun j => f (j + 1)) ℓ) => (⟨p.1.1, p.2⟩ :
      Σ ℓ, ValidList K (fun j => f (j + 1)) ℓ)) ?_
  rintro ⟨ℓ, v⟩
  have := validList_length_add_one_le hf hf1 v
  exact ⟨⟨⟨ℓ, by omega⟩, v⟩, rfl⟩

/-! ### At the lengths of Lemma 43.8 -/

open SymPlGH.Decision.Bounded

theorem mseq_pos {g : ℕ → ℕ} (hg : ∀ m, 1 ≤ m → m < g m) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (a : ℕ) :
    1 ≤ mseq g m₀ a := by
  induction a with
  | zero => exact hm₀
  | succ a ih => rw [mseq_succ]; have := hg _ ih; omega

theorem mseq_strictMono {g : ℕ → ℕ} (hg : ∀ m, 1 ≤ m → m < g m) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) :
    StrictMono (mseq g m₀) :=
  strictMono_nat_of_lt_succ fun a => by rw [mseq_succ]; exact hg _ (mseq_pos hg hm₀ a)

/-- **The height of the tree of Lemma 43.8** at the lengths `len_0 = m₀`, `len_(j+1) = g(len_j)` with
`g(m) > m`: the first empty level of the tree with degree bounds `len_(ϱ+a)` is at most `dk_K(1)`, where
`f(t) = len_(ϱ + t)`. -/
theorem treeHeight_mseq_le_dk {g : ℕ → ℕ} (hg : ∀ m, 1 ≤ m → m < g m) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (ϱ K : ℕ) :
    treeHeight K (fun j => mseq g m₀ (ϱ + (j + 1))) ≤ dk (fun t => mseq g m₀ (ϱ + t)) K 1 :=
  treeHeight_le_dk (f := fun t => mseq g m₀ (ϱ + t))
    (by intro a b h; exact mseq_strictMono hg hm₀ (by omega)) (fun _ => mseq_pos hg hm₀ _) K

end SymPlGH.Paper.StabilisationTree
