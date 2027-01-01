module

public import SymPlGH.Paper.RealHadamard.PrefixSums
public import SymPlGH.Paper.Witnesses.PrefixProof

/-!
# A direct pairing of the free `H` sum through prefix sums

Read the colour of every vertex in a fixed order, each colour as `b` binary digits with
`q ≤ 2^b`. A colouring is a leaf of the binary reading tree, and the signed imbalance below a
node is the sum of the weights of the colourings whose code extends the node
(`readingImbalance`). It is additive, its value at the root is the total sum, and a leaf
carries the weight of its colouring (or zero for a code that is no colouring). The prefix lemma
(Section 48) then pairs the signed witnesses (`readingImbalance_pairing`).

For the free `H` sum every colouring has weight `±1`, so the witnesses are the colourings
themselves (`freeSum_pairing`). Read in reverse elimination order, the imbalance at every node
is a prefix sum of `PrefixSums` (Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.Witnesses

section Digits

/-- The `b` binary digits of `k`, most significant first. -/
def digits (b k : ℕ) : List Bool := List.ofFn fun i : Fin b => k.testBit (b - 1 - i)

@[simp] theorem length_digits (b k : ℕ) : (digits b k).length = b := by simp [digits]

theorem digits_injective {b k k' : ℕ} (hk : k < 2 ^ b) (hk' : k' < 2 ^ b)
    (h : digits b k = digits b k') : k = k' := by
  have hf := List.ofFn_injective h
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < b
  · have := congrFun hf ⟨b - 1 - i, by omega⟩
    simp only at this
    rwa [show b - 1 - (b - 1 - i) = i by omega] at this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk' (Nat.pow_le_pow_right
      (by norm_num) (by omega)))]

end Digits

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The binary code of a colouring: the digits of the colours of the vertices of `ord`, in
order. -/
def colouringDigits (b : ℕ) (ord : List V) (a : V → Fin q) : List Bool :=
  ord.flatMap fun x => digits b (a x).val

omit [Fintype V] [DecidableEq V] in
theorem length_colouringDigits (b : ℕ) (ord : List V) (a : V → Fin q) :
    (colouringDigits b ord a).length = ord.length * b := by
  unfold colouringDigits
  induction ord with
  | nil => simp
  | cons x ord ih => simp [List.flatMap_cons, ih, Nat.succ_mul, add_comm]

theorem flatMap_eq_of_length {α β : Type} {b : ℕ} (f g : α → List β)
    (hf : ∀ x, (f x).length = b) (hg : ∀ x, (g x).length = b) :
    ∀ l : List α, l.flatMap f = l.flatMap g → ∀ x ∈ l, f x = g x := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [hf, hg])
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih h2 x hx

omit [Fintype V] [DecidableEq V] in
/-- Reading every vertex, the code determines the colouring. -/
theorem colouringDigits_injective {b : ℕ} (hq : q ≤ 2 ^ b) {ord : List V} (hord : ∀ x, x ∈ ord) :
    Function.Injective (colouringDigits (q := q) b ord) := by
  intro a a' h
  have := flatMap_eq_of_length _ _ (fun x => length_digits b (a x).val)
    (fun x => length_digits b (a' x).val) ord h
  funext x
  exact Fin.ext (digits_injective (lt_of_lt_of_le (a x).2 hq) (lt_of_lt_of_le (a' x).2 hq)
    (this x (hord x)))

/-- The signed imbalance below the node `u` of the reading tree: the sum of the weights of the
colourings whose code extends `u`. -/
def readingImbalance (w : (V → Fin q) → ℤ) (b : ℕ) (ord : List V) (u : List Bool) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a => u <+: colouringDigits b ord a), w a

theorem prefix_cons_iff {u c : List Bool} (h : u.length < c.length) :
    u <+: c ↔ (u ++ [false] <+: c ∨ u ++ [true] <+: c) := by
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | nil => simp at h
    | cons x t =>
      cases x
      · exact Or.inl ⟨t, by simp⟩
      · exact Or.inr ⟨t, by simp⟩
  · rintro (h' | h')
    · exact (List.prefix_append u [false]).trans h'
    · exact (List.prefix_append u [true]).trans h'

theorem not_prefix_both {u c : List Bool} (h₁ : u ++ [false] <+: c) (h₂ : u ++ [true] <+: c) :
    False := by
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, h⟩ := h₂
  simp only [List.append_assoc, List.singleton_append] at h
  have := List.append_cancel_left h
  simp at this

/-- The reading imbalance is additive above the leaves. -/
theorem readingImbalance_additive (w : (V → Fin q) → ℤ) (b : ℕ) (ord : List V) :
    Additive (readingImbalance w b ord) (ord.length * b) := by
  intro u hu
  unfold readingImbalance
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact prefix_cons_iff (by rw [length_colouringDigits]; exact hu)
  · rw [Finset.disjoint_filter]
    intro a _ h₁ h₂
    exact not_prefix_both h₁ h₂

theorem readingImbalance_nil (w : (V → Fin q) → ℤ) (b : ℕ) (ord : List V) :
    readingImbalance w b ord [] = ∑ a, w a := by
  unfold readingImbalance
  simp

/-- At the leaf of a colouring, the imbalance is its weight. -/
theorem readingImbalance_code (w : (V → Fin q) → ℤ) {b : ℕ} (hq : q ≤ 2 ^ b) {ord : List V}
    (hord : ∀ x, x ∈ ord) (a : V → Fin q) :
    readingImbalance w b ord (colouringDigits b ord a) = w a := by
  unfold readingImbalance
  rw [Finset.sum_eq_single a]
  · intro a' ha' hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
    exact absurd (colouringDigits_injective hq hord (ha'.eq_of_length (by
      rw [length_colouringDigits, length_colouringDigits])).symm) hne
  · intro h
    simp at h

/-- A leaf that is the code of no colouring carries no weight. -/
theorem readingImbalance_leaf_eq_zero (w : (V → Fin q) → ℤ) (b : ℕ) (ord : List V)
    {u : List Bool} (hu : u.length = ord.length * b)
        (hne : ∀ a : V → Fin q, colouringDigits b ord a ≠ u) :
    readingImbalance w b ord u = 0 := by
  unfold readingImbalance
  refine Finset.sum_eq_zero fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact absurd (ha.eq_of_length (by rw [hu, length_colouringDigits])).symm (hne a)

/-- The witnesses of the reading imbalance are the codes of colourings, each with a rank below
the absolute weight. -/
theorem isWitness_reading_iff (w : (V → Fin q) → ℤ) {b : ℕ} (hq : q ≤ 2 ^ b) {ord : List V}
    (hord : ∀ x, x ∈ ord) (wit : List Bool × ℕ) :
    IsWitness (readingImbalance w b ord) (ord.length * b) wit ↔
      ∃ a : V → Fin q, wit.1 = colouringDigits b ord a ∧ wit.2 < (w a).natAbs := by
  constructor
  · rintro ⟨hlen, hr⟩
    by_cases h : ∃ a : V → Fin q, colouringDigits b ord a = wit.1
    · obtain ⟨a, ha⟩ := h
      refine ⟨a, ha.symm, ?_⟩
      rwa [← ha, readingImbalance_code w hq hord] at hr
    · push Not at h
      rw [readingImbalance_leaf_eq_zero w b ord hlen h] at hr
      simp at hr
  · rintro ⟨a, h1, h2⟩
    refine ⟨by rw [h1, length_colouringDigits], ?_⟩
    rwa [h1, readingImbalance_code w hq hord]

/-- **A direct pairing of weighted colourings, pairing form.** For any integer weights on the
colourings, the prefix lemma applied to the reading imbalance pairs the signed witnesses
`(colouring, rank)`: an involution moving a witness only to one of the opposite sign, with the
fixed witnesses labelled bijectively by the signed interval of the total `∑ₐ w(a)`. -/
theorem readingImbalance_pairing (w : (V → Fin q) → ℤ) (b : ℕ) (ord : List V) :
    let f := readingImbalance w b ord
    let L := ord.length * b
    (∀ wit, IsWitness f L wit → IsWitness f L (partnerOf f wit) ∧
        partnerOf f (partnerOf f wit) = wit ∧
        (partnerOf f wit ≠ wit → (0 < f wit.1 ↔ f (partnerOf f wit).1 < 0)) ∧
        (partnerOf f wit = wit → SameSign (f wit.1) (∑ a, w a) ∧
          rankOf f wit < (∑ a, w a).natAbs ∧ unrankOf f L (rankOf f wit) = wit)) ∧
      ∀ k, k < (∑ a, w a).natAbs →
        IsWitness f L (unrankOf f L k) ∧ partnerOf f (unrankOf f L k) = unrankOf f L k ∧
          rankOf f (unrankOf f L k) = k := by
  intro f L
  have h := prefix_pairing f L (readingImbalance_additive w b ord)
  have h0 : f [] = ∑ a, w a := readingImbalance_nil w b ord
  rw [h0] at h
  exact h

variable {E : Type} [Fintype E] {H : Matrix (Fin q) (Fin q) ℤ}

/-- The weight of a colouring in the free `H` sum. -/
def freeWeight (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool)
    (a : V → Fin q) : ℤ :=
  ∏ e, sidedFactor H side a (G.src e) (G.dst e)

omit [Fintype V] [DecidableEq V] in
theorem natAbs_freeWeight (hH : IsRealHadamard H) (G : MultiGraph V E) (side : V → Bool)
    (a : V → Fin q) : (freeWeight G H side a).natAbs = 1 := by
  have h : freeWeight G H side a = 1 ∨ freeWeight G H side a = -1 := by
    unfold freeWeight
    refine Finset.prod_induction _ (fun z => z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
    · intro e _
      unfold sidedFactor
      split_ifs
      · exact hH.entry _ _
      · exact hH.entry _ _
  rcases h with h | h <;> rw [h] <;> rfl

/-- **The free `H` sum has a direct pairing, pairing form.** Reading the colours in the order
`ord` (every vertex once or more), with `q ≤ 2^b`, the witnesses of the reading imbalance are
exactly the colourings, each with rank zero and the sign of its product of edge factors; the
prefix lemma pairs them, and the fixed ones are labelled by the signed interval of the free
`H` sum. -/
theorem freeSum_pairing (hH : IsRealHadamard H) (G : MultiGraph V E) (side : V → Bool)
    {b : ℕ} (hq : q ≤ 2 ^ b) {ord : List V} (hord : ∀ x, x ∈ ord) :
    (∀ wit, IsWitness (readingImbalance (freeWeight G H side) b ord) (ord.length * b) wit ↔
        ∃ a : V → Fin q, wit = (colouringDigits b ord a, 0)) ∧
      readingImbalance (freeWeight G H side) b ord [] = sidedValue G H side := by
  refine ⟨fun wit => ?_, readingImbalance_nil _ _ _⟩
  rw [isWitness_reading_iff _ hq hord]
  constructor
  · rintro ⟨a, h1, h2⟩
    rw [natAbs_freeWeight hH] at h2
    exact ⟨a, Prod.ext h1 (by omega)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl, by rw [natAbs_freeWeight hH]; omega⟩

end SymPlGH.Paper.RealHadamard
