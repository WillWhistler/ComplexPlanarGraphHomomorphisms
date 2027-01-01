module

public import SymPlGH.Paper.Witnesses.OneFacePrefix

/-!
# Colour blocks in a reading order

The leaves of the choice tree of a coordinate are the block words of the
colourings in a reading order: the block of a colour is its binary expansion
of length `b = Nat.size q`, read most significant digit first. Decoding a leaf
reads, for every vertex, the block at its position in the reading order.

* `bitsValue_colourCode`: a block determines its colour.
* `decodeColours_readCode`: decoding the block word of a colouring returns its
  colours in vertex order, so a block word belongs to one colouring at most.
* `condSum_additive`: the prefix sums are additive at every node above the
  leaves.
* `condSum_readCode`: at the block word of a colouring the prefix sum is its
  colour weight; at any other leaf it is zero.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

/-! ### Blocks -/

theorem colourCode_succ (b c : ℕ) : colourCode (b + 1) c = colourCode b (c / 2) ++
    [c.testBit 0] := by
  unfold colourCode
  rw [List.ofFn_succ']
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, List.concat_eq_append]
  congr 1
  apply List.ofFn_inj.mpr
  funext i
  simp only [Fin.val_castSucc]
  have e : b - (i : ℕ) = (b - 1 - i) + 1 := by have := i.isLt; omega
  rw [e, Nat.testBit_succ]

/-- The value of a block, most significant digit first. -/
def bitsValue (l : List Bool) : ℕ := l.foldl (fun a x => 2 * a + if x then 1 else 0) 0

theorem bitsValue_append_singleton (l : List Bool) (x : Bool) :
    bitsValue (l ++ [x]) = 2 * bitsValue l + if x then 1 else 0 := by
  simp [bitsValue, List.foldl_append]

theorem bitsValue_colourCode : ∀ (b c : ℕ), c < 2 ^ b → bitsValue (colourCode b c) = c := by
  intro b
  induction b with
  | zero => intro c h; simp [colourCode, bitsValue]; omega
  | succ b ih =>
      intro c h
      rw [colourCode_succ, bitsValue_append_singleton, ih (c / 2)
          (by rw [Nat.pow_succ] at h; omega)]
      rw [Nat.testBit_zero]
      split_ifs with h2 <;> simp at h2 <;> omega

/-! ### Block words in a reading order -/

theorem flatMap_drop_take {α β : Type*} (g : α → List β) (b : ℕ) :
    ∀ (L : List α), (∀ x ∈ L, (g x).length = b) → ∀ (k : ℕ) (hk : k < L.length),
      ((L.flatMap g).drop (k * b)).take b = g L[k] := by
  intro L
  induction L with
  | nil => intro _ k hk; simp at hk
  | cons x L ih =>
      intro hL k hk
      have hx := hL x List.mem_cons_self
      cases k with
      | zero => simp [List.flatMap_cons, hx]
      | succ k =>
          have e : ((g x ++ L.flatMap g).drop ((k + 1) * b)) = (L.flatMap g).drop (k * b) := by
            rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hx]; nlinarith),
              List.nil_append, hx]
            congr 1
            rw [Nat.succ_mul]; omega
          rw [List.flatMap_cons, e]
          exact ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) k (by simpa using hk)

theorem mem_lt_of_isReadingOrder {n : ℕ} {order : List ℕ} (ho : IsReadingOrder n order) {v : ℕ}
    (hv : v ∈ order) : v < n :=
  List.mem_range.mp (ho.subset hv)

theorem readCode_length {q n : ℕ} {order : List ℕ} (ho : IsReadingOrder n order)
    (σ : Fin n → Fin q) :
    (readCode n order σ).length = n * colourBits q := by
  unfold readCode
  rw [List.length_flatMap]
  have : ∀ v ∈ order, (if h : v < n then colourCode (colourBits q) (σ ⟨v, h⟩) else []).length =
      colourBits q := by
    intro v hv
    simp only [mem_lt_of_isReadingOrder ho hv, ↓reduceDIte, colourCode_length]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, ho.length_eq,
      List.length_range,
    smul_eq_mul]

/-- The colours of a block word, in vertex order. -/
def decodeColours (q n : ℕ) (order : List ℕ) (u : List Bool) : List ℕ :=
  List.ofFn fun v : Fin n => bitsValue ((u.drop (order.idxOf (v : ℕ) * colourBits q)).take
      (colourBits q))

theorem decodeColours_readCode {q n : ℕ} {order : List ℕ} (ho : IsReadingOrder n order)
    (σ : Fin n → Fin q) :
    decodeColours q n order (readCode n order σ) = List.ofFn fun v => (σ v : ℕ) := by
  unfold decodeColours
  congr 1
  funext v
  have hmem : (v : ℕ) ∈ order := ho.mem_iff.mpr (List.mem_range.mpr v.isLt)
  have hk : order.idxOf (v : ℕ) < order.length := List.idxOf_lt_length_of_mem hmem
  unfold readCode
  rw [flatMap_drop_take _ _ order (fun x hx => by
      simp only [mem_lt_of_isReadingOrder ho hx, ↓reduceDIte, colourCode_length]) _ hk]
  have hg : order[order.idxOf (v : ℕ)] = v := List.getElem_idxOf hk
  simp only [hg, v.isLt, dite_true]
  exact bitsValue_colourCode _ _ (lt_two_pow_colourBits _)

theorem readCode_injective {q n : ℕ} {order : List ℕ} (ho : IsReadingOrder n order) :
    Function.Injective (readCode (q := q) n order) := by
  intro σ σ' h
  have h2 := decodeColours_readCode ho σ
  rw [h, decodeColours_readCode ho σ'] at h2
  funext v
  have := congrArg (fun l => l[v.val]?) h2
  simp at this
  exact Fin.ext this.symm

/-- The block word of a list of colours in vertex order. -/
def encodeColours (q _n : ℕ) (order : List ℕ) (cols : List ℕ) : List Bool :=
  order.flatMap fun v => colourCode (colourBits q) (cols.getD v 0)

theorem encodeColours_ofFn {q n : ℕ} {order : List ℕ} (ho : IsReadingOrder n order)
    (σ : Fin n → Fin q) :
    encodeColours q n order (List.ofFn fun v => (σ v : ℕ)) = readCode n order σ := by
  unfold encodeColours readCode
  apply List.flatMap_congr
  intro v hv
  have h := mem_lt_of_isReadingOrder ho hv
  simp [List.getD_eq_getElem?_getD, h]

/-! ### Prefix sums -/

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

theorem prefix_cases {u R : List Bool} (h : u.length < R.length) :
    (u <+: R ↔ (u ++ [false] <+: R ∨ u ++ [true] <+: R)) ∧ ¬
        (u ++ [false] <+: R ∧ u ++ [true] <+: R) := by
  constructor
  · constructor
    · intro hu
      obtain ⟨t, rfl⟩ := hu
      cases t with
      | nil => simp at h
      | cons x t =>
          cases x
          · exact Or.inl ⟨t, by simp⟩
          · exact Or.inr ⟨t, by simp⟩
    · rintro (h1 | h1) <;> exact (List.prefix_append u _).trans h1
  · rintro ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
    have := congrArg (fun l => l[u.length]?) (ht.trans ht'.symm)
    simp at this

/-- **The prefix sums are additive** above the leaves. -/
theorem condSum_additive (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order) :
    Additive (condSum P j G order) (G.val.vertices * colourBits q) := by
  classical
  intro u hu
  unfold condSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hl : u.length < (readCode G.val.vertices order
      σ).length := by rw [readCode_length ho]; exact hu
  obtain ⟨hiff, hnot⟩ := prefix_cases hl
  by_cases h0 : u ++ [false] <+: readCode G.val.vertices order σ <;>
    by_cases h1 : u ++ [true] <+: readCode G.val.vertices order σ
  · exact absurd ⟨h0, h1⟩ hnot
  · simp [h0, h1, hiff.mpr (Or.inl h0)]
  · simp [h0, h1, hiff.mpr (Or.inr h1)]
  · have : ¬ u <+: readCode G.val.vertices order σ := fun h => (hiff.mp h).elim h0 h1
    simp [h0, h1, this]

/-- **At a leaf** the prefix sum is the colour weight of the colouring whose
block word it is. -/
theorem condSum_readCode (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (σ : Fin G.val.vertices → Fin q) :
    condSum P j G order (readCode G.val.vertices order σ) = colourWeight P j G σ := by
  classical
  unfold condSum
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    have : ¬ readCode G.val.vertices order σ <+: readCode G.val.vertices order τ := by
      intro h
      have := h.eq_of_length (by rw [readCode_length ho, readCode_length ho])
      exact hτ (readCode_injective ho this).symm
    simp [this]
  · simp

theorem condSum_leaf_eq_zero (G : PlaneGraphInput) {order : List ℕ}
    (ho : IsReadingOrder G.val.vertices order)
    (u : List Bool) (hu : u.length = G.val.vertices * colourBits q)
    (hne : ∀ σ : Fin G.val.vertices → Fin q, u ≠ readCode G.val.vertices order σ) :
    condSum P j G order u = 0 := by
  classical
  unfold condSum
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ¬ u <+: readCode G.val.vertices order σ := fun h =>
    hne σ (h.eq_of_length (by rw [readCode_length ho, hu]))
  simp [this]

end SymPlGH.Paper.Witnesses
