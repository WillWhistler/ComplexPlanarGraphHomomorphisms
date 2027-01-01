module

public import SymPlGH.Paper.Witnesses.OneFacePrefix

/-!
# Prefix sums as pinned sums

A prefix `u` of the colour blocks in a reading order fixes the colours of the
first `k = ⌊|u| / b⌋` vertices read and the leading bits of the next one
(Section 48). The prefix sum is therefore the sum of the colour
weights over the colourings that agree with `k` prescribed colours, or, when
`u` ends inside a block, the sum of at most `q` such sums with one more
prescribed colour, one for each colour whose block extends the trailing
bits (`condSum_eq_pinned`). A block whose value is at least `q` prescribes no
colour and gives zero.

The colour weights of the colourings agreeing with prescribed colours sum to
`D₀ D^|E|` times a coordinate of the pinned sum of the matrix products
(`cast_pinnedWeightSum`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.GHStatement.CountingEvaluation

/-! ### Values of blocks -/

/-- The value of a block of bits, the most significant first. -/
def blockValue (bs : List Bool) : ℕ := bs.foldl (fun a x => 2 * a + x.toNat) 0

theorem foldl_blockValue (a : ℕ) (bs : List Bool) :
    bs.foldl (fun a x => 2 * a + x.toNat) a = a * 2 ^ bs.length + blockValue bs := by
  induction bs generalizing a with
  | nil => simp [blockValue]
  | cons x xs ih =>
    simp only [List.foldl_cons, blockValue]
    rw [ih, ih (2 * 0 + x.toNat), List.length_cons, pow_succ]
    ring

theorem blockValue_cons (x : Bool) (xs : List Bool) :
    blockValue (x :: xs) = x.toNat * 2 ^ xs.length + blockValue xs := by
  rw [blockValue, List.foldl_cons, foldl_blockValue]
  simp

theorem blockValue_lt (bs : List Bool) : blockValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [blockValue]
  | cons x xs ih =>
    rw [blockValue_cons, List.length_cons, pow_succ]
    cases x <;> simp <;> omega

theorem colourCode_succ_cons (b c : ℕ) : colourCode (b + 1) c = c.testBit b :: colourCode b c := by
  rw [colourCode, colourCode, List.ofFn_succ]
  refine List.cons_eq_cons.mpr ⟨by simp, ?_⟩
  congr 1
  funext i
  simp only [Fin.val_succ]
  congr 1
  omega

theorem mod_two_pow_succ_testBit (c b : ℕ) :
    c % 2 ^ (b + 1) = (c.testBit b).toNat * 2 ^ b + c % 2 ^ b := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ b) with h | h
  · simp [h]
  · simp [h]
    ring

theorem blockValue_colourCode (b c : ℕ) : blockValue (colourCode b c) = c % 2 ^ b := by
  induction b with
  | zero => simp [colourCode, blockValue, Nat.mod_one]
  | succ b ih =>
    rw [colourCode_succ_cons, blockValue_cons, colourCode_length, ih, mod_two_pow_succ_testBit]

theorem colourCode_mod (b c : ℕ) : colourCode b (c % 2 ^ b) = colourCode b c := by
  unfold colourCode
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow]
  have : b - 1 - i < b := by omega
  simp [this]

theorem colourCode_blockValue (bs : List Bool) : colourCode bs.length (blockValue bs) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, colourCode_succ_cons, blockValue_cons]
    have hv := blockValue_lt xs
    congr 1
    · rw [mul_comm, Nat.testBit_two_pow_mul_add _ hv]
      cases x <;> simp
    · rw [← colourCode_mod, Nat.mul_add_mod_of_lt hv, ih]

theorem colourCode_eq_iff {b c : ℕ} (hc : c < 2 ^ b) {bs : List Bool} (hbs : bs.length = b) :
    colourCode b c = bs ↔ c = blockValue bs := by
  constructor
  · intro h
    rw [← h, blockValue_colourCode, Nat.mod_eq_of_lt hc]
  · intro h
    subst hbs
    rw [h, colourCode_blockValue]

/-! ### Prefixes of block words -/

theorem append_prefix_append_iff {α : Type} {x x' y F : List α} (h : x.length = x'.length) :
    x ++ y <+: x' ++ F ↔ x = x' ∧ y <+: F := by
  constructor
  · rintro ⟨t, ht⟩
    rw [List.append_assoc] at ht
    have := List.append_inj ht h
    exact ⟨this.1, t, this.2⟩
  · rintro ⟨rfl, hy⟩
    exact (List.prefix_append_right_inj x).2 hy

theorem prefix_append_iff_of_le {α : Type} {y x F : List α} (h : y.length ≤ x.length) :
    y <+: x ++ F ↔ y <+: x :=
  ⟨fun hy => List.prefix_of_prefix_length_le hy (List.prefix_append x F) h,
    fun hy => hy.trans (List.prefix_append x F)⟩

/-- The first block of a word of `k + 1` blocks of length `b`, and the rest. -/
theorem length_take_drop_block {b k : ℕ} {w : List Bool} (hw : w.length = b * (k + 1)) :
    (w.take b).length = b ∧ (w.drop b).length = b * k := by
  constructor
  · rw [List.length_take, hw]; apply min_eq_left; nlinarith
  · rw [List.length_drop, hw, Nat.mul_succ]; omega

theorem prefix_blocks_iff (b : ℕ) : ∀ (k : ℕ) (B : List (List Bool)) (w rest : List Bool),
    (∀ x ∈ B, x.length = b) → w.length = b * k → k ≤ B.length → rest.length ≤ b →
      (w ++ rest <+: B.flatten ↔ (B.take k).flatten = w ∧ rest <+: B.getD k []) := by
  intro k
  induction k with
  | zero =>
    intro B w rest hB hw _ hr
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    cases B with
    | nil => simp
    | cons x B =>
      simp only [List.nil_append, List.flatten_cons, List.take_zero, List.flatten_nil, true_and,
        List.getD_cons_zero]
      exact prefix_append_iff_of_le (by rw [hB x (by simp)]; exact hr)
  | succ k ih =>
    intro B w rest hB hw hk hr
    cases B with
    | nil => simp at hk
    | cons x B =>
      have hx : x.length = b := hB x (by simp)
      have hB' : ∀ y ∈ B, y.length = b := fun y hy => hB y (by simp [hy])
      obtain ⟨hwb, hwd⟩ := length_take_drop_block hw
      rw [← List.take_append_drop b w, List.append_assoc, List.flatten_cons,
        append_prefix_append_iff (by rw [hwb, hx]), ih B (w.drop b) rest hB' hwd
          (by simp at hk; omega) hr]
      simp only [List.take_succ_cons, List.flatten_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨by rw [h1], h2⟩
      · rintro ⟨h1, h2⟩
        have := List.append_inj h1 (by rw [hx, hwb])
        exact ⟨this.1.symm, this.2, h2⟩

theorem flatten_take_blocks_iff (b : ℕ) : ∀ (k : ℕ) (B : List (List Bool)) (w : List Bool),
    (∀ x ∈ B, x.length = b) → w.length = b * k → k ≤ B.length →
      ((B.take k).flatten = w ↔ ∀ i < k, B.getD i [] = (w.drop (b * i)).take b) := by
  intro k
  induction k with
  | zero =>
    intro B w _ hw _
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst hw0
    simp
  | succ k ih =>
    intro B w hB hw hk
    cases B with
    | nil => simp at hk
    | cons x B =>
      have hx : x.length = b := hB x (by simp)
      have hB' : ∀ y ∈ B, y.length = b := fun y hy => hB y (by simp [hy])
      obtain ⟨hwb, hwd⟩ := length_take_drop_block hw
      simp only [List.take_succ_cons, List.flatten_cons]
      conv_lhs => rw [← List.take_append_drop b w]
      constructor
      · intro h
        have := List.append_inj h (by rw [hx, hwb])
        have h2 := (ih B (w.drop b) hB' hwd (by simp at hk; omega)).1 this.2
        intro i hi
        cases i with
        | zero => simpa using this.1
        | succ i =>
          rw [List.getD_cons_succ, h2 i (by omega), List.drop_drop, Nat.mul_succ]
          congr 2
          omega
      · intro h
        congr 1
        · simpa using h 0 (by omega)
        · refine (ih B (w.drop b) hB' hwd (by simp at hk; omega)).2 fun i hi => ?_
          have := h (i + 1) (by omega)
          rw [List.getD_cons_succ] at this
          rw [this, List.drop_drop, Nat.mul_succ]
          congr 2
          omega

/-! ### Pinned sums -/

variable {q : ℕ} (P : Presentation q) (j : Fin P.field.dimension)

/-- A colouring agrees with prescribed colours, given as pairs of a vertex and
a colour: every listed vertex is a vertex and has its listed colour. -/
def Agrees {n : ℕ} (σ : Fin n → Fin q) (pins : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ pins, ∃ h : p.1 < n, ((σ ⟨p.1, h⟩ : Fin q) : ℕ) = p.2

/-- The pinned sum of the matrix products: the sum over the colourings agreeing
with the prescribed colours of the product of one matrix entry per edge
occurrence. -/
def pinnedGraphSum (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) : P.field.K := by
  classical
  exact ∑ σ : Fin G.val.vertices → Fin q,
    if Agrees σ pins then ∏ e : Fin G.val.edges.length,
      P.interaction.table (σ (inputSrc G e)) (σ (inputDst G e)) else 0

/-- The sum of the colour weights of the colourings agreeing with prescribed
colours. -/
def pinnedWeightSum (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) : ℤ := by
  classical
  exact ∑ σ : Fin G.val.vertices → Fin q, if Agrees σ pins then colourWeight P j G σ else 0

theorem cast_pinnedWeightSum (G : PlaneGraphInput) (pins : List (ℕ × ℕ)) :
    ((pinnedWeightSum P j G pins : ℤ) : ℚ) =
      (unitScale P : ℚ) * (tableScale P : ℚ) ^ G.val.edges.length *
        P.field.coordinates (pinnedGraphSum P G pins) j := by
  classical
  unfold pinnedWeightSum pinnedGraphSum
  rw [map_sum, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · exact cast_colourWeight P j G σ
  · simp

/-! ### The prefix sum as a pinned sum -/

/-- The prescribed colours of the first `k` full blocks of `u` in the reading
order `order`: the `i`-th vertex read receives the value of the `i`-th block. -/
def prefixPins (b : ℕ) (order : List ℕ) (u : List Bool) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun i => (order.getD i 0, blockValue ((u.drop (b * i)).take b))

/-- The block of a vertex in a colouring; empty off the vertices. -/
def vertexBlock {n : ℕ} (σ : Fin n → Fin q) (v : ℕ) : List Bool :=
  if h : v < n then colourCode (colourBits q) (σ ⟨v, h⟩) else []

theorem readCode_eq (n : ℕ) (order : List ℕ) (σ : Fin n → Fin q) :
    readCode n order σ = (order.map (vertexBlock σ)).flatten := by
  unfold readCode vertexBlock
  rfl

theorem getD_map_vertexBlock {n : ℕ} (σ : Fin n → Fin q) (order : List ℕ) (i : ℕ)
    (hi : i < order.length) :
    (order.map (vertexBlock σ)).getD i [] = vertexBlock σ (order.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem agrees_prefixPins_iff {n : ℕ} (σ : Fin n → Fin q) (order : List ℕ)
    (horder : IsReadingOrder n order) (u : List Bool) (k : ℕ) (hk : k ≤ n)
    (hu : (u.take (colourBits q * k)).length = colourBits q * k) :
    Agrees σ (prefixPins (colourBits q) order u k) ↔
      ((order.map (vertexBlock σ)).take k).flatten = u.take (colourBits q * k) := by
  have hlen : order.length = n := by rw [horder.length_eq, List.length_range]
  have hlt : ∀ i < n, order.getD i 0 < n := fun i hi => by
    have hm : order.getD i 0 ∈ order := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    simpa using horder.subset hm
  rw [flatten_take_blocks_iff (colourBits q) k _ _ (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have : v < n := by simpa using horder.subset hv
      simp [vertexBlock, this, colourCode_length]) hu (by simpa [hlen] using hk)]
  unfold Agrees prefixPins
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun i hi => ?_
  have hv := hlt i (by omega)
  have hblock : ((u.drop (colourBits q * i)).take (colourBits q)).length = colourBits q := by
    rw [List.length_take, List.length_drop]
    have : (u.take (colourBits q * k)).length ≤ u.length := List.length_take_le' _ _
    have hki : colourBits q * i + colourBits q ≤ colourBits q * k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega
  rw [getD_map_vertexBlock σ order i (by omega)]
  have hoi : order.getD i 0 = order[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [hoi] at hv ⊢
  simp only [vertexBlock, hv, dite_true]
  have hki : colourBits q * i + colourBits q ≤ colourBits q * k := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have hchunk : ((u.take (colourBits q * k)).drop (colourBits q * i)).take (colourBits q) =
      (u.drop (colourBits q * i)).take (colourBits q) := by
    rw [List.drop_take, List.take_take]
    congr 1
    omega
  rw [hchunk, colourCode_eq_iff (lt_two_pow_colourBits _) hblock]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩

theorem agrees_append_single_iff {n : ℕ} (σ : Fin n → Fin q) (pins : List (ℕ × ℕ)) {v : ℕ}
    (hv : v < n)
    (c : Fin q) : Agrees σ (pins ++ [(v, c.val)]) ↔ Agrees σ pins ∧ σ ⟨v, hv⟩ = c := by
  unfold Agrees
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun p hp => h p (Or.inl hp), ?_⟩
    obtain ⟨_, h2⟩ := h (v, c.val) (Or.inr rfl)
    exact Fin.ext h2
  · rintro ⟨h1, h2⟩ p (hp | rfl)
    · exact h1 p hp
    · exact ⟨hv, by rw [h2]⟩

/-- **The prefix sum as a pinned sum.** In a reading order, a prefix `u` of at
most `n` blocks fixes the colours of the first `k = ⌊|u| / b⌋` vertices read
(`prefixPins`). If `u` ends at the end of a block, the prefix sum is the sum of
the colour weights agreeing with these colours; otherwise it is the sum, over
the colours whose block extends the trailing bits, of the same sums with the
next vertex read prescribed that colour. -/
theorem condSum_eq_pinned (G : PlaneGraphInput) (order : List ℕ)
    (horder : IsReadingOrder G.val.vertices order) (u : List Bool)
    (hu : u.length ≤ G.val.vertices * colourBits q) :
    condSum P j G order u =
      if u.drop (colourBits q * (u.length / colourBits q)) = [] then
        pinnedWeightSum P j G (prefixPins (colourBits q) order u (u.length / colourBits q))
      else ∑ c : Fin q,
        if u.drop (colourBits q * (u.length / colourBits q)) <+: colourCode (colourBits q) c then
          pinnedWeightSum P j G (prefixPins (colourBits q) order u (u.length / colourBits q) ++
            [(order.getD (u.length / colourBits q) 0, c.val)])
        else 0 := by
  classical
  set n := G.val.vertices with hn
  set b := colourBits q with hb
  set k := u.length / b with hk
  have hlen : order.length = n := by rw [horder.length_eq, List.length_range]
  have hbk : b * k ≤ u.length := Nat.mul_div_le u.length b
  have hkn : k ≤ n := by
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [hk, h0, Nat.div_zero]; exact Nat.zero_le _
    · rw [hk]; exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact hu)
  have hw : (u.take (b * k)).length = b * k := by rw [List.length_take]; omega
  have hrest : (u.drop (b * k)).length ≤ b := by
    rw [List.length_drop]
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0, mul_zero] at hu; omega
    · have := Nat.mod_lt u.length hpos
      have := Nat.mod_add_div u.length b
      rw [← hk] at *; omega
  have hblocks : ∀ σ : Fin n → Fin q, ∀ x ∈ order.map (vertexBlock σ), x.length = b := by
    intro σ x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    have : v < n := by simpa using horder.subset hv
    simp [vertexBlock, this, colourCode_length, hb]
  have hiff : ∀ σ : Fin n → Fin q, u <+: readCode n order σ ↔
      Agrees σ (prefixPins b order u k) ∧ u.drop (b * k) <+: (order.map (vertexBlock σ)).getD k
          [] := by
    intro σ
    rw [readCode_eq, ← List.take_append_drop (b * k) u, prefix_blocks_iff b k _ _ _ (hblocks σ) hw
      (by simpa [hlen] using hkn) hrest, List.take_append_drop,
      agrees_prefixPins_iff σ order horder u k hkn hw]
  unfold condSum
  split_ifs with hnil
  · unfold pinnedWeightSum
    refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
    rw [hiff σ, hnil]
    simp
  · have hkn' : k < n := by
      rcases Nat.lt_or_ge k n with h | h
      · exact h
      · exfalso; apply hnil
        apply List.eq_nil_of_length_eq_zero
        rw [List.length_drop]
        have : n * b ≤ b * k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
    have hv : order.getD k 0 < n := by
      have hm : order.getD k 0 ∈ order := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      simpa using horder.subset hm
    have hget : ∀ σ : Fin n → Fin q, (order.map (vertexBlock σ)).getD k [] =
        colourCode b (σ ⟨order.getD k 0, hv⟩) := by
      intro σ
      rw [getD_map_vertexBlock σ order k (by omega)]
      unfold vertexBlock
      rw [dite_eq_left hv]
    calc (∑ σ : Fin n → Fin q, if u <+: readCode n order σ then colourWeight P j G σ else 0)
        = ∑ σ : Fin n → Fin q, ∑ c : Fin q, if u.drop (b * k) <+: colourCode b c then
            (if Agrees σ (prefixPins b order u k) ∧ σ ⟨order.getD k 0, hv⟩ = c then
              colourWeight P j G σ else 0) else 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_eq_single (σ ⟨order.getD k 0, hv⟩)]
          · rw [if_congr (hiff σ) rfl rfl, hget σ]
            by_cases h1 : u.drop (b * k) <+: colourCode b (σ ⟨order.getD k 0, hv⟩)
            · rw [ite_eq_left h1]
              exact if_congr ⟨fun h => ⟨h.1, rfl⟩, fun h => ⟨h.1, h1⟩⟩ rfl rfl
            · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
          · intro c _ hc
            split_ifs with h1 h2
            · exact absurd h2.2.symm hc
            · rfl
            · rfl
          · simp
      _ = ∑ c : Fin q, ∑ σ : Fin n → Fin q, if u.drop (b * k) <+: colourCode b c then
            (if Agrees σ (prefixPins b order u k) ∧ σ ⟨order.getD k 0, hv⟩ = c then
              colourWeight P j G σ else 0) else 0 := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with h1
          · unfold pinnedWeightSum
            refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
            rw [agrees_append_single_iff σ _ hv c]
          · simp

end SymPlGH.Paper.Witnesses
