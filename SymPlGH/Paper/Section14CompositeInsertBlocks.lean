module

public import SymPlGH.Paper.Section14CompositeInsert

/-!
# The cup of a string cut into blocks, placed in a front (Section 14.10, Lemma 14.43, 'A cup in a front')

The cup of a string `X = X₁ ⋯ X_k` is placed at the position `n` of a front as nested cups of its blocks: the cup of
`X₁` at `n`, the cup of `X₂` at its midpoint `n + |X₁|`, and so on (`Disc.insertCups`). The front becomes
`L X X^∨ R` (`Disc.front_insertCups`), the disc stays valid (`Disc.valid_insertCups`), its port is unchanged, and a
cup can be placed at the old positions on both sides, at the end of every block and at its mirror image
(`Disc.placeable_insertCups`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-- **The cups of the blocks of a string placed at the position `n` of the front of a disc**, nested: each block at
the midpoint of the cup of the block before. -/
def Disc.insertCups : Disc W A → ℕ → List (List W) → Disc W A
  | Δ, _, [] => Δ
  | Δ, n, X :: Xs => Disc.insertCups (Δ.insertCup K n X) (n + X.length) Xs

variable {K}

theorem dualStr_append (X Y : List W) : dualStr K (X ++ Y) = dualStr K Y ++ dualStr K X := by
  simp [dualStr]

theorem Disc.port_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), (Δ.insertCups K n Xs).port = Δ.port
  | Δ, n, [] => rfl
  | Δ, n, X :: Xs => by
      simp only [Disc.insertCups]
      rw [Disc.port_insertCups _ _ Xs, Disc.port_insertCup]

/-- After the cup of a block, a cup can be placed at its midpoint. -/
theorem Disc.placeable_mid (Δ : Disc W A) (n : ℕ) (X : List W) (hv : Δ.Valid K) (hn : n ≤ (Disc.front K Δ).length)
    (hp : Δ.Placeable K n) : (Δ.insertCup K n X).Placeable K (n + X.length) ∧
      n + X.length ≤ (Disc.front K (Δ.insertCup K n X)).length := by
  refine ⟨Disc.placeable_insertCup Δ n X _ hv hn hp (.inr (.inl rfl)), ?_⟩
  rw [len_front_insertCup Δ n X hp hn]; omega

theorem Disc.valid_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) →
    Δ.Valid K → n ≤ (Disc.front K Δ).length → Δ.Placeable K n → (Δ.insertCups K n Xs).Valid K
  | Δ, n, [], _, hv, _, _ => hv
  | Δ, n, X :: Xs, hX, hv, hn, hp => by
      simp only [Disc.insertCups]
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid Δ n X hv hn hp
      exact Disc.valid_insertCups _ _ Xs (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
        (Disc.valid_insertCup Δ n X (hX X List.mem_cons_self) hv hp) hn' hp'

theorem Disc.front_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) →
    Δ.Valid K → n ≤ (Disc.front K Δ).length → Δ.Placeable K n →
    Disc.front K (Δ.insertCups K n Xs) =
      (Disc.front K Δ).take n ++ (Xs.flatten ++ dualStr K Xs.flatten) ++ (Disc.front K Δ).drop n
  | Δ, n, [], _, _, _, _ => by simp [Disc.insertCups, dualStr]
  | Δ, n, X :: Xs, hX, hv, hn, hp => by
      simp only [Disc.insertCups]
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid Δ n X hv hn hp
      rw [Disc.front_insertCups _ _ Xs (fun Y hY => hX Y (List.mem_cons_of_mem _ hY))
        (Disc.valid_insertCup Δ n X (hX X List.mem_cons_self) hv hp) hn' hp', Disc.front_insertCup Δ n X hp]
      have ht : ((Disc.front K Δ).take n ++ (X ++ dualStr K X) ++ (Disc.front K Δ).drop n).take (n + X.length) =
          (Disc.front K Δ).take n ++ X := by
        rw [List.append_assoc, List.take_append, List.length_take, Nat.min_eq_left hn,
          List.take_of_length_le (by simp), Nat.add_sub_cancel_left, List.append_assoc,
          List.take_append, List.take_of_length_le (le_refl _), Nat.sub_self, List.take_zero, List.append_nil]
      have hd : ((Disc.front K Δ).take n ++ (X ++ dualStr K X) ++ (Disc.front K Δ).drop n).drop (n + X.length) =
          dualStr K X ++ (Disc.front K Δ).drop n := by
        rw [List.append_assoc, List.drop_append, List.length_take, Nat.min_eq_left hn,
          List.drop_eq_nil_of_le (by simp), List.nil_append, Nat.add_sub_cancel_left, List.append_assoc,
          List.drop_left]
      rw [ht, hd, List.flatten_cons, dualStr_append]
      simp only [List.append_assoc]

theorem Disc.len_front_insertCups (Δ : Disc W A) (n : ℕ) (Xs : List (List W)) (hX : ∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w)
    (hv : Δ.Valid K) (hn : n ≤ (Disc.front K Δ).length) (hp : Δ.Placeable K n) :
    (Disc.front K (Δ.insertCups K n Xs)).length = (Disc.front K Δ).length + 2 * Xs.flatten.length := by
  rw [Disc.front_insertCups Δ n Xs hX hv hn hp]
  simp only [List.length_append, List.length_take, List.length_drop, len_dualStr]
  omega

/-- **A cup can be placed in the nested cups of blocks** at the old positions before and after them, at the end of
every block, and at the mirror image of every such end. -/
theorem Disc.placeable_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)) (m : ℕ),
    (∀ X ∈ Xs, ∀ w ∈ X, ¬ K.colour w) → Δ.Valid K → n ≤ (Disc.front K Δ).length → Δ.Placeable K n →
    ((m ≤ n ∧ Δ.Placeable K m) ∨ (n + 2 * Xs.flatten.length ≤ m ∧ Δ.Placeable K (m - 2 * Xs.flatten.length)) ∨
      (∃ j, m = n + (Xs.take j).flatten.length) ∨
      (∃ j, m = n + Xs.flatten.length + (Xs.flatten.length - (Xs.take j).flatten.length))) →
    (Δ.insertCups K n Xs).Placeable K m
  | Δ, n, [], m, _, _, _, hp, hm => by
      simp only [Disc.insertCups, List.flatten_nil, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
        List.take_nil, Nat.sub_self] at hm ⊢
      rcases hm with ⟨-, h⟩ | ⟨-, h⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact h
      · exact h
      · exact hp
      · exact hp
  | Δ, n, X :: Xs, m, hX, hv, hn, hp, hm => by
      simp only [Disc.insertCups]
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid Δ n X hv hn hp
      have hX' : ∀ Y ∈ Xs, ∀ w ∈ Y, ¬ K.colour w := fun Y hY => hX Y (List.mem_cons_of_mem _ hY)
      have hv' := Disc.valid_insertCup Δ n X (hX X List.mem_cons_self) hv hp
      have hle : ∀ j, (Xs.take j).flatten.length ≤ Xs.flatten.length := by
        intro j
        conv_rhs => rw [← List.take_append_drop j Xs]
        rw [List.flatten_append, List.length_append]; omega
      refine Disc.placeable_insertCups _ _ Xs m hX' hv' hn' hp' ?_
      simp only [List.flatten_cons, List.length_append] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨by omega, Disc.placeable_insertCup Δ n X m hv hn hp (.inl ⟨h1, h2⟩)⟩
      · refine Or.inr (Or.inl ⟨by omega, Disc.placeable_insertCup Δ n X _ hv hn hp (.inr (.inr ⟨by omega, ?_⟩))⟩)
        rw [show m - 2 * Xs.flatten.length - 2 * X.length = m - 2 * (X.length + Xs.flatten.length) by omega]
        exact h2
      · rcases j with _ | j
        · exact Or.inl ⟨by simp, Disc.placeable_insertCup Δ n X _ hv hn hp (.inl ⟨by simp, by simpa using hp⟩)⟩
        · refine Or.inr (Or.inr (Or.inl ⟨j, ?_⟩))
          simp only [List.take_succ_cons, List.flatten_cons, List.length_append]; omega
      · rcases j with _ | j
        · refine Or.inr (Or.inl ⟨by simp; omega, Disc.placeable_insertCup Δ n X _ hv hn hp
            (.inr (.inr ⟨by simp; omega, ?_⟩))⟩)
          simp only [List.take_zero, List.flatten_nil, List.length_nil]
          rw [show n + (X.length + Xs.flatten.length) + (X.length + Xs.flatten.length - 0) -
            2 * Xs.flatten.length - 2 * X.length = n by omega]
          exact hp
        · refine Or.inr (Or.inr (Or.inr ⟨j, ?_⟩))
          have := hle j
          simp only [List.take_succ_cons, List.flatten_cons, List.length_append]; omega

end SymPlGH.Paper.Section14Composite
