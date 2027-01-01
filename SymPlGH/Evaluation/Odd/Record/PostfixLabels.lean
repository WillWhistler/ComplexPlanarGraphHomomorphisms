module

public import SymPlGH.Evaluation.Odd.Record.Tokens
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import Mathlib.Data.List.SplitLengths

/-!
# The labels of an expression token by token

See Section 15.

The tokens of an expression are written in postfix (`Expr.tokens`), its labels in prefix order
(`Expr.encode`: the label of a node, then those of its two factors). Reading the tokens with a stack
of index lists, a binary token joins the two last lists under its own index (`prefixStep`); after a
whole expression the stack holds the postfix indices of its nodes in prefix order (`prefixIdx`,
`foldl_prefixStep`). The label word cut by the label counts of the nodes in that order gives the labels
of each node (`prefixLabels`), and reading them back at the prefix place of every postfix index gives
the labels of each token in postfix order (`postLabels`, `postLabels_eq_gather`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- **One step of the prefix order**: a binary token joins the two last index lists under its own
index; any other token starts a new list. -/
def prefixStep (st : List (List ℕ)) (it : ℕ × ExprToken) : List (List ℕ) :=
  if it.2.1 = 3 ∨ it.2.1 = 4 then (it.1 :: ((st[1]?.getD []) ++ (st[0]?.getD []))) :: st.drop 2
  else [it.1] :: st

namespace Expr

/-- The postfix indices of the nodes of an expression in prefix order, the tokens counted from `o`. -/
def prefixIdx : ∀ {u v : List (Fin n)}, Expr S u v → ℕ → List ℕ
  | _, _, coupon _, o => [o]
  | _, _, id _, o => [o]
  | _, _, read _, o => [o]
  | _, _, comp f g, o =>
      (o + f.tokens.length + g.tokens.length) :: (prefixIdx f o ++ prefixIdx g (o + f.tokens.length))
  | _, _, tensor f g, o =>
      (o + f.tokens.length + g.tokens.length) :: (prefixIdx f o ++ prefixIdx g (o + f.tokens.length))

/-- Reindexing the indexed map of a list by `o + (j + m)` is the same as by `o + m + j`. -/
theorem mapIdx_shift (l : List ExprToken) (o m : ℕ) :
    l.mapIdx (fun j t => (o + (j + m), t)) = l.mapIdx (fun j t => (o + m + j, t)) := by
  congr 1
  funext j t
  rw [Nat.add_comm j m, Nat.add_assoc]

/-- **The stack reading gives the prefix order.** -/
theorem foldl_prefixStep : ∀ {u v : List (Fin n)} (e : Expr S u v) (o : ℕ) (st : List (List ℕ)),
    (e.tokens.mapIdx fun j t => (o + j, t)).foldl prefixStep st = e.prefixIdx o :: st
  | _, _, coupon _, o, st => by simp [tokens, prefixIdx, prefixStep]
  | _, _, id _, o, st => by simp [tokens, prefixIdx, prefixStep]
  | _, _, read _, o, st => by simp [tokens, prefixIdx, prefixStep]
  | _, _, comp f g, o, st => by
    simp only [tokens, List.mapIdx_append, List.foldl_append, List.length_append, mapIdx_shift]
    rw [foldl_prefixStep f o st, foldl_prefixStep g (o + f.tokens.length)]
    simp [prefixStep, prefixIdx, Nat.add_assoc]
  | _, _, tensor f g, o, st => by
    simp only [tokens, List.mapIdx_append, List.foldl_append, List.length_append, mapIdx_shift]
    rw [foldl_prefixStep f o st, foldl_prefixStep g (o + f.tokens.length)]
    simp [prefixStep, prefixIdx, Nat.add_assoc]

/-- The label symbols of every node, in prefix order. -/
def prefixLabels (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → List (List ℕ)
  | _, _, coupon _, g => [[(code g).val]]
  | _, _, id _, g => [[(code g).val]]
  | _, _, read _, ℓ => [[(code ℓ.1).val, (readerLetter hr ℓ.2).val]]
  | _, _, comp f g, ℓ => [(code ℓ.1).val] :: (prefixLabels code hr f ℓ.2.1 ++ prefixLabels code hr g ℓ.2.2)
  | _, _, tensor f g, ℓ => [(code ℓ.1).val] :: (prefixLabels code hr f ℓ.2.1 ++ prefixLabels code hr g ℓ.2.2)

/-- The label symbols of every node, in postfix order (token by token). -/
def postLabels (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Labels G readers e → List (List ℕ)
  | _, _, coupon _, g => [[(code g).val]]
  | _, _, id _, g => [[(code g).val]]
  | _, _, read _, ℓ => [[(code ℓ.1).val, (readerLetter hr ℓ.2).val]]
  | _, _, comp f g, ℓ => postLabels code hr f ℓ.2.1 ++ postLabels code hr g ℓ.2.2 ++ [[(code ℓ.1).val]]
  | _, _, tensor f g, ℓ => postLabels code hr f ℓ.2.1 ++ postLabels code hr g ℓ.2.2 ++ [[(code ℓ.1).val]]

/-- The values of the encoded labels of an expression are the flattened prefix labels. -/
theorem encode_eq_flatten (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e),
      (encode code hr e ℓ).map Fin.val = (prefixLabels code hr e ℓ).flatten
  | _, _, coupon _, _ => rfl
  | _, _, id _, _ => rfl
  | _, _, read _, _ => rfl
  | _, _, comp f g, ℓ => by
    simp [encode, prefixLabels, encode_eq_flatten code hr f, encode_eq_flatten code hr g]
  | _, _, tensor f g, ℓ => by
    simp [encode, prefixLabels, encode_eq_flatten code hr f, encode_eq_flatten code hr g]

/-- The number of label symbols of a token. -/
def labelCount (t : ExprToken) : ℕ := if t.1 = 2 then 2 else 1

/-- The label positions of a binary node align with the positions of its two operands. -/
theorem binary_align (o : ℕ) (Tf Tg : List ExprToken) (op : ExprToken) (hop : labelCount op = 1)
    (Pf Pg : List ℕ) (PLf PLg Lf Lg : List (List ℕ)) (c : ℕ)
    (hf1 : Pf.length = Tf.length) (hf2 : PLf.length = Tf.length) (hf3 : Lf.length = Tf.length)
    (hf4 : Pf.Nodup)
    (hf5 : ∀ k (hk : k < Pf.length), o ≤ Pf[k] ∧ Pf[k] - o < Tf.length ∧ Lf[Pf[k] - o]? = PLf[k]? ∧
      PLf[k]?.map List.length = Tf[Pf[k] - o]?.map labelCount)
    (hg1 : Pg.length = Tg.length) (hg2 : PLg.length = Tg.length) (hg3 : Lg.length = Tg.length)
    (hg4 : Pg.Nodup)
    (hg5 : ∀ k (hk : k < Pg.length), o + Tf.length ≤ Pg[k] ∧ Pg[k] - (o + Tf.length) < Tg.length ∧
      Lg[Pg[k] - (o + Tf.length)]? = PLg[k]? ∧
      PLg[k]?.map List.length = Tg[Pg[k] - (o + Tf.length)]?.map labelCount) :
    ((o + Tf.length + Tg.length) :: (Pf ++ Pg)).length = (Tf ++ Tg ++ [op]).length ∧
      ([c] :: (PLf ++ PLg)).length = (Tf ++ Tg ++ [op]).length ∧
      (Lf ++ Lg ++ [[c]]).length = (Tf ++ Tg ++ [op]).length ∧
      ((o + Tf.length + Tg.length) :: (Pf ++ Pg)).Nodup ∧
      (∀ k (hk : k < ((o + Tf.length + Tg.length) :: (Pf ++ Pg)).length),
        o ≤ ((o + Tf.length + Tg.length) :: (Pf ++ Pg))[k] ∧
        ((o + Tf.length + Tg.length) :: (Pf ++ Pg))[k] - o < (Tf ++ Tg ++ [op]).length ∧
        (Lf ++ Lg ++ [[c]])[((o + Tf.length + Tg.length) :: (Pf ++ Pg))[k] - o]? =
          ([c] :: (PLf ++ PLg))[k]? ∧
        (([c] :: (PLf ++ PLg))[k]?.map List.length) =
          ((Tf ++ Tg ++ [op])[((o + Tf.length + Tg.length) :: (Pf ++ Pg))[k] - o]?.map labelCount)) := by
  have hfb : ∀ x ∈ Pf, o ≤ x ∧ x < o + Tf.length := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := hf5 k hk; omega
  have hgb : ∀ x ∈ Pg, o + Tf.length ≤ x ∧ x < o + Tf.length + Tg.length := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have := hg5 k hk; omega
  refine ⟨by simp [hf1, hg1]; omega, by simp [hf2, hg2]; omega, by simp [hf3, hg3], ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, hf4, hg4, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · have := hfb _ h; omega
      · have := hgb _ h; omega
    · have := hfb a ha; have := hgb b hb; omega
  · intro k hk
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, List.getElem?_cons_zero, Option.map_some, List.length_append,
        List.length_singleton]
      have h0 : o + Tf.length + Tg.length - o - (Tf.length + Tg.length) = 0 := by omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [List.getElem?_append_right (by simp [hf3, hg3]; omega)]
        simp [hf3, hg3, h0]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp [h0, hop]
    · simp only [List.getElem_cons_succ, List.getElem?_cons_succ, List.length_cons, List.length_append] at hk ⊢
      by_cases hkf : k < Pf.length
      · rw [List.getElem_append_left hkf]
        obtain ⟨h1, h2, h3, h4⟩ := hf5 k hkf
        refine ⟨h1, by simp; omega, ?_, ?_⟩
        · rw [List.append_assoc, List.getElem?_append_left (by omega), h3,
            List.getElem?_append_left (by omega)]
        · rw [List.getElem?_append_left (by omega), h4, List.append_assoc,
            List.getElem?_append_left (by omega)]
      · have hkg : k - Pf.length < Pg.length := by omega
        rw [List.getElem_append_right (by omega)]
        obtain ⟨h1, h2, h3, h4⟩ := hg5 (k - Pf.length) hkg
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega)]
          have e1 : Pg[k - Pf.length] - o - Lf.length = Pg[k - Pf.length] - (o + Tf.length) := by omega
          have e2 : k - PLf.length = k - Pf.length := by omega
          rw [e1, h3, e2]
        · rw [List.getElem?_append_right (by omega), List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          have e1 : Pg[k - Pf.length] - o - Tf.length = Pg[k - Pf.length] - (o + Tf.length) := by omega
          have e2 : k - PLf.length = k - Pf.length := by omega
          rw [e1, e2, h4]

/-- **The alignment of the prefix and postfix orders**: the prefix list is a list of distinct postfix
indices in range, of the length of the token word, and at each place it carries the postfix labels
of its index and the label count of its token. -/
theorem prefix_align (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Labels G readers e) (o : ℕ),
      (e.prefixIdx o).length = e.tokens.length ∧
      (prefixLabels code hr e ℓ).length = e.tokens.length ∧
      (postLabels code hr e ℓ).length = e.tokens.length ∧
      (e.prefixIdx o).Nodup ∧
      (∀ k (hk : k < (e.prefixIdx o).length),
        o ≤ (e.prefixIdx o)[k] ∧ (e.prefixIdx o)[k] - o < e.tokens.length ∧
        (postLabels code hr e ℓ)[(e.prefixIdx o)[k] - o]? = (prefixLabels code hr e ℓ)[k]? ∧
        ((prefixLabels code hr e ℓ)[k]?.map List.length) =
          (e.tokens[(e.prefixIdx o)[k] - o]?.map labelCount))
  | _, _, coupon _, g, o => by
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, fun k hk => ?_⟩
    simp only [prefixIdx, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simp [prefixIdx, tokens, prefixLabels, postLabels, labelCount]
  | _, _, id _, g, o => by
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, fun k hk => ?_⟩
    simp only [prefixIdx, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simp [prefixIdx, tokens, prefixLabels, postLabels, labelCount]
  | _, _, read _, ℓ, o => by
    refine ⟨rfl, rfl, rfl, List.nodup_singleton _, fun k hk => ?_⟩
    simp only [prefixIdx, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    simp [prefixIdx, tokens, prefixLabels, postLabels, labelCount]
  | _, _, comp f g, ℓ, o => by
    obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := prefix_align code hr f ℓ.2.1 o
    obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := prefix_align code hr g ℓ.2.2 (o + f.tokens.length)
    simp only [prefixIdx, prefixLabels, postLabels, tokens]
    exact binary_align o f.tokens g.tokens _ rfl _ _ _ _ _ _ _
      hf1 hf2 hf3 hf4 hf5 hg1 hg2 hg3 hg4 hg5
  | _, _, tensor f g, ℓ, o => by
    obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := prefix_align code hr f ℓ.2.1 o
    obtain ⟨hg1, hg2, hg3, hg4, hg5⟩ := prefix_align code hr g ℓ.2.2 (o + f.tokens.length)
    simp only [prefixIdx, prefixLabels, postLabels, tokens]
    exact binary_align o f.tokens g.tokens _ rfl _ _ _ _ _ _ _
      hf1 hf2 hf3 hf4 hf5 hg1 hg2 hg3 hg4 hg5

/-- A duplicate-free list of `m` naturals below `m` contains every natural below `m`. -/
theorem mem_of_nodup_lt {P : List ℕ} {m : ℕ} (hnd : P.Nodup) (hl : P.length = m)
    (hlt : ∀ x ∈ P, x < m) {i : ℕ} (hi : i < m) : i ∈ P := by
  have hsub : P.toFinset ⊆ Finset.range m := fun x hx => Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hcard : (Finset.range m).card ≤ P.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hl]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.mpr hi

/-- **The postfix labels are the prefix labels read back at the prefix place of every postfix
index.** -/
theorem postLabels_eq_gather (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Labels G readers e) :
    postLabels code hr e ℓ = (List.range e.tokens.length).map fun i =>
      (prefixLabels code hr e ℓ).getD ((e.prefixIdx 0).idxOf i) [] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := prefix_align code hr e ℓ 0
  apply List.ext_getElem
  · simp [h3]
  · intro i hi _
    rw [List.getElem_map, List.getElem_range]
    have hlt : ∀ x ∈ e.prefixIdx 0, x < e.tokens.length := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have := (h5 k hk).2.1; omega
    have hmem := mem_of_nodup_lt h4 h1 hlt (by rw [← h3]; exact hi)
    have hk := List.idxOf_lt_length_of_mem hmem
    obtain ⟨-, -, h53, -⟩ := h5 _ hk
    rw [List.getElem_idxOf, Nat.sub_zero, List.getElem?_eq_getElem hi] at h53
    rw [List.getD_eq_getElem?_getD, ← h53]
    rfl

/-- Splitting the flattening of a list of lists by their lengths recovers the list. -/
theorem splitLengths_flatten {α : Type} : ∀ L : List (List α), (L.map List.length).splitLengths L.flatten = L
  | [] => rfl
  | l :: L => by
    rw [List.map_cons, List.splitLengths_cons, List.flatten_cons, List.take_left' rfl, List.drop_left' rfl,
      splitLengths_flatten L]

/-- **The prefix labels are the label word cut by the label counts in prefix order.** -/
theorem prefixLabels_eq_split (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Labels G readers e) :
    ((e.prefixIdx 0).map fun i => labelCount (e.tokens.getD i (0, []))).splitLengths
        ((encode code hr e ℓ).map Fin.val) = prefixLabels code hr e ℓ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := prefix_align code hr e ℓ 0
  rw [encode_eq_flatten]
  have hc : (e.prefixIdx 0).map (fun i => labelCount (e.tokens.getD i (0, []))) =
      (prefixLabels code hr e ℓ).map List.length := by
    apply List.ext_getElem
    · simp [h1, h2]
    · intro k hk1 hk2
      simp only [List.getElem_map]
      have hk : k < (e.prefixIdx 0).length := by simpa using hk1
      obtain ⟨-, hb, -, h54⟩ := h5 k hk
      simp only [Nat.sub_zero] at hb h54
      rw [List.getElem?_eq_getElem (by rw [h2, ← h1]; exact hk), List.getElem?_eq_getElem hb] at h54
      simp only [Option.map_some, Option.some.injEq] at h54
      rw [h54, List.getD_eq_getElem _ _ hb]
  rw [hc, splitLengths_flatten]

end Expr

end SymPlGH.Evaluation.Odd.Record
