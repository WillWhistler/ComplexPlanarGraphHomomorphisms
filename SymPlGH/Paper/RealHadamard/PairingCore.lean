module

public import SymPlGH.Paper.Example.Value

/-!
# Pairing the colourings of the twinned double: weights and steps

The pieces of the pairing of Section 49: the pairing of the colours of
positive and negative value of a `±1` function in increasing order, the edge
weights of Hadamard colourings for a shore assignment, the lift of colourings
from a merged graph, cluster pairings, and their passage through the deletion of
a parallel pair and of an isolated vertex.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

/-- The colours of value `1` of `g`, in increasing order. -/
def posList {q : ℕ} (g : Fin q → ℤ) : List (Fin q) := (List.finRange q).filter fun c => g c = 1

/-- The colours of value `-1` of `g`, in increasing order. -/
def negList {q : ℕ} (g : Fin q → ℤ) : List (Fin q) := (List.finRange q).filter fun c => g c = -1

/-- Pair the `j`th colour of value `1` with the `j`th colour of value `-1`; other
colours are fixed. -/
def colourPairing {q : ℕ} (g : Fin q → ℤ) (c : Fin q) : Fin q :=
  if g c = 1 then (negList g).getD ((posList g).idxOf c) c
  else if g c = -1 then (posList g).getD ((negList g).idxOf c) c else c

section ColourPairing

variable {q : ℕ} (g : Fin q → ℤ)

theorem mem_posList {c : Fin q} : c ∈ posList g ↔ g c = 1 := by
  simp [posList]

theorem mem_negList {c : Fin q} : c ∈ negList g ↔ g c = -1 := by
  simp [negList]

theorem nodup_posList : (posList g).Nodup := (List.nodup_finRange q).filter _

theorem nodup_negList : (negList g).Nodup := (List.nodup_finRange q).filter _

theorem colourPairing_pos (j : ℕ) (hP : j < (posList g).length) (hN : j < (negList g).length) :
    colourPairing g (posList g)[j] = (negList g)[j] := by
  have h1 : g (posList g)[j] = 1 := (mem_posList g).mp (List.getElem_mem hP)
  unfold colourPairing
  rw [ite_eq_left h1, (nodup_posList g).idxOf_getElem j hP, List.getD_eq_getElem _ _ hN]

theorem colourPairing_neg (j : ℕ) (hP : j < (posList g).length) (hN : j < (negList g).length) :
    colourPairing g (negList g)[j] = (posList g)[j] := by
  have h1 : g (negList g)[j] = -1 := (mem_negList g).mp (List.getElem_mem hN)
  have h2 : g (negList g)[j] ≠ 1 := by rw [h1]; decide
  unfold colourPairing
  rw [ite_eq_right h2, ite_eq_left h1, (nodup_negList g).idxOf_getElem j hN,
      List.getD_eq_getElem _ _ hP]

theorem card_filter_eq_length (p : Fin q → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((List.finRange q).filter fun c => decide (p c)).length := by
  rw [Fin.univ_def]
  rfl

/-- A function with values `±1` and sum zero takes each value equally often. -/
theorem length_posList_eq (hpm : ∀ c, g c = 1 ∨ g c = -1) (hsum : ∑ c, g c = 0) :
    (posList g).length = (negList g).length := by
  have hset : (Finset.univ.filter fun c => ¬ g c = 1) = Finset.univ.filter fun c => g c = -1 := by
    ext c
    rcases hpm c with h | h <;> simp [h]
  have h1 : ∑ c, g c = ((Finset.univ.filter fun c => g c = 1).card : ℤ) -
      (Finset.univ.filter fun c => g c = -1).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => g c = 1), hset,
      Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2 :
        ∀ c ∈ Finset.univ.filter (fun c => g c = 1), g c = 1),
      Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2 :
        ∀ c ∈ Finset.univ.filter (fun c => g c = -1), g c = -1)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    ring
  have h2 := card_filter_eq_length (fun c => g c = 1)
  have h3 := card_filter_eq_length (fun c => g c = -1)
  unfold posList negList
  rw [← h2, ← h3]
  omega

/-- Each colour of value `±1` is the `j`th colour of its sign for some `j`. -/
theorem exists_index (hpm : ∀ c, g c = 1 ∨ g c = -1)
    (hlen : (posList g).length = (negList g).length) (c : Fin q) :
    ∃ j, ∃ (hP : j < (posList g).length) (hN : j < (negList g).length),
      (posList g)[j] = c ∨ (negList g)[j] = c := by
  rcases hpm c with h | h
  · have hm := (mem_posList g).mpr h
    have hj := List.idxOf_lt_length_iff.mpr hm
    exact ⟨_, hj, hlen ▸ hj, Or.inl (List.getElem_idxOf hj)⟩
  · have hm := (mem_negList g).mpr h
    have hj := List.idxOf_lt_length_iff.mpr hm
    exact ⟨_, hlen ▸ hj, hj, Or.inr (List.getElem_idxOf hj)⟩

theorem colourPairing_involutive (hpm : ∀ c, g c = 1 ∨ g c = -1) (hsum : ∑ c, g c = 0) :
    Function.Involutive (colourPairing g) := by
  intro c
  obtain ⟨j, hP, hN, h | h⟩ := exists_index g hpm (length_posList_eq g hpm hsum) c <;>
    subst h
  · rw [colourPairing_pos g j hP hN, colourPairing_neg g j hP hN]
  · rw [colourPairing_neg g j hP hN, colourPairing_pos g j hP hN]

theorem colourPairing_neg_value (hpm : ∀ c, g c = 1 ∨ g c = -1) (hsum : ∑ c, g c = 0)
    (c : Fin q) : g (colourPairing g c) = - g c := by
  obtain ⟨j, hP, hN, h | h⟩ := exists_index g hpm (length_posList_eq g hpm hsum) c <;>
    subst h
  · rw [colourPairing_pos g j hP hN, (mem_negList g).mp (List.getElem_mem hN),
      (mem_posList g).mp (List.getElem_mem hP)]
  · rw [colourPairing_neg g j hP hN, (mem_negList g).mp (List.getElem_mem hN),
      (mem_posList g).mp (List.getElem_mem hP)]
    rfl

end ColourPairing


section Pairs

variable {α : Type} [Fintype α]

/-- For a sign-reversing involution whose nonzero fixed points have weight one, the
sum of the weights is the number of nonzero fixed points. -/
theorem sum_eq_card_fixed (w : α → ℤ) (ι : α → α) (hinv : Function.Involutive ι)
    (hneg : ∀ x, ι x ≠ x → w (ι x) = - w x) (hfix : ∀ x, ι x = x → w x ≠ 0 → w x = 1) :
    ∑ x, w x = Nat.card {x // w x ≠ 0 ∧ ι x = x} := by
  classical
  have h0 : ∑ x, (if ι x = x then 0 else w x) = 0 := by
    refine Finset.sum_ninvolution ι (fun x => ?_) (fun x hx => ?_) (fun x => Finset.mem_univ _)
      hinv
    · by_cases h : ι x = x
      · rw [ite_eq_left h, h, ite_eq_left h, add_zero]
      · have h' : ι (ι x) ≠ ι x := by rw [hinv x]; exact Ne.symm h
        rw [ite_eq_right h, ite_eq_right h', hneg x h, add_neg_cancel]
    · intro h
      exact hx (by rw [ite_eq_left h])
  have hsplit : ∀ x, w x = (if ι x = x then 0 else w x) +
      (if w x ≠ 0 ∧ ι x = x then 1 else 0) := by
    intro x
    by_cases h : ι x = x
    · by_cases hw : w x = 0
      · simp [h, hw]
      · simp [h, hfix x h hw]
    · simp [h]
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, h0, zero_add,
    Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Pairs

section Weights

variable {V E : Type}

/-- The weight of a Hadamard colouring `a` for a shore assignment: the product of
the edge factors `H(a_left, a_right)`. -/
def sidedWeight [Fintype E] (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ)
    (side : V → Bool) (a : V → Fin q) : ℤ :=
  ∏ e, sidedFactor H side a (G.src e) (G.dst e)

theorem sidedFactor_pm (hH : IsRealHadamard H) (side : V → Bool) (a : V → Fin q) (x y : V) :
    sidedFactor H side a x y = 1 ∨ sidedFactor H side a x y = -1 := by
  unfold sidedFactor
  split_ifs
  · exact hH.entry _ _
  · exact hH.entry _ _

theorem pm_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem sidedWeight_ne_zero (hH : IsRealHadamard H) [Fintype E] (G : MultiGraph V E)
    (side : V → Bool) (a : V → Fin q) : sidedWeight G H side a ≠ 0 := by
  unfold sidedWeight
  rw [Finset.prod_ne_zero_iff]
  intro e _
  rcases sidedFactor_pm hH side a (G.src e) (G.dst e) with h | h <;> rw [h] <;> decide

theorem sidedWeight_parallel (hH : IsRealHadamard H) [Fintype E] [DecidableEq E]
    {G : MultiGraph V E} {side : V → Bool} (hside : G.ProperSide side) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) (a : V → Fin q) :
    sidedWeight G H side a = sidedWeight (deleteTwo G e f) H side a := by
  unfold sidedWeight
  rw [prod_eq_mul_mul_prod_ne hef, sidedFactor_of_joins hside a hsame]
  have h1 : sidedFactor H side a (G.src e) (G.dst e) *
      sidedFactor H side a (G.src e) (G.dst e) = 1 := by
    unfold sidedFactor
    split_ifs <;> exact hH.mul_self _ _
  rw [h1, one_mul]
  rfl

theorem sidedWeight_isolated [Fintype E] {G : MultiGraph V E} (side : V → Bool) {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) (a : V → Fin q) :
    sidedWeight G H side a =
      sidedWeight (deleteVertex G z hz) H (fun x => side x.1) (fun x => a x.1) :=
  rfl

/-- The product of the two edge factors at `z`, towards `u` and `v`. -/
def pairFactor (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) (z u v : V)
    (a : V → Fin q) : ℤ :=
  sidedFactor H side a z u * sidedFactor H side a z v

/-- The product of the edge factors over the edge occurrences other than `e₁`, `e₂`. -/
def restWeight [Fintype E] [DecidableEq E] (G : MultiGraph V E)
    (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) (e₁ e₂ : E) (a : V → Fin q) : ℤ :=
  ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side a (G.src x.1) (G.dst x.1)

variable [DecidableEq V] [Fintype E] [DecidableEq E] {G : MultiGraph V E} {side : V → Bool}
  {z u v : V} {e₁ e₂ : E}

omit [DecidableEq V] in
theorem sidedWeight_eq_pair_mul_rest (hside : G.ProperSide side)
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v) (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v)
    (a : V → Fin q) :
    sidedWeight G H side a = pairFactor H side z u v a * restWeight G H side e₁ e₂ a := by
  unfold sidedWeight pairFactor restWeight
  rw [prod_eq_mul_mul_prod_ne (edges_ne_of_joins h₁ h₂ hu hv huv),
    sidedFactor_of_joins hside _ h₁, sidedFactor_of_joins hside _ h₂]

theorem restWeight_update (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (a : V → Fin q) (c : Fin q) :
    restWeight G H side e₁ e₂ (Function.update a z c) = restWeight G H side e₁ e₂ a := by
  unfold restWeight
  refine Finset.prod_congr rfl fun x _ => sidedFactor_congr rfl ?_ ?_
  · exact Function.update_of_ne (src_ne_of_mergeAt hinc x) _ _
  · exact Function.update_of_ne (dst_ne_of_mergeAt hinc x) _ _

theorem restWeight_merge (hside : G.ProperSide side) (h₁ : Joins G e₁ z u)
    (h₂ : Joins G e₂ z v) (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (huv : u ≠ v) (a : V → Fin q) (hauv : a u = a v) :
    restWeight G H side e₁ e₂ a =
      sidedWeight (mergeAt G hinc hu huv) H (fun x => side x.1) (fun x => a x.1) := by
  have hmerge := side_mergeVertex (side_eq_of_joins hside h₁ h₂) hu huv
  have hval : ∀ (y : V) (hy : y ≠ z), a y = a (mergeVertex hu huv y hy).1 := by
    intro y hy
    unfold mergeVertex
    split_ifs with h
    · subst h; exact hauv.symm
    · rfl
  unfold restWeight sidedWeight
  refine Finset.prod_congr rfl fun x _ => ?_
  have hs := src_ne_of_mergeAt hinc x
  have hd := dst_ne_of_mergeAt hinc x
  exact sidedFactor_congr (hmerge _ hs).symm (hval _ hs) (hval _ hd)

omit [DecidableEq V] in
theorem pairFactor_eq_one (hH : IsRealHadamard H) (a : V → Fin q) (hauv : a u = a v) :
    pairFactor H side z u v a = 1 := by
  unfold pairFactor sidedFactor
  rw [hauv]
  split_ifs <;> exact hH.mul_self _ _

omit [DecidableEq V] in
theorem pairFactor_pm (hH : IsRealHadamard H) (a : V → Fin q) :
    pairFactor H side z u v a = 1 ∨ pairFactor H side z u v a = -1 :=
  pm_mul (sidedFactor_pm hH side a z u) (sidedFactor_pm hH side a z v)

/-- For unequal neighbour indices the `q` choices at `z` give two-edge products of
sum zero, by orthogonality. -/
theorem sum_pairFactor_update (hH : IsRealHadamard H) (hu : u ≠ z) (hv : v ≠ z)
    (a : V → Fin q) (hauv : a u ≠ a v) :
    ∑ c, pairFactor H side z u v (Function.update a z c) = 0 := by
  have h := sum_pair_factor hH (side := side) (z := z) (u := u) (v := v)
    (fun c => Function.update a z c) (fun c => Function.update_self _ _ _)
    (fun c c' => by simp [Function.update_of_ne hu])
    (fun c c' => by simp [Function.update_of_ne hv]) (a z)
  unfold pairFactor
  rw [h]
  simp [Function.update_of_ne hu, Function.update_of_ne hv, hauv]

/-- The Hadamard colouring of `G` with index `c` at `z` and the indices of `b` on the
merged graph elsewhere; `v` takes the index of `u`. -/
noncomputable def mergeLift (hu : u ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q)
    (c : Fin q) : V → Fin q :=
  fun y => if h : y = z then c else b (mergeVertex hu huv y h)

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_z (hu : u ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q)
    (c : Fin q) : mergeLift hu huv b c z = c := by
  simp [mergeLift]

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_ne (hu : u ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q)
    (c : Fin q) {y : V} (hy : y ≠ z) : mergeLift hu huv b c y = b (mergeVertex hu huv y hy) := by
  simp [mergeLift, hy]

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_u (hu : u ≠ z) (huv : u ≠ v) (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q)
    (c : Fin q) : mergeLift hu huv b c u = b ⟨u, hu, huv⟩ := by
  rw [mergeLift_ne hu huv b c hu]
  unfold mergeVertex
  rw [dite_eq_right huv]

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_v (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v)
    (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q) (c : Fin q) :
    mergeLift hu huv b c v = b ⟨u, hu, huv⟩ := by
  rw [mergeLift_ne hu huv b c hv]
  unfold mergeVertex
  rw [dite_eq_left rfl]

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_restrict (hu : u ≠ z) (huv : u ≠ v)
    (b : {x : V // x ≠ z ∧ x ≠ v} → Fin q) (c : Fin q) :
    (fun x : {x : V // x ≠ z ∧ x ≠ v} => mergeLift hu huv b c x.1) = b := by
  funext x
  rw [mergeLift_ne hu huv b c x.2.1]
  unfold mergeVertex
  rw [dite_eq_right x.2.2]

omit [Fintype E] [DecidableEq E] in
theorem mergeLift_of_eq (hu : u ≠ z) (huv : u ≠ v) (a : V → Fin q) (hauv : a u = a v) :
    mergeLift hu huv (fun x => a x.1) (a z) = a := by
  funext y
  by_cases hy : y = z
  · subst hy; exact mergeLift_z hu huv _ _
  · rw [mergeLift_ne hu huv _ _ hy]
    unfold mergeVertex
    split_ifs with h
    · subst h; exact hauv
    · rfl

end Weights

/-- A cluster pairing of the Hadamard colourings for a proper shore assignment: an
involution reversing the sign of the weight off its fixed points, with fixed points
of weight one, changing the indices of one monochromatic set of vertices to one new
index, and with `n` fixed points. -/
structure IsClusterPairing {V E : Type} [Fintype E] (G : MultiGraph V E)
    (H : Matrix (Fin q) (Fin q) ℤ) (side : V → Bool) (ι : (V → Fin q) → V → Fin q)
    (n : ℕ) : Prop where
  involutive : Function.Involutive ι
  neg : ∀ a, ι a ≠ a → sidedWeight G H side (ι a) = - sidedWeight G H side a
  fixed : ∀ a, ι a = a → sidedWeight G H side a = 1
  cluster : ∀ a x y, ι a x ≠ a x → ι a y ≠ a y → a x = a y ∧ ι a x = ι a y
  card_fixed : Nat.card {a // ι a = a} = n

/-- Counting fixed points through a splitting: if every fixed point of `ι` is the lift
of a fixed point of `ι'` and a free coordinate, and every such lift is fixed, the
fixed points of `ι` are those of `ι'` times the free coordinate. -/
theorem card_fixed_eq_mul {A B C : Type} {ι : A → A} {ι' : B → B} (res : A → B)
    (top : A → C) (lift : B → C → A) (hres : ∀ b c, res (lift b c) = b)
    (htop : ∀ b c, top (lift b c) = c) (hlift : ∀ a, ι a = a → lift (res a) (top a) = a)
    (hfres : ∀ a, ι a = a → ι' (res a) = res a)
    (hflift : ∀ b c, ι' b = b → ι (lift b c) = lift b c) :
    Nat.card {a // ι a = a} = Nat.card {b // ι' b = b} * Nat.card C := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun a => (⟨res a.1, hfres a.1 a.2⟩, top a.1)
      invFun := fun p => ⟨lift p.1.1 p.2, hflift p.1.1 p.2 p.1.2⟩
      left_inv := fun a => Subtype.ext (hlift a.1 a.2)
      right_inv := fun p => Prod.ext (Subtype.ext (hres _ _)) (htop _ _) }

section Steps

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
/-- The pairing passes through the deletion of two parallel edge occurrences. -/
theorem IsClusterPairing.parallel (hH : IsRealHadamard H) {G : MultiGraph V E}
    {side : V → Bool} (hside : G.ProperSide side) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) {ι : (V → Fin q) → V → Fin q} {n : ℕ}
    (h : IsClusterPairing (deleteTwo G e f) H side ι n) : IsClusterPairing G H side ι n where
  involutive := h.involutive
  neg a ha := by
    rw [sidedWeight_parallel hH hside hef hsame, sidedWeight_parallel hH hside hef hsame]
    exact h.neg a ha
  fixed a ha := by
    rw [sidedWeight_parallel hH hside hef hsame]
    exact h.fixed a ha
  cluster := h.cluster
  card_fixed := h.card_fixed

omit [DecidableEq E] in
/-- At an isolated vertex the index is free; the pairing acts on the rest. -/
theorem IsClusterPairing.isolated {G : MultiGraph V E} {side : V → Bool} {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) {ι' : ({x : V // x ≠ z} → Fin q) → _} {n : ℕ}
    (h : IsClusterPairing (deleteVertex G z hz) H (fun x => side x.1) ι' n) {m : ℕ}
    (hm : m = n * q) :
    IsClusterPairing G H side
      (fun a => (splitOne z).symm (ι' (splitOne z a).1, (splitOne z a).2)) m := by
  subst hm
  set ι : (V → Fin q) → V → Fin q :=
    fun a => (splitOne z).symm (ι' (splitOne z a).1, (splitOne z a).2) with hιdef
  have hsplit : ∀ a, splitOne z (ι a) = (ι' (splitOne z a).1, (splitOne z a).2) := fun a =>
    Equiv.apply_symm_apply _ _
  have hres : ∀ a, (fun x : {x : V // x ≠ z} => ι a x.1) = ι' (fun x => a x.1) := fun a =>
    congrArg Prod.fst (hsplit a)
  have hfix : ∀ a, ι a = a ↔ ι' (fun x => a x.1) = fun x => a x.1 := by
    intro a
    constructor
    · intro ha
      rw [← hres a, ha]
    · intro ha
      apply (splitOne z).injective
      rw [hsplit]
      exact Prod.ext ha rfl
  have hval : ∀ a (x : V) (hx : x ≠ z), ι a x = ι' (fun x => a x.1) ⟨x, hx⟩ := fun a x hx =>
    congrFun (hres a) ⟨x, hx⟩
  have hz' : ∀ a, ι a z = a z := fun a => by simp [hιdef, splitOne]
  refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_, fun a x y hx hy => ?_, ?_⟩
  · apply (splitOne z).injective
    rw [hsplit, hsplit]
    exact Prod.ext (by simp [h.involutive _]) rfl
  · rw [sidedWeight_isolated side hz, sidedWeight_isolated side hz, hres]
    exact h.neg _ fun h' => ha ((hfix a).mpr h')
  · rw [sidedWeight_isolated side hz]
    exact h.fixed _ ((hfix a).mp ha)
  · have hxz : x ≠ z := fun e => hx (e ▸ hz' a)
    have hyz : y ≠ z := fun e => hy (e ▸ hz' a)
    rw [hval a x hxz] at hx ⊢
    rw [hval a y hyz] at hy ⊢
    exact h.cluster (fun x => a x.1) ⟨x, hxz⟩ ⟨y, hyz⟩ hx hy
  · have e : {a // ι a = a} ≃ {b // ι' b = b} × Fin q :=
      ((splitOne z).subtypeEquiv fun a => hfix a).trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun b => ι' b = b))
    rw [Nat.card_congr e, Nat.card_prod, h.card_fixed, Nat.card_eq_fintype_card,
      Fintype.card_fin]

end Steps

end SymPlGH.Paper.RealHadamard
