module

public import SymPlGH.Decision.Even.Open.LPStep
public import SymPlGH.Decision.Even.Open.BORegion

/-!
# The region of a retired tree

Lemma 14.22 (every component losing its last incidence is a tree, and an unmarked tree is replaced by its
expansion, Section 42) and Theorem 42.1 (each such tree is cut before any adjacent old content is absorbed, so
that every old port is free): at a black leaf petal the closed tree of `u` (its root tree with the graft at
its corner) is summed into the content of the white face `W` on the other side of
`u`. The reading of `W` loses the block `K` (the
white corner of `u` and the fringes of the edge between the corner of `u` and the hub) and gains the cup legs `c₁ ++ c₂ᵣ`
of the graft at the hub; the new map of `W` sums the old map against the state of the closed tree (`retireMap`).

* `retireMap`, `retireMap_value`: on the new reading the map is the sum over the names of `K` and of the cup legs `d₁`,
  `d₂` of the closed tree of the old map, the closed tree and the two indicators joining `d₁` to `c₁` and `d₂` to `c₂` —
  the content of the field `region` of the steps of `LPStep`;
* `closedState`, `closedState_eq`: the closed tree read on the indices of its names;
* `lp_reading_old`: the reading of `W` before the move, the corner of `u` and the fringes of the edge after it;
* `afterMark_replace`: a block away from the marks replaced by another, read from a mark.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### The map after the retirement -/

/-- **The map of a region after a closed tree is retired into it**: on the legs `p ++ c₁ ++ c₂ᵣ ++ s` of the new reading
(the lengths of `p`, `c₁` and `c₂` given), the sum over the assignments `k` of the word `wK` of the legs taken into the
closed tree of the old map on `p ++ k ++ s` times the state `X` of the closed tree on `k`, the indices of `c₁` and the
indices of `c₂`. -/
def retireMap (dim : ℕ → ℕ) (wK : Word) (R X : List ℕ → ℂ) (nP n₁ n₂ : ℕ) (l : List ℕ) : ℂ :=
  sumOver dim wK fun k =>
    R (l.take nP ++ k ++ ((l.drop nP).drop n₁).drop n₂) *
      X (k ++ (l.drop nP).take n₁ ++ (((l.drop nP).drop n₁).take n₂).reverse)

/-- The names of three lists assigned in turn, read on the three lists. -/
theorem map_assign_three (ℓ : ℕ → ℕ) (K d₁ d₂ k u₁ u₂ : List ℕ) (hnd : (K ++ d₁ ++ d₂).Nodup)
    (hk : k.length = K.length) (hu₁ : u₁.length = d₁.length) (hu₂ : u₂.length = d₂.length) :
    K.map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂) = k ∧
      d₁.map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂) = u₁ ∧
      d₂.map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂) = u₂ ∧
      ∀ n, n ∉ K ++ d₁ ++ d₂ → assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂ n = ℓ n := by
  have h12 := List.nodup_append.mp hnd
  have h1 := List.nodup_append.mp h12.1
  refine ⟨?_, ?_, map_assign _ d₂ u₂ h12.2.1 hu₂, fun n hn => ?_⟩
  · rw [List.map_congr_left fun n hn => assign_of_not_mem _ d₂ u₂ (fun h => h12.2.2 n
      (List.mem_append_left _ hn) n h rfl)]
    rw [List.map_congr_left fun n hn => assign_of_not_mem _ d₁ u₁ (fun h => h1.2.2 n hn n h rfl)]
    exact map_assign ℓ K k h1.1 hk
  · rw [List.map_congr_left fun n hn => assign_of_not_mem _ d₂ u₂ (fun h => h12.2.2 n
      (List.mem_append_right _ hn) n h rfl)]
    exact map_assign _ d₁ u₁ h1.2.1 hu₁
  · simp only [List.mem_append, not_or] at hn
    rw [assign_of_not_mem _ d₂ u₂ hn.2, assign_of_not_mem _ d₁ u₁ hn.1.2, assign_of_not_mem ℓ K k hn.1.1]

/-- **The value of the map after the retirement**: on the new legs it is the sum over the names `K ++ d₁ ++ d₂` of the
old map, the state of the closed tree and the two indicators. -/
theorem retireMap_value (dim : ℕ → ℕ) (ltr : ℕ → Letter) (R X : List ℕ → ℂ) (P K S c₁ c₂ d₁ d₂ : List ℕ)
    (ℓ : ℕ → ℕ) (hnd : (K ++ d₁ ++ d₂).Nodup) (hout : ∀ n ∈ P ++ S ++ c₁ ++ c₂, n ∉ K ++ d₁ ++ d₂)
    (v₁ : Valid dim (d₁.map ltr) (c₁.map ℓ)) (v₂ : Valid dim (d₂.map ltr) (c₂.map ℓ)) :
    retireMap dim (K.map ltr) R X P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ) =
      sumVars (fun n => dim (ltr n).1) (K ++ d₁ ++ d₂) (fun ℓ'' =>
        R ((P ++ K ++ S).map ℓ'') * X ((K ++ d₁ ++ d₂).map ℓ'') *
          (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ'')) ℓ := by
  have hl₁ : (c₁.map ℓ).length = d₁.length := by rw [← v₁.length_eq]; simp
  have hl₂ : (c₂.map ℓ).length = d₂.length := by rw [← v₂.length_eq]; simp
  -- the left side
  have hlhs : retireMap dim (K.map ltr) R X P.length c₁.length c₂.length ((P ++ c₁ ++ c₂.reverse ++ S).map ℓ) =
      sumOver dim (K.map ltr) fun k => R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ c₁.map ℓ ++ c₂.map ℓ) := by
    unfold retireMap
    simp only [List.map_append, List.append_assoc, List.map_reverse]
    have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
      fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
    rw [(t (P.map ℓ) _ _ (by simp)).1, (t (P.map ℓ) _ _ (by simp)).2, (t (c₁.map ℓ) _ _ (by simp)).1,
      (t (c₁.map ℓ) _ _ (by simp)).2, (t ((c₂.map ℓ).reverse) _ _ (by simp)).1,
      (t ((c₂.map ℓ).reverse) _ _ (by simp)).2, List.reverse_reverse]
  rw [hlhs, sumVars_append, sumVars_append, sumVars_eq_sumOver dim ltr K]
  refine sumOver_congr dim (K.map ltr) fun k hk => ?_
  have hkl : k.length = K.length := by rw [← hk.length_eq]; simp
  rw [sumVars_eq_sumOver dim ltr d₁]
  have inner : ∀ u₁, Valid dim (d₁.map ltr) u₁ →
      sumVars (fun n => dim (ltr n).1) d₂ (fun ℓ'' =>
        R ((P ++ K ++ S).map ℓ'') * X ((K ++ d₁ ++ d₂).map ℓ'') * (joinVal d₁ c₁ ℓ'' * joinVal d₂ c₂ ℓ''))
        (assign (assign ℓ K k) d₁ u₁) =
      (if u₁ = c₁.map ℓ then 1 else 0) * (R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ u₁ ++ c₂.map ℓ)) := by
    intro u₁ hu₁
    have hu₁l : u₁.length = d₁.length := by rw [← hu₁.length_eq]; simp
    rw [sumVars_eq_sumOver dim ltr d₂]
    have key : ∀ u₂, Valid dim (d₂.map ltr) u₂ →
        R ((P ++ K ++ S).map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂)) *
            X ((K ++ d₁ ++ d₂).map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂)) *
            (joinVal d₁ c₁ (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂) *
              joinVal d₂ c₂ (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂)) =
          (if u₁ = c₁.map ℓ then 1 else 0) * (R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ u₁ ++ u₂)) *
            (if c₂.map ℓ = u₂ then 1 else 0) := by
      intro u₂ hu₂
      have hu₂l : u₂.length = d₂.length := by rw [← hu₂.length_eq]; simp
      obtain ⟨eK, e₁, e₂, eo⟩ := map_assign_three ℓ K d₁ d₂ k u₁ u₂ hnd hkl hu₁l hu₂l
      have eP : ∀ L : List ℕ, (∀ n ∈ L, n ∈ P ++ S ++ c₁ ++ c₂) →
          L.map (assign (assign (assign ℓ K k) d₁ u₁) d₂ u₂) = L.map ℓ := fun L hL =>
        List.map_congr_left fun n hn => eo n (hout n (hL n hn))
      have hP := eP P fun n hn => by simp [hn]
      have hS := eP S fun n hn => by simp [hn]
      have hc₁ := eP c₁ fun n hn => by simp [hn]
      have hc₂ := eP c₂ fun n hn => by simp [hn]
      simp only [List.map_append, hP, hS, eK, e₁, e₂, joinVal, hc₁, hc₂]
      by_cases h₁ : u₁ = c₁.map ℓ
      · subst h₁
        by_cases h₂ : u₂ = c₂.map ℓ
        · subst h₂; simp
        · have h₂' : ¬ c₂.map ℓ = u₂ := fun e => h₂ e.symm
          simp [h₂, h₂']
      · simp [h₁]
    rw [sumOver_congr dim (d₂.map ltr) key]
    rw [sumOver_delta_left dim (d₂.map ltr) (c₂.map ℓ) v₂ (fun u₂ =>
      (if u₁ = c₁.map ℓ then 1 else 0) * (R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ u₁ ++ u₂)))]
  rw [sumOver_congr dim (d₁.map ltr) inner]
  rw [← MagicBlocks.sumOver_delta dim (d₁.map ltr) (c₁.map ℓ) v₁
    (fun u₁ => R (P.map ℓ ++ k ++ S.map ℓ) * X (k ++ u₁ ++ c₂.map ℓ))]
  refine sumOver_congr dim (d₁.map ltr) fun u₁ _ => ?_
  by_cases h : u₁ = c₁.map ℓ
  · subst h; simp
  · simp [h, show ¬ c₁.map ℓ = u₁ from fun e => h e.symm]

/-! ### The closed tree on the indices of its names -/

/-- **The state of a closed tree on the indices of its names**: the root tree `T` and the graft `g` at its root, summed
over the root colour, with the names `N` read from a list of indices. -/
def closedState (K : StrandKit) (T g : CTree) (N : List ℕ) (v : List ℕ) : ℂ :=
  ∑ c : Fin K.q, T.val K c.val (fun _ => 0) (assign (fun _ => 0) N v) *
    g.val K c.val (fun _ => 0) (assign (fun _ => 0) N v)

/-- **The closed tree reads the indices of its names**: a closed tree without leaves whose legs are among the distinct
names `N` is its state on the indices of `N`. -/
theorem closedState_eq (K : StrandKit) (T g : CTree) (N : List ℕ) (hnd : N.Nodup) (hT : T.leaves = [])
    (hg : g.leaves = []) (hTl : ∀ n ∈ T.legs, n ∈ N) (hgl : ∀ n ∈ g.legs, n ∈ N) (κ ℓ : ℕ → ℕ) :
    ∑ c : Fin K.q, T.val K c.val κ ℓ * g.val K c.val κ ℓ = closedState K T g N (N.map ℓ) := by
  unfold closedState
  refine Finset.sum_congr rfl fun c _ => ?_
  have hv : ∀ n ∈ N, ℓ n = assign (fun _ => 0) N (N.map ℓ) n := by
    intro n hn
    have := map_assign (fun _ => 0) N (N.map ℓ) hnd (by simp)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    have h2 := congrArg (fun l => l[i]?) this
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at h2
    exact (Option.some.inj h2).symm
  rw [CTree.val_colours_of_leaves_nil T hT c.val κ (fun _ => 0) ℓ,
    CTree.val_colours_of_leaves_nil g hg c.val κ (fun _ => 0) ℓ,
    CTree.val_congr_legs T c.val (fun _ => 0) fun n hn => hv n (hTl n hn),
    CTree.val_congr_legs g c.val (fun _ => 0) fun n hn => hv n (hgl n hn)]

/-! ### The reading of the face of the retired tree -/

variable {D : Type}

/-- **The reading of `W` before a black leaf petal** (the face listed `re₁ :: re₂ :: L` with `w₀ :: L'` the run after
the petal): the entries of the run, the fringes of the edge `e₂` with the white corner of the petal vertex (`seg e₁`),
and the fringes of the edge `e₁` with the corner `h₁` of the hub. -/
theorem lp_reading_old (dc : Deco D) {e₁ e₂ h₁ re₁ re₂ w₀ : D} (L' : List D)
    (hre₁ : dc.right re₁ = e₁) (hre₂ : dc.right re₂ = e₂)
    (hl₁ : dc.right ((w₀ :: L').getLast (List.cons_ne_nil _ _)) = h₁) :
    dc.reading (re₁ :: re₂ :: w₀ :: L') =
      dc.chain re₂ (w₀ :: L') ++ ((dc.fringeLegs e₂).map Sum.inl ++ dc.seg e₁) ++
        ((dc.fringeLegs e₁).map Sum.inl ++ dc.seg h₁) := by
  have hlast : (re₁ :: re₂ :: w₀ :: L').getLast? = some ((w₀ :: L').getLast (List.cons_ne_nil _ _)) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons_cons, List.getLast_cons_cons]
  simp only [Deco.reading, hlast]
  rw [Deco.chain_cons dc _ re₁, Deco.chain_cons dc _ re₂]
  simp only [Deco.entry, hre₁, hre₂, hl₁, List.append_assoc]

/-! ### A replaced block read from a mark -/

/-- **A block away from the marks replaced by another is a replacement of the reading from a mark.** -/
theorem afterMark_replace (A B K K' : List Item) (m : ℕ) (hm : Sum.inr m ∈ A ++ B) (hK : Sum.inr m ∉ K)
    (hK' : Sum.inr m ∉ K') :
    ∃ A' B', afterMark (A ++ K ++ B) m = A' ++ K ++ B' ∧ afterMark (A ++ K' ++ B) m = A' ++ K' ++ B' := by
  by_cases hA : Sum.inr m ∈ A
  · set i := A.idxOf (Sum.inr m) with hi
    have hlt : i < A.length := List.idxOf_lt_length_iff.mpr hA
    have idx : ∀ X : List Item, (A ++ X ++ B).idxOf (Sum.inr m) = i := fun X => by
      rw [List.append_assoc]; exact List.idxOf_append_of_mem hA
    have read : ∀ X : List Item,
        afterMark (A ++ X ++ B) m = A.drop (i + 1) ++ X ++ (B ++ A.take (i + 1)) := fun X => by
      unfold afterMark
      rw [idx X, List.rotate_eq_drop_append_take (by simp; omega), List.append_assoc,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      simp only [List.append_assoc]
    exact ⟨_, _, read K, read K'⟩
  · have hB : Sum.inr m ∈ B := (List.mem_append.mp hm).resolve_left hA
    set j := B.idxOf (Sum.inr m) with hj
    have hlt : j < B.length := List.idxOf_lt_length_iff.mpr hB
    have read : ∀ X : List Item, Sum.inr m ∉ X →
        afterMark (A ++ X ++ B) m = (B.drop (j + 1) ++ A) ++ X ++ B.take (j + 1) := fun X hX => by
      have idx : (A ++ X ++ B).idxOf (Sum.inr m) = (A ++ X).length + j :=
        List.idxOf_append_of_notMem fun h => (List.mem_append.mp h).elim hA hX
      unfold afterMark
      rw [idx, List.rotate_eq_drop_append_take (by simp; omega),
        show (A ++ X).length + j + 1 = (A ++ X).length + (j + 1) by omega, List.drop_append, List.take_append]
      simp only [List.drop_eq_nil_of_le (show (A ++ X).length ≤ (A ++ X).length + (j + 1) by omega),
        List.nil_append, Nat.add_sub_cancel_left,
        List.take_of_length_le (show (A ++ X).length ≤ (A ++ X).length + (j + 1) by omega), List.append_assoc]
    exact ⟨_, _, read K hK, read K' hK'⟩

/-! ### The regions after the retirement -/

variable [DecidableEq D] {Kt : OpenKit}

end SymPlGH.Decision.Even.Open
