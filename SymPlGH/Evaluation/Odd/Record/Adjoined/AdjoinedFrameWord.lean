module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyFrame
public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPairs

/-!
# The frame with pairs adjoined as the slotwise product of a word (Lemma 15.17 and Section 13)

Lemma 15.17 and Section 13.

The frame of an opening `O` of a family `F` of COPY codes on two sorts with `n` pairs adjoined (`adjoinedSort F O n`)
is the slotwise product of the old word of `O` followed by the old word of `n` pairs:

* `pairSlotSorts n`: the sorts of `n` pairs of slots, `false` then `true` for each pair, built from the front;
  `pairSlotTupEquiv`: its tuples are the points of the pairs (`pairSlotTupEquiv_symm_fst`, `_snd`);
* `oldWord_adjoinedSort`: the old word of the adjoined frame is the old word of `O` followed by that of the pairs;
* `adjoinedTupEquiv_old`, `adjoinedTupEquiv_pair`: the old tuple and the points of the pairs of a tuple of the adjoined
  frame, as labelled points at its slots;
* `adjoinedWordEquiv`, `adjoinedWordEquiv_eq`: the tuples of the adjoined frame as the points of the appended word, the
  old tuple beside the tuple of the pairs;
* `frameMul_adjoined_eq`: the frame product of the adjoined frame is the slotwise product of the appended word, read
  on these points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd CopyFrame FrobCodeFamily
open SymPlGH.Evaluation.Odd.CodeFamilyTuples (tupAppendEquiv)

/-! ### Words of sorts -/

section Words

/-- The word of a sort assignment is the list of its values. -/
theorem sortWord_eq_ofFn {α : Type} : ∀ {N : ℕ} (s : Fin N → α), sortWord s = List.ofFn s
  | 0, _ => by simp [sortWord]
  | N + 1, s => by rw [sortWord, List.ofFn_succ, sortWord_eq_ofFn]

/-- The word of an appended sort assignment is the concatenation of the words. -/
theorem sortWord_append {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    sortWord (Fin.append a b) = sortWord a ++ sortWord b := by
  rw [sortWord_eq_ofFn, sortWord_eq_ofFn, sortWord_eq_ofFn, List.ofFn_fin_append]

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- The old word of an appended sort assignment is the concatenation of the old words. -/
theorem oldWord_append {m n : ℕ} (a : Fin m → σ) (b : Fin n → σ) :
    oldWord τ (Fin.append a b) = oldWord τ a ++ oldWord τ b := by
  have e : (fun i => (Sum.inl (Fin.append a b i) : σ ⊕ τ)) =
      Fin.append (fun i => (Sum.inl (a i) : σ ⊕ τ)) (fun i => Sum.inl (b i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  show sortWord (fun i => (Sum.inl (Fin.append a b i) : σ ⊕ τ)) = _
  rw [e, sortWord_append]

end Words

/-! ### The sorts of the pairs -/

/-- **The sorts of `n` pairs of slots**: a slot of sort `false`, then one of sort `true`, for each pair, the pairs from
the front. -/
def pairSlotSorts : (n : ℕ) → Fin (2 * n) → Bool
  | 0 => Fin.elim0
  | n + 1 => Fin.cons false (Fin.cons true (pairSlotSorts n))

section PairWords

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- Appending the two sorts of one pair to the old word of `n` pair slots gives the old word of `n + 1` pair slots. -/
theorem oldWord_pairSlotSorts_snoc : ∀ n : ℕ,
    oldWord τ (pairSlotSorts n) ++ [Sum.inl false, Sum.inl true] = oldWord τ (pairSlotSorts (n + 1))
  | 0 => rfl
  | n + 1 => by
    show (Sum.inl false :: Sum.inl true :: oldWord τ (pairSlotSorts n)) ++ [Sum.inl false, Sum.inl true] =
      Sum.inl false :: Sum.inl true :: oldWord τ (pairSlotSorts (n + 1))
    rw [List.cons_append, List.cons_append, oldWord_pairSlotSorts_snoc n]

/-- **The old word of the frame with `n` pairs adjoined** is the old word of the opening followed by the old word of
the pairs. -/
theorem oldWord_adjoinedSort (F : CodeFamily Bool) (O : OuterOpening F) : ∀ n : ℕ,
    oldWord τ (adjoinedSort F O n) = oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)
  | 0 => (List.append_nil _).symm
  | n + 1 => by
    rw [adjoinedSort_succ, oldWord_append, oldWord_adjoinedSort F O n, List.append_assoc]
    exact congrArg (oldWord τ O.sort ++ ·) (oldWord_pairSlotSorts_snoc n)

end PairWords

/-! ### The coordinates of the adjoined frame -/

section Coordinates

variable (F : CodeFamily Bool)

/-- **The tuples of `n` pairs of slots are the points of the pairs.** -/
def pairSlotTupEquiv : (n : ℕ) → F.Tup (pairSlotSorts n) ≃ (Fin n → F.X false × F.X true)
  | 0 => ⟨fun _ j => j.elim0, fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i,
      fun _ => funext fun j => j.elim0⟩
  | n + 1 =>
    { toFun := fun x => Fin.cons (x 0, x 1) (pairSlotTupEquiv n fun i => x i.succ.succ)
      invFun := fun f => Fin.cons (f 0).1 (Fin.cons (f 0).2 ((pairSlotTupEquiv n).symm fun j => f j.succ))
      left_inv := fun x => by
        funext i
        refine Fin.cases rfl (fun i => Fin.cases rfl (fun k => ?_) i) i
        exact congrFun ((pairSlotTupEquiv n).symm_apply_apply fun i => x i.succ.succ) k
      right_inv := fun f => by
        funext j
        refine Fin.cases rfl (fun j => ?_) j
        exact congrFun ((pairSlotTupEquiv n).apply_symm_apply fun j => f j.succ) j }

/-- The point of the slot of sort `false` of a pair, among the tuples of the pairs. -/
theorem pairSlotTupEquiv_symm_fst : ∀ (n : ℕ) (f : Fin n → F.X false × F.X true) (j : Fin n) (k : Fin (2 * n)),
    (k : ℕ) = 2 * j → (⟨pairSlotSorts n k, (pairSlotTupEquiv F n).symm f k⟩ : Σ c, F.X c) = ⟨false, (f j).1⟩
  | 0, _, j, _, _ => j.elim0
  | n + 1, f, j, k, hk => by
    refine Fin.cases (fun hk => ?_) (fun j' hk => ?_) j hk
    · exact (congrArg (fun m => (⟨pairSlotSorts (n + 1) m, (pairSlotTupEquiv F (n + 1)).symm f m⟩ : Σ c, F.X c))
        (Fin.ext (by simpa using hk) : k = ⟨0, Nat.succ_pos _⟩)).trans rfl
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin (2 * n), k = k'.succ.succ :=
        ⟨⟨k - 2, by have := k.isLt; simp only [Fin.val_succ] at hk; omega⟩,
          Fin.ext (by simp only [Fin.val_succ] at hk ⊢; omega)⟩
      exact pairSlotTupEquiv_symm_fst n (fun i => f i.succ) j' k'
        (by simp only [Fin.val_succ] at hk; omega)

/-- The point of the slot of sort `true` of a pair, among the tuples of the pairs. -/
theorem pairSlotTupEquiv_symm_snd : ∀ (n : ℕ) (f : Fin n → F.X false × F.X true) (j : Fin n) (k : Fin (2 * n)),
    (k : ℕ) = 2 * j + 1 → (⟨pairSlotSorts n k, (pairSlotTupEquiv F n).symm f k⟩ : Σ c, F.X c) = ⟨true, (f j).2⟩
  | 0, _, j, _, _ => j.elim0
  | n + 1, f, j, k, hk => by
    refine Fin.cases (fun hk => ?_) (fun j' hk => ?_) j hk
    · exact (congrArg (fun m => (⟨pairSlotSorts (n + 1) m, (pairSlotTupEquiv F (n + 1)).symm f m⟩ : Σ c, F.X c))
        (Fin.ext (by simpa using hk) : k = ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)).trans rfl
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin (2 * n), k = k'.succ.succ :=
        ⟨⟨k - 2, by have := k.isLt; simp only [Fin.val_succ] at hk; omega⟩,
          Fin.ext (by simp only [Fin.val_succ] at hk ⊢; omega)⟩
      exact pairSlotTupEquiv_symm_snd n (fun i => f i.succ) j' k'
        (by simp only [Fin.val_succ] at hk; omega)

variable (O : OuterOpening F)

/-- A dependent pair whose second entry is cast along an equality of indices equals the pair before the cast. -/
theorem sigma_mk_cast {β : Bool → Type} {a b : Bool} (h : a = b) (x : β a) :
    (⟨b, cast (congrArg β h) x⟩ : Σ c, β c) = ⟨a, x⟩ := by
  subst h
  rfl

/-- **The old tuple of a tuple of the adjoined frame** is its restriction to the old slots, as labelled points. -/
theorem adjoinedTupEquiv_old : ∀ (n : ℕ) (z : F.Tup (adjoinedSort F O n)) (i : Fin (O.n + 2)),
    (⟨O.sort i, (adjoinedTupEquiv F O n z).1 i⟩ : Σ c, F.X c) =
      ⟨adjoinedSort F O n ⟨i, by omega⟩, z ⟨i, by omega⟩⟩
  | 0, _, _ => rfl
  | n + 1, z, i =>
    (adjoinedTupEquiv_old n ((tupAppendEquiv F (adjoinedSort F O n) ![false, true]) z).1 i).trans
      (sigma_mk_cast (Fin.append_left (adjoinedSort F O n) ![false, true] ⟨i, by omega⟩) _)

/-- **The points of the pairs of a tuple of the adjoined frame** are its labels at the slots of the pairs. -/
theorem adjoinedTupEquiv_pair : ∀ (n : ℕ) (z : F.Tup (adjoinedSort F O n)) (j : Fin n),
    (⟨false, ((adjoinedTupEquiv F O n z).2 j).1⟩ : Σ c, F.X c) =
        ⟨adjoinedSort F O n ⟨O.n + 2 + 2 * j, by omega⟩, z ⟨O.n + 2 + 2 * j, by omega⟩⟩ ∧
      (⟨true, ((adjoinedTupEquiv F O n z).2 j).2⟩ : Σ c, F.X c) =
        ⟨adjoinedSort F O n ⟨O.n + 2 + 2 * j + 1, by omega⟩, z ⟨O.n + 2 + 2 * j + 1, by omega⟩⟩
  | 0, _, j => j.elim0
  | n + 1, z, j => by
    have hz : (adjoinedTupEquiv F O (n + 1) z).2 = Fin.snoc (α := fun _ => F.X false × F.X true)
        (adjoinedTupEquiv F O n ((tupAppendEquiv F (adjoinedSort F O n) ![false, true]) z).1).2
        (pairTupEquiv' F ((tupAppendEquiv F (adjoinedSort F O n) ![false, true]) z).2) := rfl
    obtain ⟨j', rfl⟩ | rfl := j.eq_castSucc_or_eq_last
    · rw [hz, Fin.snoc_castSucc]
      obtain ⟨h1, h2⟩ := adjoinedTupEquiv_pair n ((tupAppendEquiv F (adjoinedSort F O n) ![false, true]) z).1 j'
      exact ⟨h1.trans (sigma_mk_cast (Fin.append_left (adjoinedSort F O n) ![false, true] _) _),
        h2.trans (sigma_mk_cast (Fin.append_left (adjoinedSort F O n) ![false, true] _) _)⟩
    · rw [hz, Fin.snoc_last]
      refine ⟨(sigma_mk_cast (Fin.append_right (adjoinedSort F O n) ![false, true] 0) _).trans ?_,
        (sigma_mk_cast (Fin.append_right (adjoinedSort F O n) ![false, true] 1) _).trans ?_⟩
      · exact congrArg (fun k => (⟨adjoinedSort F O (n + 1) k, z k⟩ : Σ c, F.X c))
          (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_last, Fin.val_zero]; omega))
      · exact congrArg (fun k => (⟨adjoinedSort F O (n + 1) k, z k⟩ : Σ c, F.X c))
          (Fin.ext (by simp only [Fin.val_natAdd, Fin.val_last, Fin.val_one]; omega))

end Coordinates

/-! ### The entries of the points of words -/

section Entries

/-- At a position in the first part, the entry of a point of a concatenated word is the entry of its first component.
-/
theorem entry_wordAppend_symm_left {ρ : Type} (X : ρ → Type) : ∀ (u w : List ρ) (a : wordOf X u)
    (b : wordOf X w) (i : ℕ) (hi : i < u.length),
    entry X (u ++ w) ((wordAppend X u w).symm (a, b)) ⟨i, by simp only [List.length_append]; omega⟩ =
      entry X u a ⟨i, hi⟩
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, _, _, 0, _ => rfl
  | _ :: u, w, a, b, i + 1, hi =>
    entry_wordAppend_symm_left X u w a.2 b i (by simp only [List.length_cons] at hi; omega)

/-- At a position `i + |u|` in the second part, the entry of a point of a concatenated word `u ++ w` is the `i`-th
entry of its second component. -/
theorem entry_wordAppend_symm_right {ρ : Type} (X : ρ → Type) : ∀ (u w : List ρ) (a : wordOf X u)
    (b : wordOf X w) (i : ℕ) (hi : i < w.length),
    entry X (u ++ w) ((wordAppend X u w).symm (a, b)) ⟨i + u.length, by simp only [List.length_append]; omega⟩ =
      entry X w b ⟨i, hi⟩
  | [], _, _, _, _, _ => rfl
  | _ :: u, w, a, b, i, hi => entry_wordAppend_symm_right X u w a.2 b i hi

end Entries

/-! ### The tuples of the adjoined frame as the points of a word -/

section Points

variable {τ : Type} [Fintype τ] [DecidableEq τ] (F : CodeFamily Bool) (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)

/-- The labelled points of the old codes, as labelled points of the family of both. -/
def inlSigma (p : Σ c, F.X c) : Σ x, ((F.toFrob.sum G M).code x).H := ⟨Sum.inl p.1, p.2⟩

/-- The `i`-th entry of the point of the old word attached to a tuple is the `i`-th entry of the tuple, included in
the sum of codes. -/
theorem entry_tupWord : ∀ {N : ℕ} (s : Fin N → Bool) (x : F.Tup s) (i : ℕ) (hi : i < N),
    entry (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ s) ((tupWord F G M s).symm x)
        ⟨i, by rw [sortWord_length]; exact hi⟩ = inlSigma F G M ⟨s ⟨i, hi⟩, x ⟨i, hi⟩⟩
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _ => rfl
  | _ + 1, s, x, i + 1, hi => entry_tupWord (fun j => s j.succ) (Fin.tail x) i (by omega)

/-- **The tuples of the frame with `n` pairs adjoined as the points of the old word of the opening followed by that of
the pairs.** -/
def adjoinedWordEquiv (n : ℕ) :
    F.Tup (adjoinedSort F O n) ≃ (F.toFrob.sum G M).word (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)) :=
  (tupWord F G M (adjoinedSort F O n)).symm.trans
    (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O n)))

/-- **The point of a tuple of the adjoined frame**: its old tuple beside the tuple of its pairs. -/
theorem adjoinedWordEquiv_eq (n : ℕ) (z : F.Tup (adjoinedSort F O n)) :
    adjoinedWordEquiv F G M O n z =
      (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (oldWord τ (pairSlotSorts n))).symm
        ((tupWord F G M O.sort).symm (adjoinedTupEquiv F O n z).1,
          (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm (adjoinedTupEquiv F O n z).2)) := by
  apply entry_injective (fun y => ((F.toFrob.sum G M).code y).H)
  funext p
  obtain ⟨i, hi⟩ := p
  have hu : (oldWord τ O.sort).length = O.n + 2 := sortWord_length _
  have hpw : (oldWord τ (pairSlotSorts n)).length = 2 * n := sortWord_length _
  have hlen : i < O.n + 2 * n + 2 := by simp only [List.length_append, hu, hpw] at hi; omega
  refine (entry_cast (fun y => ((F.toFrob.sum G M).code y).H) (oldWord_adjoinedSort F O n)
    ((tupWord F G M (adjoinedSort F O n)).symm z) ⟨i, hi⟩).trans ((entry_tupWord F G M _ z i hlen).trans ?_)
  by_cases h : i < O.n + 2
  · refine Eq.trans ?_ (entry_wordAppend_symm_left _ _ _ _ _ i (by omega)).symm
    refine Eq.trans ?_ (entry_tupWord F G M O.sort _ i h).symm
    exact congrArg (inlSigma F G M) (adjoinedTupEquiv_old F O n z ⟨i, h⟩).symm
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + (O.n + 2) := ⟨i - (O.n + 2), by omega⟩
    have hk : k < 2 * n := by omega
    have hidx : (⟨k + (O.n + 2), hi⟩ : Fin (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)).length) =
        ⟨k + (oldWord τ O.sort).length, by simp only [List.length_append]; omega⟩ :=
      Fin.ext (show k + (O.n + 2) = k + (oldWord τ O.sort).length by rw [hu])
    rw [hidx, entry_wordAppend_symm_right _ _ _ _ _ k (by omega), entry_tupWord F G M (pairSlotSorts n) _ k hk]
    obtain ⟨j, hj | hj⟩ : ∃ j : Fin n, k = 2 * j ∨ k = 2 * j + 1 := ⟨⟨k / 2, by omega⟩, by simp; omega⟩
    · refine Eq.trans ?_ (congrArg (inlSigma F G M) (pairSlotTupEquiv_symm_fst F n _ j ⟨k, hk⟩ hj).symm)
      refine Eq.trans ?_ (congrArg (inlSigma F G M) (adjoinedTupEquiv_pair F O n z j).1.symm)
      exact congrArg (fun m => inlSigma F G M ⟨adjoinedSort F O n m, z m⟩) (Fin.ext (by simp only; omega))
    · refine Eq.trans ?_ (congrArg (inlSigma F G M) (pairSlotTupEquiv_symm_snd F n _ j ⟨k, hk⟩ hj).symm)
      refine Eq.trans ?_ (congrArg (inlSigma F G M) (adjoinedTupEquiv_pair F O n z j).2.symm)
      exact congrArg (fun m => inlSigma F G M ⟨adjoinedSort F O n m, z m⟩) (Fin.ext (by simp only; omega))

/-- The matrix of the word multiplication is invariant under recasting all its points along an equality of words. -/
theorem mat_wordMul_cast {l l' : List (Bool ⊕ τ)} (h : l = l') (a b c : (F.toFrob.sum G M).word l) :
    mat ((F.toFrob.sum G M).wordMul l) a (apt F G M l l b c) =
      mat ((F.toFrob.sum G M).wordMul l') (Equiv.cast (congrArg (F.toFrob.sum G M).word h) a)
        (apt F G M l' l' (Equiv.cast (congrArg (F.toFrob.sum G M).word h) b)
          (Equiv.cast (congrArg (F.toFrob.sum G M).word h) c)) := by
  subst h
  rfl

/-- **The frame product of the frame with `n` pairs adjoined is the slotwise product of the old word of the opening
followed by that of the pairs** (Section 13), read on the points of the tuples. -/
theorem frameMul_adjoined_eq (n : ℕ) (z x y : F.Tup (adjoinedSort F O n)) :
    F.frameMul (adjoinedSort F O n) z (x, y) =
      mat ((F.toFrob.sum G M).wordMul (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)))
        (adjoinedWordEquiv F G M O n z)
        (apt F G M _ _ (adjoinedWordEquiv F G M O n x) (adjoinedWordEquiv F G M O n y)) := by
  rw [← mat_wordMul F G M (adjoinedSort F O n) z x y]
  exact mat_wordMul_cast F G M (oldWord_adjoinedSort F O n) _ _ _

end Points

end SymPlGH.Evaluation.Odd.Codes
