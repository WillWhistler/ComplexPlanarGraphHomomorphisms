module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintFold

/-!
# The steps of the coded trees in closed form

Lemma 15.24 (the two trees are printed in polynomial time).

Every step of a coded tree rewrites leaf tokens (even numbers) by their leaf index: `leafWrap F`
replaces the leaf token of index `i` by `F i` when it is given (`leafWrap_eq_flatten`, a map over
the tokens with their leaf indices). Replacing one leaf (`replLeafN_eq_leafWrap`), twisting the first
leaves (`twistFTN_eq_leafWrap`) and their composite, the step of a tree at one position
(`substFTN_fst`), are of this form. The position of a letter in a word of position types is the
index of its nonzero entry (`letterPosN_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-- Rewrite the leaf tokens from the leaf index `i` on. -/
def leafGo (F : ℕ → Option (List ℕ)) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, t :: l => if t % 2 = 0 then (F i).getD [t] ++ leafGo F (i + 1) l else t :: leafGo F i l

/-- **Rewrite the leaf tokens by their leaf index.** -/
def leafWrap (F : ℕ → Option (List ℕ)) (l : List ℕ) : List ℕ := leafGo F 0 l

/-- The number of leaf tokens of a word of numbers. -/
def countEven (l : List ℕ) : ℕ := l.countP fun t => t % 2 = 0

/-- The leaf index at every token, from the offset `i`. -/
def leafIdxFrom (i : ℕ) (l : List ℕ) : List ℕ :=
  (List.range l.length).map fun j => i + countEven (l.take j)

/-- The rewriting of one token with its leaf index. -/
def wrapTok (F : ℕ → Option (List ℕ)) (p : ℕ × ℕ) : List ℕ :=
  if p.1 % 2 = 0 then (F p.2).getD [p.1] else [p.1]

/-- The leaf indices of `t :: l` advance on even tokens. -/
theorem leafIdxFrom_cons (i t : ℕ) (l : List ℕ) :
    leafIdxFrom i (t :: l) = i :: leafIdxFrom (if t % 2 = 0 then i + 1 else i) l := by
  unfold leafIdxFrom
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ (by simp [countEven]) (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply, List.take_succ_cons, countEven]
  by_cases h : t % 2 = 0
  · simp [h]; omega
  · simp [h]

/-- The leaf rewriting is the flattened wrapped tokens. -/
theorem leafGo_eq_flatten (F : ℕ → Option (List ℕ)) :
    ∀ (i : ℕ) (l : List ℕ), leafGo F i l = ((l.zip (leafIdxFrom i l)).map (wrapTok F)).flatten
  | _, [] => rfl
  | i, t :: l => by
    rw [leafIdxFrom_cons, List.zip_cons_cons, List.map_cons, List.flatten_cons, leafGo]
    split_ifs with ht
    · rw [leafGo_eq_flatten F (i + 1) l]
      simp [wrapTok, ht]
    · rw [leafGo_eq_flatten F i l]
      simp [wrapTok, ht]

/-- **The rewriting is a map over the tokens with their leaf indices.** -/
theorem leafWrap_eq_flatten (F : ℕ → Option (List ℕ)) (l : List ℕ) :
    leafWrap F l = ((l.zip (leafIdxFrom 0 l)).map (wrapTok F)).flatten :=
  leafGo_eq_flatten F 0 l

/-- Leaf rewriting with no substitutions from `i` on leaves the list unchanged. -/
theorem leafGo_none (F : ℕ → Option (List ℕ)) :
    ∀ (i : ℕ) (l : List ℕ), (∀ j, i ≤ j → F j = none) → leafGo F i l = l
  | _, [], _ => rfl
  | i, t :: l, h => by
    rw [leafGo]
    split_ifs
    · rw [h i le_rfl, Option.getD_none, leafGo_none F (i + 1) l fun j hj => h j (by omega)]
      rfl
    · rw [leafGo_none F i l h]

/-- The single replacement at `p`. -/
def oneAt (p : ℕ) (S : List ℕ) : ℕ → Option (List ℕ) := fun i => if i = p then some S else none

/-- Replacing a leaf numerically is leaf rewriting with one substitution. -/
theorem replLeafN_eq_leafGo (p : ℕ) (S : List ℕ) :
    ∀ (i : ℕ) (l : List ℕ), i ≤ p → replLeafN (p - i) S l = leafGo (oneAt p S) i l
  | _, [], _ => rfl
  | i, t :: l, hi => by
    rw [replLeafN, leafGo]
    by_cases ht : t % 2 = 0
    · rw [ite_eq_left ht, ite_eq_left ht]
      by_cases hp : p - i = 0
      · have : i = p := by omega
        subst this
        rw [ite_eq_left hp, leafGo_none _ (i + 1) l fun j hj => by simp [oneAt]; omega]
        simp [oneAt]
      · rw [ite_eq_right hp, show p - i - 1 = p - (i + 1) by omega,
          replLeafN_eq_leafGo p S (i + 1) l (by omega)]
        simp [oneAt, show i ≠ p by omega]
    · rw [ite_eq_right ht, ite_eq_right ht, replLeafN_eq_leafGo p S i l hi]

/-- **Replacing one leaf token is a rewriting by leaf index.** -/
theorem replLeafN_eq_leafWrap (p : ℕ) (S l : List ℕ) : replLeafN p S l = leafWrap (oneAt p S) l := by
  have := replLeafN_eq_leafGo p S 0 l (Nat.zero_le p)
  rwa [Nat.sub_zero] at this

/-- The composite of a rewriting by pairs (a node token, then a leaf token) and a rewriting. -/
def pairThen (F G : ℕ → Option (List ℕ)) : ℕ → Option (List ℕ) := fun i =>
  match F i with
  | some [x, y] => some (x :: (G i).getD [y])
  | _ => G i

/-- Two leaf rewritings compose into one. -/
theorem leafGo_comp_pair (F G : ℕ → Option (List ℕ))
    (hF : ∀ i X, F i = some X → ∃ x y, X = [x, y] ∧ x % 2 = 1 ∧ y % 2 = 0) :
    ∀ (i : ℕ) (l : List ℕ), leafGo G i (leafGo F i l) = leafGo (pairThen F G) i l
  | _, [] => rfl
  | i, t :: l => by
    by_cases ht : t % 2 = 0
    · cases hFi : F i with
      | none =>
        simp only [leafGo, ht, ↓reduceIte, hFi, Option.getD_none, List.singleton_append, pairThen]
        rw [leafGo_comp_pair F G hF (i + 1) l]
      | some X =>
        obtain ⟨x, y, rfl, hx, hy⟩ := hF i X hFi
        simp only [leafGo, ht, ↓reduceIte, hFi, Option.getD_some, List.cons_append, List.nil_append,
          pairThen, show x % 2 ≠ 0 by omega, hy]
        rw [leafGo_comp_pair F G hF (i + 1) l]
    · simp only [leafGo, ht, ↓reduceIte]
      rw [leafGo_comp_pair F G hF i l]

/-- A substitution before a rewriting composes into one rewriting. -/
theorem leafGo_comp_before (p : ℕ) (S : List ℕ) (G : ℕ → Option (List ℕ)) (hG : ∀ j, p ≤ j → G j = none) :
    ∀ (i : ℕ) (l : List ℕ), i ≤ p →
      leafGo G i (leafGo (oneAt p S) i l) = leafGo (fun j => if j = p then some S else G j) i l
  | _, [], _ => rfl
  | i, t :: l, hi => by
    by_cases ht : t % 2 = 0
    · by_cases hip : i = p
      · subst hip
        simp only [leafGo, ht, ↓reduceIte, oneAt, Option.getD_some]
        rw [leafGo_none _ (i + 1) l (fun j hj => by simp only [oneAt]; rw [ite_eq_right (by omega)]),
          leafGo_none _ (i + 1) l (fun j hj => by
            rw [ite_eq_right (by omega)]; exact hG j (by omega)),
          leafGo_none G i (S ++ l) hG]
      · simp only [leafGo, ht, ↓reduceIte, oneAt, hip, Option.getD_none, List.singleton_append]
        rw [leafGo_comp_before p S G hG (i + 1) l (by omega)]
    · simp only [leafGo, ht, ↓reduceIte]
      rw [leafGo_comp_before p S G hG i l hi]

/-- The twist of the leaves `n, …, n + |os| - 1`. -/
def twistAt (tw : ℕ → ℕ) (ts : List ℕ) (n : ℕ) (os : List ℕ) : ℕ → Option (List ℕ) := fun i =>
  if n ≤ i ∧ i < n + os.length then some [2 * tw (os.getD (i - n) 0) + 1, 2 * ts.getD i 0] else none

/-- The numeric twist is a leaf wrapping. -/
theorem twistFTN_eq_leafWrap (tw : ℕ → ℕ) (ts : List ℕ) :
    ∀ (n : ℕ) (os l : List ℕ), twistFTN tw ts n os l = leafWrap (twistAt tw ts n os) l
  | n, [], l => by
    rw [twistFTN, leafWrap, leafGo_none _ 0 l (fun j _ => by simp [twistAt])]
  | n, o :: os, l => by
    rw [twistFTN, twistFTN_eq_leafWrap tw ts (n + 1) os, replLeafN_eq_leafWrap, leafWrap, leafWrap,
      leafGo_comp_pair _ _ (fun i X h => by
        simp only [oneAt] at h
        split_ifs at h
        cases h
        exact ⟨_, _, rfl, by omega, by omega⟩)]
    unfold leafWrap
    congr 1
    funext i
    simp only [pairThen, oneAt, twistAt]
    by_cases hi : i = n
    · subst hi
      simp
    · simp only [hi, ite_false, List.length_cons]
      by_cases h1 : n + 1 ≤ i ∧ i < n + 1 + os.length
      · rw [ite_eq_left h1, ite_eq_left (show n ≤ i ∧ i < n + (os.length + 1) by omega)]
        congr 4
        rw [show i - n = (i - (n + 1)) + 1 by omega]
        simp
      · rw [ite_eq_right h1, ite_eq_right (show ¬(n ≤ i ∧ i < n + (os.length + 1)) by omega)]

/-- **The step of a tree at one position in closed form.** -/
def substAt (tw : ℕ → ℕ) (p ν : ℕ) (N ts : List ℕ) : ℕ → Option (List ℕ) := fun i =>
  if i = p then some ((2 * ν + 1) :: N.map (2 * ·))
  else if i < p ∧ i < ts.length then some [2 * tw (ts.getD i 0) + 1, 2 * ts.getD i 0] else none

/-- The token part of the numeric substitution is a leaf wrapping. -/
theorem substFTN_fst (tw : ℕ → ℕ) (p ν : ℕ) (N : List ℕ) (A : List ℕ × List ℕ) :
    (substFTN tw p ν N A).1 = leafWrap (substAt tw p ν N A.2) A.1 := by
  unfold substFTN
  rw [twistFTN_eq_leafWrap, replLeafN_eq_leafWrap, leafWrap, leafWrap,
    leafGo_comp_before p _ _ (fun j hj => by simp [twistAt]; omega) 0 A.1 (Nat.zero_le p)]
  unfold leafWrap
  dsimp only
  congr 1
  funext i
  simp only [substAt, twistAt, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero, List.length_take]
  by_cases hi : i = p
  · simp [hi]
  · simp only [hi, ite_false]
    by_cases h : i < min p A.2.length
    · rw [ite_eq_left h, ite_eq_left (show i < p ∧ i < A.2.length by omega)]
      have h1 : i < A.2.length := by omega
      have h2 : i < p := by omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
      simp [h2]
    · rw [ite_eq_right h, ite_eq_right (show ¬(i < p ∧ i < A.2.length) by omega)]

/-! ## The position of a letter -/

/-- The indices of the nonzero entries of a word of position types. -/
def letterIdx (ts : List ℕ) : List ℕ :=
  ((ts.zipIdx).filter fun p => p.1 ≠ 0).map Prod.snd

/-- The numeric letter position is read from the indexed letter positions. -/
theorem letterPosN_eq_aux : ∀ (n : ℕ) (ts : List ℕ) (k : ℕ),
    letterPosN n ts + k = (((ts.zipIdx k).filter fun p => p.1 ≠ 0).map Prod.snd).getD n (ts.length + k)
  | _, [], k => by simp [letterPosN]
  | n, t :: ts, k => by
    have ih := letterPosN_eq_aux n ts (k + 1)
    by_cases ht : t = 0
    · simp only [letterPosN, ht, ite_true, List.zipIdx_cons, List.filter_cons, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.length_cons]
      rw [show ts.length + 1 + k = ts.length + (k + 1) by omega, ← ih]
      omega
    · cases n with
      | zero => simp [letterPosN, ht, List.zipIdx_cons]
      | succ n =>
        have ih' := letterPosN_eq_aux n ts (k + 1)
        simp only [letterPosN, ht, ite_false, List.zipIdx_cons, List.filter_cons, ne_eq,
          not_false_eq_true, decide_true, ite_true, List.map_cons, List.getD_cons_succ, List.length_cons]
        rw [show ts.length + 1 + k = ts.length + (k + 1) by omega, ← ih']
        omega

/-- **The position of a letter is the index of its nonzero entry** (the length when there is none). -/
theorem letterPosN_eq (n : ℕ) (ts : List ℕ) : letterPosN n ts = (letterIdx ts).getD n ts.length := by
  have := letterPosN_eq_aux n ts 0
  simpa [letterIdx] using this

end SymPlGH.Evaluation.Odd.Record
