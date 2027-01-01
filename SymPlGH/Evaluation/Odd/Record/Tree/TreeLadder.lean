module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeKeepTest

/-!
# The passed state of a tree step as a ladder of lines

Lemma 15.23 (the passed state `(c_l ⊗ I) u` of a step, read on the window), Lemma 13.19 (the passage
of `R` through a letter).

The state before a step is passed through the letters left of the window of the step (`passedState`): the line of `R`
at the left end of the chain of the positions is carried through the letters of `l` by their passages, and leaves on
the right of `l` as the line of the window. In codes the passage through a word is a product along its letters
(`wordCC`, `wordC_eq_wordCC`), and its contraction with the chain of the positions is a second chain along the same
positions, with two lines (`ladSeg`): at a letter of `l` the chain and the passage meet in the letter they share, at the
window letter the chain carries the letter code to the right end, elsewhere the passage line is carried unchanged
(`ladder_eq`).

* `passC`, `wordCC`, `wordC_eq_wordCC`.
* `ladSeg`, `ladSeg_passive`, `ladder_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Phase (sumCodes sumCodes_mul sumCodes_sum sumCodes_congr)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The passage through a word in codes -/

/-- **The passage of `R` through a letter at codes**: the entry `((y, γ'), (γ, z))` of the passage of the letter,
the line `γ` entering on the left and `γ'` leaving on the right, `z` the letter before the passage and `y` after it;
zero off range. -/
def passC (a : Fin R.letters) (y γ' γ z : ℕ) : L.K :=
  if h : y < R.letterDim a ∧ γ' < R.rdim ∧ γ < R.rdim ∧ z < R.letterDim a then
    R.passage a (⟨y, h.1⟩, ⟨γ', h.2.1⟩) (⟨γ, h.2.2.1⟩, ⟨z, h.2.2.2⟩)
  else 0

/-- **The passage of `R` through a word at codes**, from the line `γ` on the left to the line `γ'` on the right, at
the letter codes `ys` after the passage and `zs` before it. -/
def wordCC : List (Fin R.letters) → List ℕ → ℕ → ℕ → List ℕ → L.K
  | [], [], γ', γ, [] => if γ' = γ then 1 else 0
  | a :: l, y :: ys, γ', γ, z :: zs => ∑ t ∈ Finset.range R.rdim, R.passC a y t γ z * wordCC l ys γ' t zs
  | _, _, _, _, _ => 0

/-- **The passage through a word is its passage in codes.** -/
theorem wordC_eq_wordCC : ∀ (l : List (Fin R.letters)) (x x' : WordIdx R.letterDim l) (ρ r : R.Reg),
    wordC (fun a => (R.refPassage laws a).c) l (x, ρ) (r, x') =
      R.wordCC l (R.wordCodes l x) ρ.val r.val (R.wordCodes l x')
  | [], (), (), ρ, r => by
    simp only [wordC, wordCC, wordCodes, Matrix.of_apply, Fin.val_inj]
  | a :: l, (y, x), (z, x'), ρ, r => by
    simp only [wordC, wordCC, wordCodes, Matrix.of_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [wordC_eq_wordCC l x x' ρ t]
    congr 1
    simp only [passC, y.isLt, t.isLt, r.isLt, z.isLt, and_self, ↓reduceDIte]
    rfl

/-! ## The ladder -/

/-- **The ladder of a chain and a passage along positions**: the chain line `β` and the passage line `γ`, with the
letter `w` of the window carried; `k` letters of the passage remain, the window letter is ahead when `win`, and `ys`
are the letter codes after the passage of the remaining letters of the passage, then those of the letters right of
the window. At a letter of the passage the chain and the passage meet in their common letter; at the window letter
the chain carries its letter code in `w`; elsewhere the passage line is carried. -/
def ladSeg : List (Option (Fin R.letters)) → List ℕ → ℕ → Bool → ℕ → ℕ → Option ℕ → ℕ → ℕ → Option ℕ →
    List ℕ → L.K
  | [], [], _, _, β, γ, w, β', γ', w', [] => if β = β' ∧ γ = γ' ∧ w = w' then 1 else 0
  | none :: ts, c :: cs, k, win, β, γ, w, β', γ', w', ys =>
      ∑ σ ∈ Finset.range R.rdim, R.mulCode β c σ * ladSeg ts cs k win σ γ w β' γ' w' ys
  | some a :: ts, c :: cs, k + 1, win, β, γ, w, β', γ', w', y :: ys =>
      ∑ σ ∈ Finset.range R.rdim, ∑ z ∈ Finset.range (R.letterDim a), ∑ t ∈ Finset.range R.rdim,
        R.passCode laws a β z c σ * R.passC a y t γ z * ladSeg ts cs k win σ t w β' γ' w' ys
  | some a :: ts, c :: cs, 0, true, β, γ, w, β', γ', w', ys =>
      if w = none then
        ∑ σ ∈ Finset.range R.rdim, ∑ u ∈ Finset.range (R.letterDim a),
          R.passCode laws a β u c σ * ladSeg ts cs 0 false σ γ (some u) β' γ' w' ys
      else 0
  | some a :: ts, c :: cs, 0, false, β, γ, w, β', γ', w', y :: ys =>
      ∑ σ ∈ Finset.range R.rdim, R.passCode laws a β y c σ * ladSeg ts cs 0 false σ γ w β' γ' w' ys
  | _, _, _, _, _, _, _, _, _, _, _ => 0

/-- **Without passage and window ahead the window letter is carried unchanged.** -/
theorem ladSeg_passive : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (β γ : ℕ) (w : Option ℕ)
    (β' γ' : ℕ) (w' : Option ℕ) (ys : List ℕ),
    R.ladSeg laws ts cs 0 false β γ w β' γ' w' ys =
      (if w = w' then 1 else 0) * R.ladSeg laws ts cs 0 false β γ none β' γ' none ys
  | [], [], β, γ, w, β', γ', w', [] => by
    simp only [ladSeg]
    by_cases hw : w = w'
    · simp [hw]
    · simp [hw]
  | [], [], _, _, _, _, _, _, _ :: _ => by simp [ladSeg]
  | [], _ :: _, _, _, _, _, _, _, _ => by simp [ladSeg]
  | _ :: _, [], _, _, _, _, _, _, _ => by simp [ladSeg]
  | none :: ts, c :: cs, β, γ, w, β', γ', w', ys => by
    simp only [ladSeg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ladSeg_passive ts cs σ γ w β' γ' w' ys]
    ring
  | some a :: ts, c :: cs, β, γ, w, β', γ', w', [] => by simp [ladSeg]
  | some a :: ts, c :: cs, β, γ, w, β', γ', w', y :: ys => by
    simp only [ladSeg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ladSeg_passive ts cs σ γ w β' γ' w' ys]
    ring

/-- An empty slot adds no letter. -/
theorem nLetters_cons_none (ts : List (Option (Fin R.letters))) : R.nLetters (none :: ts) = R.nLetters ts := rfl

/-- A letter slot adds one letter. -/
theorem nLetters_cons_some (a : Fin R.letters) (ts : List (Option (Fin R.letters))) :
    R.nLetters (some a :: ts) = R.nLetters ts + 1 := rfl

/-- Filtering `some a :: ts` keeps `a`. -/
theorem filterMap_cons_some_id (a : Fin R.letters) (ts : List (Option (Fin R.letters))) :
    (some a :: ts).filterMap id = a :: ts.filterMap id := rfl

/-- **The ladder is the passage contracted with the chain** (Section 15): summing over the letter codes `zs` of the
passage before it, the passage through the letters `l` (the first letters of the positions) from the line `γ` to the
line `γ'`, times the chain from `β` to `β'` at `zs`, the window letter code `u` when `win`, and the remaining codes, is
the ladder from `(β, γ)` to `(β', γ')` carrying the window letter code. -/
theorem ladder_eq : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (l : List (Fin R.letters)) (win : Bool)
    (β γ β' γ' : ℕ) (ys rest : List ℕ) (u : ℕ),
    cs.length = ts.length → (ts.filterMap id).take l.length = l → ys.length = l.length →
    rest.length + l.length + (if win then 1 else 0) = R.nLetters ts →
    sumCodes (l.map R.letterDim) (fun zs => R.wordCC l ys γ' γ zs *
        R.chainSeg laws ts cs β β' (zs ++ ((if win then [u] else []) ++ rest))) =
      R.ladSeg laws ts cs l.length win β γ none β' γ' (if win then some u else none) (ys ++ rest)
  | [], [], l, win, β, γ, β', γ', ys, rest, u, _, hl, hys, hn => by
    have hl0 : l = [] := by simpa using hl.symm
    subst hl0
    have hys0 : ys = [] := List.length_eq_zero_iff.mp hys
    subst hys0
    have hw : win = false := by
      cases win
      · rfl
      · simp [nLetters] at hn
    subst hw
    have hr : rest = [] := List.length_eq_zero_iff.mp (by simpa [nLetters] using hn)
    subst hr
    simp only [List.map_nil, sumCodes, wordCC, chainSeg, List.append_nil, List.length_nil, ladSeg,
      Bool.false_eq_true, ↓reduceIte, and_true]
    by_cases h1 : γ = γ'
    · subst h1
      by_cases h2 : β = β' <;> simp [h2]
    · have h1' : γ' ≠ γ := Ne.symm h1
      simp [h1, h1']
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hc, _, _, _ => by simp at hc
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hc, _, _, _ => by simp at hc
  | none :: ts, c :: cs, l, win, β, γ, β', γ', ys, rest, u, hc, hl, hys, hn => by
    have hl' : (ts.filterMap id).take l.length = l := hl
    have hn' : rest.length + l.length + (if win then 1 else 0) = R.nLetters ts := by
      rw [← R.nLetters_cons_none]; exact hn
    simp only [chainSeg]
    simp only [Finset.mul_sum]
    rw [sumCodes_sum]
    simp only [ladSeg]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← ladder_eq ts cs l win σ γ β' γ' ys rest u (by simpa using hc) hl' hys hn', sumCodes_mul]
    refine sumCodes_congr _ _ _ fun zs _ _ => ?_
    ring
  | some a :: ts, c :: cs, a' :: l, win, β, γ, β', γ', y :: ys, rest, u, hc, hl, hys, hn => by
    rw [R.filterMap_cons_some_id, List.length_cons, List.take_succ_cons, List.cons.injEq] at hl
    obtain ⟨ha, hl'⟩ := hl
    subst a'
    have hys' : ys.length = l.length := by simpa using hys
    have hn' : rest.length + l.length + (if win then 1 else 0) = R.nLetters ts := by
      rw [R.nLetters_cons_some, List.length_cons] at hn
      omega
    have ih := fun σ t => ladder_eq ts cs l win σ t β' γ' ys rest u (by simpa using hc) hl' hys' hn'
    simp only [List.map_cons, sumCodes, List.length_cons, List.cons_append]
    simp only [wordCC, chainSeg, ladSeg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e1 : ∀ σ t, R.passCode laws a β z c σ * R.passC a y t γ z *
        R.ladSeg laws ts cs l.length win σ t none β' γ' (if win then some u else none) (ys ++ rest) =
        sumCodes (l.map R.letterDim) (fun zs => R.passCode laws a β z c σ * R.passC a y t γ z *
          (R.wordCC l ys γ' t zs * R.chainSeg laws ts cs σ β' (zs ++ ((if win then [u] else []) ++ rest)))) := by
      intro σ t
      rw [← ih σ t, sumCodes_mul]
    simp only [e1]
    simp only [← sumCodes_sum]
    refine sumCodes_congr _ _ _ fun zs _ _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  | some a :: ts, c :: cs, a' :: l, _, _, _, _, _, [], _, _, _, _, hys, _ => by simp at hys
  | some a :: ts, c :: cs, [], true, β, γ, β', γ', ys, rest, u, hc, _, hys, hn => by
    have hys0 : ys = [] := List.length_eq_zero_iff.mp hys
    subst hys0
    have hn' : rest.length + ([] : List (Fin R.letters)).length + (if false then 1 else 0) = R.nLetters ts := by
      rw [R.nLetters_cons_some] at hn
      simp at hn ⊢
      omega
    have ih := fun σ => ladder_eq ts cs [] false σ γ β' γ' [] rest u (by simpa using hc) (by simp) rfl hn'
    simp only [List.map_nil, sumCodes, wordCC, List.nil_append, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      at ih
    simp only [List.map_nil, sumCodes, wordCC, List.nil_append, ↓reduceIte, chainSeg, List.cons_append,
      List.length_nil, ladSeg]
    simp only [R.ladSeg_passive laws ts cs _ γ _ β' γ' (some u) rest]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (R.letterDim a)) u, ← ih σ]
    by_cases hu : u < R.letterDim a
    · rw [ite_eq_left (Finset.mem_range.mpr hu)]
      by_cases hg : γ' = γ <;> simp [hg]
    · rw [ite_eq_right fun h => hu (Finset.mem_range.mp h)]
      have h0 : R.passCode laws a β u c σ = 0 := by simp [passCode, hu]
      rw [h0]
      simp
  | some a :: ts, c :: cs, [], false, β, γ, β', γ', ys, rest, u, hc, _, hys, hn => by
    have hys0 : ys = [] := List.length_eq_zero_iff.mp hys
    subst hys0
    obtain ⟨y, rest', rfl⟩ : ∃ y rest', rest = y :: rest' := by
      cases rest with
      | nil =>
        rw [R.nLetters_cons_some] at hn
        simp at hn
      | cons y rest' => exact ⟨y, rest', rfl⟩
    have hn' : rest'.length + ([] : List (Fin R.letters)).length + (if false then 1 else 0) = R.nLetters ts := by
      rw [R.nLetters_cons_some] at hn
      simp only [List.length_cons, List.length_nil, Nat.add_zero, Bool.false_eq_true, ↓reduceIte] at hn ⊢
      omega
    have ih := fun σ => ladder_eq ts cs [] false σ γ β' γ' [] rest' u (by simpa using hc) (by simp) rfl hn'
    simp only [List.map_nil, sumCodes, wordCC, List.nil_append, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      at ih
    simp only [List.map_nil, sumCodes, wordCC, List.nil_append, Bool.false_eq_true, ↓reduceIte, chainSeg,
      List.length_nil, ladSeg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← ih σ]
    ring

/-! ## The ladder as leaf matrices -/

/-- **The bonds of the ladder**: the chain line, the passage line and the letter of the window. -/
abbrev LadBond : Type := R.Reg × R.Reg × Option (Fin R.choiceBound)

/-- The code of the letter of the window. -/
def wCode (w : Option (Fin R.choiceBound)) : Option ℕ := w.map Fin.val

/-- The window code is injective. -/
theorem wCode_inj {w w' : Option (Fin R.choiceBound)} (h : R.wCode w = R.wCode w') : w = w' := by
  cases w <;> cases w' <;> simp_all [wCode, Fin.val_inj]

/-- **The role of a letter position in the ladder**, `n` letters before it, `k` letters in the passage, the window
letter after them when `win`: `0` a letter of the passage, `1` the window letter, `2` another letter. -/
def roleOf (k : ℕ) (win : Bool) (n : ℕ) : ℕ := if n < k then 0 else if n = k ∧ win = true then 1 else 2

/-- The index of the letter code of a letter position among the codes of the letters of the passage and of the
letters right of the window (at the window letter, whose leaf matrix reads no letter code, the index after the
passage). -/
def ycodeIdx (k : ℕ) (win : Bool) (n : ℕ) : ℕ :=
  if n < k then n else if n = k ∧ win = true then n else n - (if win then 1 else 0)

/-- The role at `k + 1, n + 1` is the role at `k, n`. -/
theorem roleOf_succ_succ (k : ℕ) (win : Bool) (n : ℕ) : roleOf (k + 1) win (n + 1) = roleOf k win n := by
  unfold roleOf
  by_cases h1 : n < k
  · simp [h1]
  · by_cases h2 : n = k
    · simp [h2]
    · simp [h1, h2, show ¬ n + 1 < k + 1 by omega]

/-- The code index at `k + 1, n + 1` is one more than at `k, n`. -/
theorem ycodeIdx_succ_succ (k : ℕ) (win : Bool) (n : ℕ) : ycodeIdx (k + 1) win (n + 1) = ycodeIdx k win n + 1 := by
  unfold ycodeIdx
  by_cases h1 : n < k
  · simp [h1]
  · by_cases h2 : n = k
    · subst h2
      cases win <;> simp
    · cases win
      · simp [h1, h2, show ¬ n + 1 < k + 1 by omega]
      · simp [h1, h2, show ¬ n + 1 < k + 1 by omega]
        omega

/-- In the window, the role at `n + 1` is the right role at `n`. -/
theorem roleOf_window (n : ℕ) : roleOf 0 true (n + 1) = roleOf 0 false n := by
  simp [roleOf]

/-- In the window, the code index at `n + 1` is the right code index at `n`. -/
theorem ycodeIdx_window (n : ℕ) : ycodeIdx 0 true (n + 1) = ycodeIdx 0 false n := by
  simp [ycodeIdx]

/-- On the right, the role at `n + 1` is the role at `n`. -/
theorem roleOf_right (n : ℕ) : roleOf 0 false (n + 1) = roleOf 0 false n := by
  simp [roleOf]

/-- On the right, the code index at `n + 1` is one more than at `n`. -/
theorem ycodeIdx_right (n : ℕ) : ycodeIdx 0 false (n + 1) = ycodeIdx 0 false n + 1 := by
  simp [ycodeIdx]

/-- **The leaf matrix of the ladder** at a position of type `o` in role `role`, at the letter code `y` and the code
`c` of the position: the product of `R` at a multiplier position; at a letter of the passage the chain and the
passage meeting in their common letter; at the window letter the chain writing its letter code in the window bond;
at another letter the chain. -/
def ladLeaf (o : Option (Fin R.letters)) (role y c : ℕ) : Matrix R.LadBond R.LadBond L.K :=
  Matrix.of fun p p' => match o with
    | none => R.mulCode p.1.val c p'.1.val * (if p.2.1 = p'.2.1 ∧ p.2.2 = p'.2.2 then 1 else 0)
    | some a =>
      if role = 0 then
        (∑ z ∈ Finset.range (R.letterDim a),
          R.passCode laws a p.1.val z c p'.1.val * R.passC a y p'.2.1.val p.2.1.val z) *
          (if p.2.2 = p'.2.2 then 1 else 0)
      else if role = 1 then
        (if p.2.2 = none ∧ p.2.1 = p'.2.1 then 1 else 0) *
          (match p'.2.2 with
            | some u => R.passCode laws a p.1.val u.val c p'.1.val
            | none => 0)
      else R.passCode laws a p.1.val y c p'.1.val * (if p.2.1 = p'.2.1 ∧ p.2.2 = p'.2.2 then 1 else 0)

/-- Sums over the ladder bonds are sums over the three lines. -/
theorem sum_ladBond {M : Type} [AddCommMonoid M] (f : R.LadBond → M) :
    ∑ q, f q = ∑ σ : R.Reg, ∑ t : R.Reg, ∑ w : Option (Fin R.choiceBound), f (σ, t, w) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ => Fintype.sum_prod_type _

/-- **The ladder is the product of its leaf matrices** along the positions. -/
theorem ladSeg_eq_prodL : ∀ (ts : List (Option (Fin R.letters))) (cs : List ℕ) (k : ℕ) (win : Bool) (ys : List ℕ)
    (M : ℕ → ℕ → Matrix R.LadBond R.LadBond L.K) (p : ℕ) (b b' : R.LadBond),
    cs.length = ts.length → ys.length + (if win then 1 else 0) + k = R.nLetters ts + k →
    k + (if win then 1 else 0) ≤ R.nLetters ts →
    (∀ i < ts.length, ∀ c, M (p + i) c = R.ladLeaf laws (ts.getD i none)
      (roleOf k win (R.nLetters (ts.take i))) (ys.getD (ycodeIdx k win (R.nLetters (ts.take i))) 0) c) →
    R.ladSeg laws ts cs k win b.1.val b.2.1.val (R.wCode b.2.2) b'.1.val b'.2.1.val (R.wCode b'.2.2) ys =
      DTree.prodL M p cs b b'
  | [], [], k, win, ys, M, p, b, b', _, hy, hk, _ => by
    have hk0 : k = 0 := by simp [nLetters] at hk; omega
    have hw : win = false := by
      cases win
      · rfl
      · simp [nLetters] at hk
    subst hk0 hw
    have hys : ys = [] := List.length_eq_zero_iff.mp (by simpa [nLetters] using hy)
    subst hys
    obtain ⟨β, γ, w⟩ := b
    obtain ⟨β', γ', w'⟩ := b'
    simp only [ladSeg, DTree.prodL, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : β = β'
    · by_cases h2 : γ = γ'
      · by_cases h3 : w = w'
        · simp [h1, h2, h3]
        · have : R.wCode w ≠ R.wCode w' := fun h => h3 (R.wCode_inj h)
          simp [h3, this]
      · have : γ.val ≠ γ'.val := fun h => h2 (Fin.ext h)
        simp [h2, this]
    · have : β.val ≠ β'.val := fun h => h1 (Fin.ext h)
      simp [h1, this]
  | [], _ :: _, _, _, _, _, _, _, _, hc, _, _, _ => by simp at hc
  | _ :: _, [], _, _, _, _, _, _, _, hc, _, _, _ => by simp at hc
  | none :: ts, c :: cs, k, win, ys, M, p, b, b', hc, hy, hk, hM => by
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    rw [DTree.prodL, h0, Matrix.mul_apply, sum_ladBond]
    simp only [ladSeg, ladLeaf, Matrix.of_apply]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single b.2.1 (fun t _ ht => Finset.sum_eq_zero fun w _ => by simp [Ne.symm ht])
      (by simp)]
    rw [Finset.sum_eq_single b.2.2 (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one]
    rw [← ladSeg_eq_prodL ts cs k win ys M (p + 1) (σ, b.2.1, b.2.2) b' (by simpa using hc)
      (by rw [R.nLetters_cons_none] at hy; exact hy) (by rw [R.nLetters_cons_none] at hk; exact hk)
      fun i hi c' => by
        have := hM (i + 1) (by simp; omega) c'
        rw [show p + (i + 1) = p + 1 + i by omega] at this
        rw [this]
        simp [nLetters, List.take_succ_cons]]
  | some a :: ts, c :: cs, k + 1, win, ys, M, p, b, b', hc, hy, hk, hM => by
    rw [R.nLetters_cons_some] at hy hk
    obtain ⟨y, ys', rfl⟩ : ∃ y ys', ys = y :: ys' := by
      cases ys with
      | nil =>
        cases win
        · simp at hy
        · simp at hy hk
          omega
      | cons y ys' => exact ⟨y, ys', rfl⟩
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero, List.take_zero] at h0
    have hr0 : roleOf (k + 1) win (R.nLetters []) = 0 := by simp [roleOf, nLetters]
    have hy0 : ycodeIdx (k + 1) win (R.nLetters []) = 0 := by simp [ycodeIdx, nLetters]
    rw [hr0, hy0, List.getD_cons_zero] at h0
    rw [DTree.prodL, h0, Matrix.mul_apply, sum_ladBond]
    simp only [ladSeg, ladLeaf, Matrix.of_apply, ↓reduceIte]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single b.2.2 (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp only [↓reduceIte, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← ladSeg_eq_prodL ts cs k win ys' M (p + 1) (σ, t, b.2.2) b' (by simpa using hc)
      (by simp at hy ⊢; omega) (by omega)
      fun i hi c' => by
        have := hM (i + 1) (by simp; omega) c'
        rw [show p + (i + 1) = p + 1 + i by omega] at this
        rw [this, List.getD_cons_succ, List.take_succ_cons, R.nLetters_cons_some, roleOf_succ_succ,
          ycodeIdx_succ_succ, List.getD_cons_succ]]
  | some a :: ts, c :: cs, 0, true, ys, M, p, b, b', hc, hy, hk, hM => by
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero, List.take_zero] at h0
    have hr0 : roleOf 0 true (R.nLetters []) = 1 := by simp [roleOf, nLetters]
    rw [hr0] at h0
    rw [DTree.prodL, h0, Matrix.mul_apply, sum_ladBond]
    simp only [ladSeg, ladLeaf, Matrix.of_apply, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    by_cases hw0 : b.2.2 = none
    · have hwc : R.wCode b.2.2 = none := by rw [hw0]; rfl
      rw [ite_eq_left hwc, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single b.2.1 (fun t _ ht => Finset.sum_eq_zero fun w _ => by simp [Ne.symm ht])
        (by simp)]
      simp only [hw0, true_and, ↓reduceIte, one_mul]
      rw [Fintype.sum_option]
      simp only [zero_mul, zero_add]
      have hD : R.letterDim a ≤ R.choiceBound := (R.letterDim_lt_choiceBound a).le
      have ih : ∀ u : Fin R.choiceBound, DTree.prodL M (p + 1) cs (σ, b.2.1, some u) b' =
          R.ladSeg laws ts cs 0 false σ.val b.2.1.val (some u.val) b'.1.val b'.2.1.val (R.wCode b'.2.2) ys := by
        intro u
        rw [← ladSeg_eq_prodL ts cs 0 false ys M (p + 1) (σ, b.2.1, some u) b' (by simpa using hc)
          (by rw [R.nLetters_cons_some] at hy; simp at hy ⊢; omega) (by simp)
          fun i hi c' => by
            have := hM (i + 1) (by simp; omega) c'
            rw [show p + (i + 1) = p + 1 + i by omega] at this
            rw [this, List.getD_cons_succ, List.take_succ_cons, R.nLetters_cons_some, roleOf_window,
              ycodeIdx_window]]
        rfl
      simp only [ih]
      rw [Fin.sum_univ_eq_sum_range (fun u => R.passCode laws a b.1.val u c σ.val *
        R.ladSeg laws ts cs 0 false σ.val b.2.1.val (some u) b'.1.val b'.2.1.val (R.wCode b'.2.2) ys)]
      refine Finset.sum_subset (Finset.range_mono hD) fun u _ hnu => ?_
      have hlt : ¬ u < R.letterDim a := fun h => hnu (Finset.mem_range.mpr h)
      simp [passCode, hlt]
    · have hwc : R.wCode b.2.2 ≠ none := by
        intro h
        apply hw0
        cases hb : b.2.2 with
        | none => rfl
        | some u => rw [hb] at h; simp [wCode] at h
      rw [ite_eq_right hwc]
      symm
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun w _ => ?_
      simp [hw0]
  | some a :: ts, c :: cs, 0, false, ys, M, p, b, b', hc, hy, hk, hM => by
    obtain ⟨y, ys', rfl⟩ : ∃ y ys', ys = y :: ys' := by
      cases ys with
      | nil => rw [R.nLetters_cons_some] at hy; simp at hy
      | cons y ys' => exact ⟨y, ys', rfl⟩
    have h0 := hM 0 (by simp) c
    simp only [Nat.add_zero, List.getD_cons_zero, List.take_zero] at h0
    have hr0 : roleOf 0 false (R.nLetters []) = 2 := by simp [roleOf, nLetters]
    have hy0 : ycodeIdx 0 false (R.nLetters []) = 0 := by simp [ycodeIdx, nLetters]
    rw [hr0, hy0, List.getD_cons_zero] at h0
    rw [DTree.prodL, h0, Matrix.mul_apply, sum_ladBond]
    simp only [ladSeg, ladLeaf, Matrix.of_apply, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      ↓reduceIte]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single b.2.1 (fun t _ ht => Finset.sum_eq_zero fun w _ => by simp [Ne.symm ht])
      (by simp)]
    rw [Finset.sum_eq_single b.2.2 (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp only [and_self, ↓reduceIte, mul_one]
    rw [← ladSeg_eq_prodL ts cs 0 false ys' M (p + 1) (σ, b.2.1, b.2.2) b' (by simpa using hc)
      (by rw [R.nLetters_cons_some] at hy; simp at hy ⊢; omega) (by simp)
      fun i hi c' => by
        have := hM (i + 1) (by simp; omega) c'
        rw [show p + (i + 1) = p + 1 + i by omega] at this
        rw [this, List.getD_cons_succ, List.take_succ_cons, R.nLetters_cons_some, roleOf_right, ycodeIdx_right,
          List.getD_cons_succ]]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
