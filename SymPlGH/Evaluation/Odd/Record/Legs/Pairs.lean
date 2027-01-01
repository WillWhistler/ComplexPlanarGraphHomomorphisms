module

public import SymPlGH.Evaluation.Odd.Record.Legs.Datum
public import SymPlGH.Evaluation.Odd.Record.Expansion

/-!
# The leg expansion of the charge-typed letters into words of pairs

Lemmas 15.6 and 15.17 (inserting the normalised dual seed on the left is an actual isometry `V → V^v ⊗ V`, with its
genuine dual for `V^v`. Every physical leg is expanded by bounded words on `V` and `V^v`, by
the actual degree on each shore, the signed equal-coordinate coproducts and their adjoints, a charge-zero strand being
split into charges `1` and `-1`; by the signed equal-coordinate coproducts and their adjoints (Theorem 15.11) a charge
`r` is a word of `|r|` unit letters of one sign).

On a datum with the letters `l(s, d)` of an expansion table (`ExpansionTable`, typed by degrees), the pair of the
shore `s` is `V^v V = l(s, e) l(s, −e)` (`pairWord`), with `e = 1` on the shore `true` and `e = −1` on the shore
`false` (`pairDeg`, `pairDegV`): the letter `V` is `l(true, −1)` on the shore `true` and `l(false, 1)` on the shore
`false`. The letter `l(s, d)` is expanded by its degree into the word of `legCount d` pairs, `|d|` pairs for `d ≠ 0`
(`pairsExpansion`): a degree `d ≠ 0` is a word of `|d|` unit letters of its sign, and every unit letter goes to the
pair by the seed on the other letter of the pair, the seed `σ` on `l(s, 1)` and its conjugate `σ̄` on `l(s, −1)`
(`pairColour`, `pairFactorAt`): the dual seed inserted on the left of `V`, and its genuine dual on the right of `V^v`.
The degree `0` is copied onto the pair (the charge-zero split): the map `x ↦ e_x ⊗ e_x`.
The expansion is isometric for normalised seeds (`pairsExpansion_isometric`). A letter and its dual `l(s, −d)` are
expanded into the same word, the reversed dual word of the expansion of the letter (`pairsExpansion_word_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Record.Legs
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open scoped BigOperators

namespace Legs

variable {n : ℕ} {dim : Fin n → ℕ} {𝕜 : Type} [CommRing 𝕜] {q : ℕ}

/-- The word of `m` copies of the pair `b c`. -/
def pairs (b c : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | m + 1 => b :: c :: pairs b c m

/-- The map `x ↦ ⊗_i f(x)` into the word of `m` pairs, from a map `f` of the colour `x` into one pair. -/
def pairsMap (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) :
    ∀ m, Matrix (WordIdx dim (pairs b c m)) (Fin q) 𝕜
  | 0 => fun _ _ => 1
  | m + 1 => fun y x => f x y.1 y.2.1 * pairsMap b c f m y.2.2 x

/-- The Gram entries `∑_w conj (P w x) P w x'` of the map into the word of `m` pairs. -/
def pairsGram (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (conj : 𝕜 →+* 𝕜) (m : ℕ)
    (x x' : Fin q) : 𝕜 :=
  ∑ w, conj (pairsMap b c f m w x) * pairsMap b c f m w x'

theorem pairsGram_zero (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (conj : 𝕜 →+* 𝕜)
    (x x' : Fin q) : pairsGram b c f conj 0 x x' = 1 := by
  show ∑ _w : Unit, conj 1 * 1 = 1
  simp

theorem pairsGram_succ (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (conj : 𝕜 →+* 𝕜)
    (m : ℕ) (x x' : Fin q) :
    pairsGram b c f conj (m + 1) x x' =
      (∑ y, ∑ z, conj (f x y z) * f x' y z) * pairsGram b c f conj m x x' := by
  show ∑ y : Fin (dim b) × Fin (dim c) × WordIdx dim (pairs b c m),
      conj (f x y.1 y.2.1 * pairsMap b c f m y.2.2 x) * (f x' y.1 y.2.1 * pairsMap b c f m y.2.2 x') = _
  simp only [Fintype.sum_prod_type, map_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.sum_mul, pairsGram, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

theorem pairsGram_diag (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (conj : 𝕜 →+* 𝕜)
    (hf : ∀ x x', ∑ y, ∑ z, conj (f x y z) * f x' y z = if x = x' then 1 else 0) :
    ∀ m x, pairsGram b c f conj m x x = 1
  | 0, x => pairsGram_zero b c f conj x x
  | m + 1, x => by rw [pairsGram_succ, hf]; simp [pairsGram_diag b c f conj hf m x]

theorem pairsGram_succ_eq (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → 𝕜) (conj : 𝕜 →+* 𝕜)
    (hf : ∀ x x', ∑ y, ∑ z, conj (f x y z) * f x' y z = if x = x' then 1 else 0) (m : ℕ) (x x' : Fin q) :
    pairsGram b c f conj (m + 1) x x' = if x = x' then 1 else 0 := by
  rw [pairsGram_succ, hf]
  by_cases hx : x = x'
  · subst hx; simp [pairsGram_diag b c f conj hf m x]
  · simp [hx]

end Legs

namespace ExpansionTable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q}
  {Res : ResiduePalette Pr} {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed)

omit [NeZero N] in
/-- The number of pairs `V^v V` replacing a letter of degree `d`: the `|d|` unit letters of the sign of `d`, and one
pair for the degree `0`. -/
def legCount (d : Degree N) : ℕ := if d.toInt = 0 then 1 else d.toInt.natAbs

omit [NeZero N] in
theorem legCount_pos (d : Degree N) : 0 < legCount d := by
  unfold legCount
  split_ifs with h
  · exact Nat.one_pos
  · exact Int.natAbs_pos.mpr h

omit [NeZero N] in
/-- A letter and its dual are replaced by the same number of pairs. -/
theorem legCount_neg (d : Degree N) : legCount (-d) = legCount d := by
  unfold legCount
  simp only [Degree.toInt_neg, neg_eq_zero, Int.natAbs_neg]

omit [NeZero N] in
variable (N) in
/-- The degree `e` of the first letter `V^v = l(s, e)` of the pair of the shore `s`: `1` on the shore `true`, `−1` on
the shore `false`. -/
def pairDeg (s : Bool) : Degree N := cond s Degree.one Degree.negOne

omit [NeZero N] in
variable (N) in
/-- The degree `−e` of the second letter `V = l(s, −e)` of the pair of the shore `s`. -/
def pairDegV (s : Bool) : Degree N := cond s Degree.negOne Degree.one

omit [NeZero N] in
theorem neg_pairDeg (s : Bool) : -pairDeg N s = pairDegV N s := by
  cases s
  · exact Degree.neg_negOne_eq
  · exact Degree.neg_one_eq

omit [NeZero N] in
theorem neg_pairDegV (s : Bool) : -pairDegV N s = pairDeg N s := by
  rw [← neg_pairDeg, Degree.neg_neg]

/-- The word of `m` pairs `V^v V = l(s, e) l(s, −e)` of the shore `s`. -/
abbrev pairWord (s : Bool) (m : ℕ) : List (Fin R.letters) :=
  pairs (T.legLetter s (pairDeg N s)) (T.legLetter s (pairDegV N s)) m

theorem pairs_append {n : ℕ} (b c : Fin n) : ∀ m, pairs b c m ++ [b, c] = pairs b c (m + 1)
  | 0 => rfl
  | m + 1 => by
    show b :: c :: (pairs b c m ++ [b, c]) = b :: c :: pairs b c (m + 1)
    rw [pairs_append b c m]

/-- **A word of pairs is its own reversed dual word.** -/
theorem revDual_pairWord (s : Bool) : ∀ m, R.revDual (T.pairWord s m) = T.pairWord s m
  | 0 => rfl
  | m + 1 => by
    have hb : R.dual (T.legLetter s (pairDeg N s)) = T.legLetter s (pairDegV N s) := by
      rw [T.dualCharge, neg_pairDeg]
    have hc : R.dual (T.legLetter s (pairDegV N s)) = T.legLetter s (pairDeg N s) := by
      rw [T.dualCharge, neg_pairDegV]
    show R.revDual (T.legLetter s (pairDeg N s) :: T.legLetter s (pairDegV N s) :: T.pairWord s m) =
      T.pairWord s (m + 1)
    rw [RecordDatum.revDual_cons, RecordDatum.revDual_cons, revDual_pairWord s m, hb, hc, List.append_assoc]
    exact pairs_append _ _ m

theorem sum_colour {s : Bool} {u : Degree N} (g : Fin q → L.K) :
    ∑ y : Fin (R.letterDim (T.legLetter s u)), g (T.colour s u y) = ∑ x, g x :=
  Fintype.sum_equiv (finCongr (T.legDim s u)) _ _ fun _ => rfl

theorem conj_conj_of_embedding (hconj : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (z : L.K) : R.conj (R.conj z) = z := by
  apply L.complexEmbedding.injective
  rw [hconj, hconj, starRingEnd_self_apply]

omit [NeZero N] in
variable (R) in
/-- The map of the colour `x` into the colours `(p, r)` of `l(s, 1)` and `l(s, −1)` for a letter of degree `d`: the
seed `σ ⊗ e_x` (`d < 0`), the copy `e_x ⊗ e_x` (`d = 0`), the conjugate seed `e_x ⊗ σ̄` (`d > 0`). -/
def pairColour (d : Degree N) (σ : Fin q → L.K) (x p r : Fin q) : L.K :=
  if d.toInt < 0 then σ p * (if r = x then 1 else 0)
  else if d.toInt = 0 then (if p = x ∧ r = x then 1 else 0)
  else R.conj (σ r) * (if p = x then 1 else 0)

/-- A map of the colours `(p, r)` of `l(s, 1)` and `l(s, −1)` read in the order of the pair of the shore `s`: the
first letter of the pair is `l(s, 1)` on the shore `true` and `l(s, −1)` on the shore `false`. -/
def shoreOrder {K : Type} (s : Bool) (f : Fin q → Fin q → Fin q → K) (x p r : Fin q) : K :=
  cond s (f x p r) (f x r p)

omit [NeZero N] in
theorem pairColour_isometry
    (hconj : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z)) (d : Degree N)
    (σ : Fin q → L.K) (hσ : ∑ w, R.conj (σ w) * σ w = 1) (x x' : Fin q) :
    ∑ p, ∑ r, R.conj (pairColour R d σ x p r) * pairColour R d σ x' p r = if x = x' then 1 else 0 := by
  by_cases h : d.toInt < 0
  · have e : ∀ p r, R.conj (pairColour R d σ x p r) * pairColour R d σ x' p r =
        (R.conj (σ p) * σ p) * (if r = x then (if r = x' then (1 : L.K) else 0) else 0) := fun p r => by
      simp only [pairColour, h, ↓reduceIte, map_mul, apply_ite R.conj, map_one, map_zero]
      split_ifs <;> ring
    simp_rw [e, ← Finset.sum_mul_sum]
    simp only [hσ, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · by_cases h0 : d.toInt = 0
    · have e : ∀ p r, R.conj (pairColour R d σ x p r) * pairColour R d σ x' p r =
          (if p = x then (if p = x' then (1 : L.K) else 0) else 0) *
            (if r = x then (if r = x' then (1 : L.K) else 0) else 0) := fun p r => by
        simp only [pairColour, h0, ↓reduceIte, apply_ite R.conj, map_one, map_zero]
        split_ifs <;> simp_all
      simp_rw [e, ← Finset.sum_mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hx : x = x' <;> simp [hx]
    · have e : ∀ p r, R.conj (pairColour R d σ x p r) * pairColour R d σ x' p r =
          (if p = x then (if p = x' then (1 : L.K) else 0) else 0) * (R.conj (σ r) * σ r) := fun p r => by
        simp only [pairColour, h, h0, ↓reduceIte, map_mul, apply_ite R.conj, map_one, map_zero,
          conj_conj_of_embedding hconj]
        split_ifs <;> ring
      simp_rw [e, ← Finset.sum_mul_sum]
      simp only [hσ, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem shoreOrder_isometry (s : Bool) (f : Fin q → Fin q → Fin q → L.K)
    (hf : ∀ x x', ∑ p, ∑ r, R.conj (f x p r) * f x' p r = if x = x' then 1 else 0) (x x' : Fin q) :
    ∑ p, ∑ r, R.conj (shoreOrder s f x p r) * shoreOrder s f x' p r = if x = x' then 1 else 0 := by
  cases s
  · rw [← hf x x', Finset.sum_comm]
    rfl
  · exact hf x x'

/-- The map of the colour `x` into one pair `V^v V = l(s, e) l(s, −e)` for a letter of degree `d` (Lemma 15.17): the
dual seed on the left of the letter `V`, `v ↦ σ' ⊗ v` (an actual isometry `V → V^v ⊗ V`), its genuine dual on the
right of the letter `V^v`, `v ↦ v ⊗ σ̄'`, and the copy `e_x ⊗ e_x` for the degree `0`. On both
shores the seed `σ` sits on `l(s, 1)` and its conjugate
on `l(s, −1)` (`pairColour`, read in the order of the shore). -/
def pairFactorAt (d : Degree N) (σ : Fin q → L.K) (s : Bool) (x : Fin q)
    (y : Fin (R.letterDim (T.legLetter s (pairDeg N s)))) (z : Fin (R.letterDim (T.legLetter s (pairDegV N s)))) :
    L.K :=
  shoreOrder s (pairColour R d σ) x (T.colour s (pairDeg N s) y) (T.colour s (pairDegV N s) z)

theorem pairFactorAt_isometry
    (hconj : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z)) (d : Degree N)
    (σ : Fin q → L.K) (s : Bool) (hσ : ∑ w, R.conj (σ w) * σ w = 1) (x x' : Fin q) :
    ∑ y, ∑ z, R.conj (T.pairFactorAt d σ s x y z) * T.pairFactorAt d σ s x' y z =
      if x = x' then 1 else 0 := by
  rw [← shoreOrder_isometry s (pairColour R d σ) (fun x x' => pairColour_isometry hconj d σ hσ x x') x x']
  unfold pairFactorAt
  rw [T.sum_colour (fun p => ∑ z, R.conj (shoreOrder s (pairColour R d σ) x p (T.colour s (pairDegV N s) z)) *
    shoreOrder s (pairColour R d σ) x' p (T.colour s (pairDegV N s) z))]
  exact Finset.sum_congr rfl fun p _ => T.sum_colour (fun r => R.conj (shoreOrder s (pairColour R d σ) x p r) *
    shoreOrder s (pairColour R d σ) x' p r)

variable {T}

/-- **The expansion of the letters into words of pairs by their degrees** (Lemma 15.17): `pick a` is the shore and
the degree of the letter `a`, `σ` the seeds of the two shores; the letter `l(s, d)` goes to `legCount d` pairs
`V^v V = l(s, e) l(s, −e)` by `pairFactorAt`: the seed `σ_s` on `l(s, 1)` and the colour on `l(s, −1)` (`d < 0`),
the colour on `l(s, 1)` and the conjugate seed on `l(s, −1)` (`d > 0`), or the copy `e_x ⊗ e_x` (`d = 0`). -/
def pairsExpansion (T : ExpansionTable R Pr Res N embed) (pick : Fin R.letters → Bool × Degree N)
    (hpick : ∀ a, T.legLetter (pick a).1 (pick a).2 = a) (σ : Bool → Fin q → L.K) :
    R.LegExpansion where
  word a := T.pairWord (pick a).1 (legCount (pick a).2)
  iso a y x := pairsMap _ _ (T.pairFactorAt (pick a).2 (σ (pick a).1) (pick a).1) (legCount (pick a).2) y
    (Fin.cast ((congrArg R.letterDim (hpick a)).symm.trans (T.legDim _ _)) x)

end ExpansionTable

namespace ExpansionTable

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q}
  {Res : ResiduePalette Pr} {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
  (T : ExpansionTable R Pr Res N embed) (pick : Fin R.letters → Bool × Degree N)
  (hpick : ∀ a, T.legLetter (pick a).1 (pick a).2 = a) (σ : Bool → Fin q → L.K)

theorem pairsGram_pos {n : ℕ} {dim : Fin n → ℕ} (b c : Fin n) (f : Fin q → Fin (dim b) → Fin (dim c) → L.K)
    (conj : L.K →+* L.K) (hf : ∀ x x', ∑ y, ∑ z, conj (f x y z) * f x' y z = if x = x' then 1 else 0)
    {m : ℕ} (hm : 0 < m) (x x' : Fin q) : pairsGram b c f conj m x x' = if x = x' then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact pairsGram_succ_eq b c f conj hf m x x'

/-- **The expansion is isometric** for normalised seeds (Lemma 15.17: `ι^* ι = I`). -/
theorem pairsExpansion_isometric
    (hconj : ∀ z, L.complexEmbedding (R.conj z) = starRingEnd ℂ (L.complexEmbedding z))
    (hσ : ∀ s, ∑ w, R.conj (σ s w) * σ s w = 1) :
    (pairsExpansion T pick hpick σ).Isometric := by
  intro a
  ext x x'
  have h := pairsGram_pos _ _ _ R.conj (T.pairFactorAt_isometry hconj (pick a).2 (σ (pick a).1) (pick a).1
    (hσ _)) (legCount_pos (pick a).2)
    (Fin.cast ((congrArg R.letterDim (hpick a)).symm.trans (T.legDim _ _)) x)
    (Fin.cast ((congrArg R.letterDim (hpick a)).symm.trans (T.legDim _ _)) x')
  rw [Matrix.one_apply]
  simp only [Fin.cast_inj] at h
  rw [← h]
  rfl

/-- **A letter and its dual are expanded into the same word of pairs**, the reversed dual word of the expansion of
the letter, when `pick` carries the duality of the letters to the negation of the degrees. -/
theorem pairsExpansion_word_dual (hdual : ∀ a, pick (R.dual a) = ((pick a).1, -(pick a).2)) (a : Fin R.letters) :
    (pairsExpansion T pick hpick σ).word (R.dual a) = R.revDual ((pairsExpansion T pick hpick σ).word a) := by
  show T.pairWord (pick (R.dual a)).1 (legCount (pick (R.dual a)).2) =
    R.revDual (T.pairWord (pick a).1 (legCount (pick a).2))
  rw [hdual a]
  dsimp only
  rw [legCount_neg, T.revDual_pairWord]

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
