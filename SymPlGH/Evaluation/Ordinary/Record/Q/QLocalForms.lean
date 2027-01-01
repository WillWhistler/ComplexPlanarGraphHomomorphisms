module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QSysPrint

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bit parts in local phase form from local tables

See Lemma 17.27.

A local table (`QLocal`) describes the bit part of an atom (`QLocalForm`): at the twist `τ` its entry at the bits of
the output and input words is zero off the local rows, and on them the fourth-root phase of the local exponent plus
`τ` times twice the attachment term plus the fixed exponent. When the bit part of every atom has the form of the table
of its code:

* the bit tables of the atoms read from the tables of their codes (`qBitTableOf`) and the local phase forms
  (`qLocalPhaseOf`) satisfy the hypotheses `hrows`, `hatt`, `hphase` and `htab` of `qValueL_of_skel`
  (`qLocalPhaseOf_rows`, `qLocalPhaseOf_att`, `qLocalPhaseOf_phase`, `qLocalAgrees_of`);
* the reflected bit part, transposed with conjugate coefficients, has the form of the reflected table
  (`reflectLocal`, `QLocalForm.reflect`): the coefficients of the input and output bits are exchanged, the constant,
  the linear coefficients and the fixed exponent are negated, and the pairs are renumbered.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

/-! ## Local tables as forms on bits -/

/-- The local rows of a table hold at a list of bits. -/
def LocalRowsOK (t : QLocal) (y : List (ZMod 2)) : Prop := ∀ r ∈ t.1, listDot r.1 y = boolToF2 r.2

/-- The local exponent of a table at a list of bits. -/
def localExp (t : QLocal) (y : List (ZMod 2)) : ZMod 4 :=
  polyVal ((t.2.2.1.val : ℕ) : ZMod 4) t.2.2.2.1 t.2.2.2.2.1 y

/-- The attachment term of a table at a list of bits. -/
def localAtt (t : QLocal) (y : List (ZMod 2)) : ZMod 2 := listDot t.2.1 y

/-- The fixed exponent of a table. -/
def localKappa (t : QLocal) : ZMod 4 := ((t.2.2.2.2.2.val : ℕ) : ZMod 4)

section Form

variable {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  {K : Type} [CommRing K] (ι : K)

open Classical in
/-- **A bit part in the local phase form of a table** (Lemma 17.27, Clifford summands): at the twist `τ` its entry at
the bits of the output and input words is zero off the local rows, and on them the fourth-root phase of the local
exponent plus `τ` times twice the attachment term plus the fixed exponent. -/
def QLocalForm {u v : List (Fin n)} (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K) (t : QLocal) : Prop :=
  ∀ τ o i, B τ o i = if LocalRowsOK t (bitWordList nb bx v o ++ bitWordList nb bx u i) then
    fourthPhase ι (localExp t (bitWordList nb bx v o ++ bitWordList nb bx u i) + (τ.val : ZMod 4) *
      (evenLift (localAtt t (bitWordList nb bx v o ++ bitWordList nb bx u i)) + localKappa t)) else 0

variable {A : Type} {inp out : A → List (Fin n)} {Oc : Type} (tab : Oc → QLocal) (ocOf : A → Oc)

/-- **The bit tables of the atoms read from the local tables of their codes.** -/
def qBitTableOf : QBitTable A where
  rowsT a := (tab (ocOf a)).1
  attT a := (tab (ocOf a)).2.1
  const a := (((tab (ocOf a)).2.2.1.val : ℕ) : ZMod 4)
  lin a := (tab (ocOf a)).2.2.2.1
  quad a := (tab (ocOf a)).2.2.2.2.1

variable {nb bx ι tab ocOf}

/-- **The local phase forms of bit parts having the forms of the tables of their codes.** -/
def qLocalPhaseOf (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (hB : ∀ a, QLocalForm nb bx ι (Bt a) (tab (ocOf a))) : QLocalPhase ι Bt where
  rows a o i := LocalRowsOK (tab (ocOf a)) (localBits nb bx a o i)
  phase a o i := localExp (tab (ocOf a)) (localBits nb bx a o i)
  att a o i := localAtt (tab (ocOf a)) (localBits nb bx a o i)
  κ a := localKappa (tab (ocOf a))
  form a τ o i := by
    rw [hB a τ o i]
    unfold localBits
    congr 1

variable (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
  (hB : ∀ a, QLocalForm nb bx ι (Bt a) (tab (ocOf a)))

/-- The rows of the local phase forms are the rows of the bit tables (the hypothesis `hrows`). -/
theorem qLocalPhaseOf_rows (a : A) (o : WordIdx μ (out a)) (i : WordIdx μ (inp a)) :
    (qLocalPhaseOf Bt hB).rows a o i ↔
      ∀ r ∈ (qBitTableOf tab ocOf).rowsT a, listDot r.1 (localBits nb bx a o i) = boolToF2 r.2 := Iff.rfl

/-- The attachment terms of the local phase forms are those of the bit tables (the hypothesis `hatt`). -/
theorem qLocalPhaseOf_att (a : A) (o : WordIdx μ (out a)) (i : WordIdx μ (inp a)) :
    (qLocalPhaseOf Bt hB).att a o i = listDot ((qBitTableOf tab ocOf).attT a) (localBits nb bx a o i) := rfl

/-- The exponents of the local phase forms are those of the bit tables (the hypothesis `hphase`). -/
theorem qLocalPhaseOf_phase (a : A) (o : WordIdx μ (out a)) (i : WordIdx μ (inp a)) :
    (qLocalPhaseOf Bt hB).phase a o i = polyVal ((qBitTableOf tab ocOf).const a) ((qBitTableOf tab ocOf).lin a)
      ((qBitTableOf tab ocOf).quad a) (localBits nb bx a o i) := rfl

/-- **The local tables read at the codes are the bit tables with the fixed exponents of the local phase forms** (the
hypothesis `htab`). -/
theorem qLocalAgrees_of : QLocalAgrees tab ocOf (qBitTableOf tab ocOf) (qLocalPhaseOf Bt hB).κ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Form

/-! ## Lists of coefficients -/

section Lists

/-- The dot product is additive over concatenation. -/
theorem listDot_append : ∀ (r₁ r₂ : List Bool) (y₁ y₂ : List (ZMod 2)), r₁.length = y₁.length →
    listDot (r₁ ++ r₂) (y₁ ++ y₂) = listDot r₁ y₁ + listDot r₂ y₂
  | [], _, [], _, _ => by simp [listDot]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | c :: r₁, r₂, y :: y₁, y₂, h => by
    simp only [List.cons_append, listDot]
    rw [listDot_append r₁ r₂ y₁ y₂ (by simpa using h), add_assoc]

/-- Truncating the coefficients to the variables does not change the dot product. -/
theorem listDot_take : ∀ (r : List Bool) (y : List (ZMod 2)), listDot (r.take y.length) y = listDot r y
  | [], _ => by simp
  | _ :: _, [] => by simp [listDot]
  | c :: r, y :: ys => by
    simp only [List.length_cons, List.take_succ_cons, listDot]
    rw [listDot_take r ys]

/-- The dot product with all-false coefficients is zero. -/
theorem listDot_replicate_false : ∀ (w : ℕ) (y : List (ZMod 2)), listDot (List.replicate w false) y = 0
  | 0, _ => by simp [listDot]
  | _ + 1, [] => by simp [listDot]
  | w + 1, y :: ys => by
    simp only [List.replicate_succ, listDot, listDot_replicate_false w ys]
    simp [boolToF2]

/-- Padding the coefficients with `false` does not change the dot product. -/
theorem listDot_append_replicate : ∀ (r : List Bool) (w : ℕ) (y : List (ZMod 2)),
    listDot (r ++ List.replicate w false) y = listDot r y
  | [], w, y => by simp [listDot_replicate_false, listDot]
  | _ :: _, _, [] => by simp [listDot]
  | c :: r, w, y :: ys => by
    simp only [List.cons_append, listDot]
    rw [listDot_append_replicate r w ys]

/-- A list padded or cut to a length. -/
def padTo {α : Type} (d : α) (w : ℕ) (l : List α) : List α := (l ++ List.replicate w d).take w

/-- Padding a list gives it the requested length. -/
theorem length_padTo {α : Type} (d : α) (w : ℕ) (l : List α) : (padTo d w l).length = w := by
  simp [padTo]

/-- Padding the coefficients does not change the dot product. -/
theorem listDot_padTo (r : List Bool) (y : List (ZMod 2)) : listDot (padTo false y.length r) y = listDot r y := by
  rw [padTo, listDot_take, listDot_append_replicate]

/-- The sum of the linear terms of an exponent. -/
def linSum (lin : List (Fin 4)) (y : List (ZMod 2)) : ZMod 4 :=
  (List.zipWith (fun a b => (a.val : ZMod 4) * z4OfF2 b) lin y).sum

/-- The linear sum is additive over concatenation. -/
theorem linSum_append : ∀ (l₁ l₂ : List (Fin 4)) (y₁ y₂ : List (ZMod 2)), l₁.length = y₁.length →
    linSum (l₁ ++ l₂) (y₁ ++ y₂) = linSum l₁ y₁ + linSum l₂ y₂
  | [], _, [], _, _ => by simp [linSum]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | c :: l₁, l₂, y :: y₁, y₂, h => by
    have := linSum_append l₁ l₂ y₁ y₂ (by simpa using h)
    simp only [linSum] at this ⊢
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, this, add_assoc]

/-- Truncating the coefficients to the variables does not change the linear sum. -/
theorem linSum_take : ∀ (l : List (Fin 4)) (y : List (ZMod 2)), linSum (l.take y.length) y = linSum l y
  | [], _ => by simp
  | _ :: _, [] => by simp [linSum]
  | c :: l, y :: ys => by
    have := linSum_take l ys
    simp only [linSum] at this ⊢
    simp only [List.length_cons, List.take_succ_cons, List.zipWith_cons_cons, List.sum_cons, this]

/-- The linear sum with zero coefficients is zero. -/
theorem linSum_replicate_zero : ∀ (w : ℕ) (y : List (ZMod 2)), linSum (List.replicate w 0) y = 0
  | 0, _ => by simp [linSum]
  | _ + 1, [] => by simp [linSum]
  | w + 1, y :: ys => by
    have := linSum_replicate_zero w ys
    simp only [linSum] at this ⊢
    simp [List.replicate_succ, this]

/-- Padding the coefficients with zeros does not change the linear sum. -/
theorem linSum_append_replicate : ∀ (l : List (Fin 4)) (w : ℕ) (y : List (ZMod 2)),
    linSum (l ++ List.replicate w 0) y = linSum l y
  | [], w, y => by simp only [List.nil_append, linSum_replicate_zero]; rfl
  | _ :: _, _, [] => by simp [linSum]
  | c :: l, w, y :: ys => by
    have := linSum_append_replicate l w ys
    simp only [linSum] at this ⊢
    simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, this]

/-- Padding the coefficients does not change the linear sum. -/
theorem linSum_padTo (l : List (Fin 4)) (y : List (ZMod 2)) : linSum (padTo 0 y.length l) y = linSum l y := by
  rw [padTo, linSum_take, linSum_append_replicate]

/-- Negation in `Fin 4` matches negation in `ZMod 4`. -/
theorem natCast_val_neg_fin4 (a : Fin 4) : (((-a).val : ℕ) : ZMod 4) = -((a.val : ℕ) : ZMod 4) := by
  revert a; decide

/-- Negating the coefficients negates the linear sum. -/
theorem linSum_neg : ∀ (l : List (Fin 4)) (y : List (ZMod 2)), linSum (l.map fun a => -a) y = -linSum l y
  | [], _ => by simp [linSum]
  | _ :: _, [] => by simp [linSum]
  | c :: l, y :: ys => by
    have := linSum_neg l ys
    simp only [linSum] at this ⊢
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, this, natCast_val_neg_fin4]
    ring

/-- The even lift is fixed by negation. -/
theorem neg_evenLift (v : ZMod 2) : -evenLift v = evenLift v := by
  revert v; decide

/-- A sum of even lifts is fixed by negation. -/
theorem neg_sum_evenLift {α : Type} (f : α → ZMod 2) : ∀ l : List α,
    -(l.map fun p => evenLift (f p)).sum = (l.map fun p => evenLift (f p)).sum
  | [] => by simp
  | p :: l => by
    simp only [List.map_cons, List.sum_cons, neg_add, neg_sum_evenLift f l, neg_evenLift]

/-- The coefficients of the output bits moved after those of the input bits. -/
def swapAt {α : Type} (k : ℕ) (l : List α) : List α := l.drop k ++ l.take k

/-- The position of a bit after the bits of the input are moved before those of the output. -/
def remapIdx (k m p : ℕ) : ℕ := if p < k then p + m else if p < k + m then p - k else p

/-- The entries of a concatenation at remapped positions. -/
theorem getD_remapIdx (k m p : ℕ) (a b : List (ZMod 2)) (ha : a.length = m) (hb : b.length = k) :
    (a ++ b).getD (remapIdx k m p) 0 = (b ++ a).getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, remapIdx]
  split_ifs with h1 h2
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 2; omega
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
    congr 2; omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Swapping the coefficients matches swapping the variables. -/
theorem listDot_swapAt (r : List Bool) (a b : List (ZMod 2)) (hr : r.length = b.length + a.length) :
    listDot (swapAt b.length r) (a ++ b) = listDot r (b ++ a) := by
  conv_rhs => rw [← List.take_append_drop b.length r]
  rw [swapAt, listDot_append _ _ _ _ (by simp; omega), listDot_append _ _ _ _ (by simp; omega), add_comm]

/-- Swapping the coefficients matches swapping the variables in the linear sum. -/
theorem linSum_swapAt (l : List (Fin 4)) (a b : List (ZMod 2)) (hl : l.length = b.length + a.length) :
    linSum (swapAt b.length l) (a ++ b) = linSum l (b ++ a) := by
  conv_rhs => rw [← List.take_append_drop b.length l]
  rw [swapAt, linSum_append _ _ _ _ (by simp; omega), linSum_append _ _ _ _ (by simp; omega), add_comm]

end Lists

/-! ## Reflected tables -/

section Reflect

/-- **The reflected local table** (Lemma 17.27: a reflected coupon uses the conjugate coefficients with its inputs
and outputs interchanged): `k` output bits and `m` input bits become `m` output bits and `k` input bits; the
coefficients of the two groups of bits are exchanged, the constant, the linear coefficients and the fixed exponent are
negated and the pairs are renumbered. -/
def reflectLocal (k m : ℕ) (t : QLocal) : QLocal :=
  (t.1.map fun r => (swapAt k (padTo false (k + m) r.1), r.2), swapAt k (padTo false (k + m) t.2.1), -t.2.2.1,
    (swapAt k (padTo 0 (k + m) t.2.2.2.1)).map (fun a => -a),
    t.2.2.2.2.1.map (fun p => (remapIdx k m p.1, remapIdx k m p.2)), -t.2.2.2.2.2)

variable (t : QLocal) (a b : List (ZMod 2))

/-- A reflected local table holds iff the original does on the swapped variables. -/
theorem localRowsOK_reflect :
    LocalRowsOK (reflectLocal b.length a.length t) (a ++ b) ↔ LocalRowsOK t (b ++ a) := by
  have key : ∀ r : List Bool, listDot (swapAt b.length (padTo false (b.length + a.length) r)) (a ++ b) =
      listDot r (b ++ a) := fun r => by
    rw [listDot_swapAt _ _ _ (length_padTo _ _ _), ← listDot_padTo r (b ++ a), List.length_append]
  simp only [LocalRowsOK, reflectLocal, List.forall_mem_map, key]

/-- The attachment of a reflected local table. -/
theorem localAtt_reflect : localAtt (reflectLocal b.length a.length t) (a ++ b) = localAtt t (b ++ a) := by
  simp only [localAtt, reflectLocal]
  rw [listDot_swapAt _ _ _ (length_padTo _ _ _), ← listDot_padTo t.2.1 (b ++ a), List.length_append]

/-- The offset of a reflected local table is negated. -/
theorem localKappa_reflect : localKappa (reflectLocal b.length a.length t) = -localKappa t :=
  natCast_val_neg_fin4 _

/-- The exponent of a reflected local table is negated. -/
theorem localExp_reflect : localExp (reflectLocal b.length a.length t) (a ++ b) = -localExp t (b ++ a) := by
  simp only [localExp, polyVal, reflectLocal]
  have hlin : (List.zipWith (fun a b => ((a.val : ℕ) : ZMod 4) * z4OfF2 b)
      ((swapAt b.length (padTo 0 (b.length + a.length) t.2.2.2.1)).map fun a => -a) (a ++ b)).sum =
      -linSum t.2.2.2.1 (b ++ a) := by
    show linSum _ _ = _
    rw [linSum_neg, linSum_swapAt _ _ _ (length_padTo _ _ _), ← linSum_padTo t.2.2.2.1 (b ++ a),
      List.length_append]
  have hq : ((t.2.2.2.2.1.map fun p => (remapIdx b.length a.length p.1, remapIdx b.length a.length p.2)).map
      fun p => evenLift ((a ++ b).getD p.1 0 * (a ++ b).getD p.2 0)) =
      t.2.2.2.2.1.map fun p => evenLift ((b ++ a).getD p.1 0 * (b ++ a).getD p.2 0) := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, getD_remapIdx _ _ _ a b rfl rfl]
  have hQ := neg_sum_evenLift (fun p : ℕ × ℕ => (b ++ a).getD p.1 0 * (b ++ a).getD p.2 0) t.2.2.2.2.1
  rw [hlin, hq, natCast_val_neg_fin4]
  show _ = -(_ + linSum _ _ + _)
  rw [neg_add, neg_add, hQ]

/-- A field map sending `ι` to `-ι` conjugates the fourth-root phase. -/
theorem map_fourthPhase {K : Type} [CommRing K] {ι : K} (hι : ι ^ 2 = -1) (σ : K →+* K) (hσ : σ ι = -ι)
    (e : ZMod 4) : σ (fourthPhase ι e) = fourthPhase ι (-e) := by
  have h3 : ι ^ 3 = -ι := by rw [pow_succ, hι]; ring
  simp only [fourthPhase, map_pow, hσ]
  have he : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by revert e; decide
  rcases he with rfl | rfl | rfl | rfl
  · show (-ι) ^ 0 = ι ^ 0
    simp
  · show (-ι) ^ 1 = ι ^ 3
    rw [h3]; ring
  · show (-ι) ^ 2 = ι ^ 2
    ring
  · show (-ι) ^ 3 = ι ^ 1
    have : (-ι) ^ 3 = -(ι ^ 3) := by ring
    rw [this, h3]; ring

variable {n : ℕ} {μ : Fin n → ℕ} (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))

/-- The bit list of a word has one entry per bit. -/
theorem length_wordBitList : ∀ w : List (Fin n), (wordBitList nb w).length = wordBits nb w
  | [] => rfl
  | x :: w => by simp [wordBitList, wordBits, length_wordBitList w]

/-- The bit word list of an index has one entry per bit. -/
theorem length_bitWordList (w : List (Fin n)) (o : WordIdx μ w) : (bitWordList nb bx w o).length = wordBits nb w := by
  rw [bitWordList, List.length_map, length_wordBitList]

variable {nb bx} {K : Type} [CommRing K] {ι : K}

/-- **The reflected bit part has the form of the reflected table** (Lemma 17.27): the bit part transposed, with the
coefficients conjugated by an automorphism sending the fourth root `ι` to `-ι`. -/
theorem QLocalForm.reflect (hι : ι ^ 2 = -1) (σ : K →+* K) (hσ : σ ι = -ι) {u v : List (Fin n)}
    {B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K} {t : QLocal} (h : QLocalForm nb bx ι B t) :
    QLocalForm nb bx ι (fun τ => (B τ)ᵀ.map σ) (reflectLocal (wordBits nb v) (wordBits nb u) t) := by
  intro τ o i
  show σ (B τ i o) = _
  rw [h τ i o, ← length_bitWordList nb bx v i, ← length_bitWordList nb bx u o, localRowsOK_reflect,
    localExp_reflect, localAtt_reflect, localKappa_reflect]
  split_ifs
  · rw [map_fourthPhase hι σ hσ]
    congr 1
    have := neg_evenLift (localAtt t (bitWordList nb bx v i ++ bitWordList nb bx u o))
    linear_combination ((τ.val : ℕ) : ZMod 4) * this
  · exact map_zero σ

end Reflect

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
