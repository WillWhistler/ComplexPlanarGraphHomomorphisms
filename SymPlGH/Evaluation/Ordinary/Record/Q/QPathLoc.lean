module

public import SymPlGH.Evaluation.Ordinary.Record.QXShift
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLocalPhase

/-!
# The wire assignments of the cut parity from the bit solutions

Lemma 17.27 (Clifford summands; the attachment sum of a closed path
does not depend on the chosen solution) and Lemma 17.27, matrix summands.

The kernel condition of the effective attachments on the closed paths is reduced to an identity at every atom. Two
wire assignments on the bit coordinates are paired on the squared coordinates (`pairO`, `pairW`): the current of a
homogeneous solution `δ` and the marks of a path `p` (the slot variables of its occurrences, `xShift`). The current and
the mark of a squared coordinate are the sums of the bits of its two parts (`qCurOf`, `qMarkOf`); an atom supports a
pair of port words when it conserves both (`SupPair`). The local values at an occurrence of the paired assignment are
those of the bits at its ports (`occVal_pair`), so the local mixed terms and their corrections are the bit-level cut
forms (`wcut`) at the ports. When every atom conserves the current of the homogeneous solutions (from a row of ones,
`conserves_of_ones`), every occurrence of a closed path conserves its marks, and the bit-level identity of every atom on
a closed path holds (`hpat`), the effective attachments of every closed path vanish on the homogeneous solutions
(`hker_closed_of_pat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} (μ : Fin n → ℕ)

/-! ## Paired coordinates -/

/-- The squared coordinates of a letter. -/
abbrev sqDim (x : Fin n) : ℕ := μ x * μ x

/-- **The pair of two coordinate tuples of a word** on the squared coordinates. -/
def pairO : ∀ w : List (Fin n), WordIdx μ w → WordIdx μ w → WordIdx (sqDim μ) w
  | [], _, _ => ()
  | _ :: w, o, o' => (finProdFinEquiv (o.1, o'.1), pairO w o.2 o'.2)

/-- The first part of a tuple of squared coordinates. -/
def fstO : ∀ w : List (Fin n), WordIdx (sqDim μ) w → WordIdx μ w
  | [], _ => ()
  | _ :: w, o => ((finProdFinEquiv.symm o.1).1, fstO w o.2)

/-- The second part of a tuple of squared coordinates. -/
def sndO : ∀ w : List (Fin n), WordIdx (sqDim μ) w → WordIdx μ w
  | [], _ => ()
  | _ :: w, o => ((finProdFinEquiv.symm o.1).2, sndO w o.2)

/-- The first component of the paired index `pairO μ w o o'` is `o`. -/
theorem fstO_pairO : ∀ (w : List (Fin n)) (o o' : WordIdx μ w), fstO μ w (pairO μ w o o') = o
  | [], _, _ => rfl
  | _ :: w, o, o' => by
    simp only [pairO, fstO, Equiv.symm_apply_apply, fstO_pairO w]

/-- The second component of the paired index `pairO μ w o o'` is `o'`. -/
theorem sndO_pairO : ∀ (w : List (Fin n)) (o o' : WordIdx μ w), sndO μ w (pairO μ w o o') = o'
  | [], _, _ => rfl
  | _ :: w, o, o' => by
    simp only [pairO, sndO, Equiv.symm_apply_apply, sndO_pairO w]

/-- Splitting a paired index on a concatenation. -/
theorem appendEquiv_pairO : ∀ (u u' : List (Fin n)) (o o' : WordIdx μ (u ++ u')),
    appendEquiv (sqDim μ) u u' (pairO μ (u ++ u') o o') =
      (pairO μ u (appendEquiv μ u u' o).1 (appendEquiv μ u u' o').1,
        pairO μ u' (appendEquiv μ u u' o).2 (appendEquiv μ u u' o').2)
  | [], _, _, _ => rfl
  | x :: u, u', o, o' => by
    obtain ⟨t, o⟩ := o
    obtain ⟨t', o'⟩ := o'
    have ih := appendEquiv_pairO u u' o o'
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact congrArg Prod.fst ih
    · show (appendEquiv (sqDim μ) u u' (pairO μ (u ++ u') o o')).2 = _
      rw [ih]
      rfl

variable {A : Type} {inp out : A → List (Fin n)}

/-- **The pair of two wire assignments** on the squared coordinates. -/
def pairW : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), PWires μ e → PWires μ e → PWires (sqDim μ) e
  | _, _, .atom _, _, _ => ()
  | _, _, .id _, _, _ => ()
  | _, _, .comp (v := v) f g, x, y => (pairW f x.1 y.1, pairO μ v x.2.1 y.2.1, pairW g x.2.2 y.2.2)
  | _, _, .tensor f g, x, y => (pairW f x.1 y.1, pairW g x.2 y.2)

variable (nb : Fin n → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))

/-- **The local values at an occurrence of a paired assignment** are those of the bits at the ports of the two
assignments. -/
theorem occVal_pair {β : Type} (Φ : A → List (ZMod 2) → List (ZMod 2) → β) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (k : POcc e) (x y : PWires μ e) (o o' : WordIdx μ v)
      (i i' : WordIdx μ u),
      PExpr.occVal (sqDim μ) (fun a O I => Φ a (localBits nb bx a (fstO μ _ O) (fstO μ _ I))
          (localBits nb bx a (sndO μ _ O) (sndO μ _ I))) e k (pairW μ e x y) (pairO μ v o o') (pairO μ u i i') =
        Φ (PExpr.atomOf e k) (PExpr.occVal μ (localBits nb bx) e k x o i) (PExpr.occVal μ (localBits nb bx) e k y o' i')
  | _, _, .atom a, _, _, _, o, o', i, i' => by
    simp only [PExpr.occVal, fstO_pairO, sndO_pairO]
    rfl
  | _, _, .id _, k, _, _, _, _, _, _ => (k : Empty).elim
  | _, _, .comp f g, k, x, y, o, o', i, i' => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · exact occVal_pair Φ f k x.1 y.1 x.2.1 y.2.1 i i'
    · exact occVal_pair Φ g k x.2.2 y.2.2 o o' x.2.1 y.2.1
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, k, x, y, o, o', i, i' => by
    rcases (k : POcc f ⊕ POcc g) with k | k
    · change PExpr.occVal (sqDim μ) _ f k (pairW μ f x.1 y.1) (appendEquiv (sqDim μ) v v' (pairO μ _ o o')).1
        (appendEquiv (sqDim μ) u u' (pairO μ _ i i')).1 = _
      rw [appendEquiv_pairO, appendEquiv_pairO]
      exact occVal_pair Φ f k x.1 y.1 _ _ _ _
    · change PExpr.occVal (sqDim μ) _ g k (pairW μ g x.2 y.2) (appendEquiv (sqDim μ) v v' (pairO μ _ o o')).2
        (appendEquiv (sqDim μ) u u' (pairO μ _ i i')).2 = _
      rw [appendEquiv_pairO, appendEquiv_pairO]
      exact occVal_pair Φ g k x.2 y.2 _ _ _ _

/-! ## Currents and marks -/

/-- The current of a squared coordinate: the sum of the bits of its first part. -/
def qCurOf (x : Fin n) (t : Fin (sqDim μ x)) : ZMod 2 := ∑ j, bx x (finProdFinEquiv.symm t).1 j

/-- The mark of a squared coordinate: the sum of the bits of its second part. -/
def qMarkOf (x : Fin n) (t : Fin (sqDim μ x)) : ZMod 2 := ∑ j, bx x (finProdFinEquiv.symm t).2 j

/-- The bit list of an index on `x :: w`. -/
theorem bitWordList_cons_eq (x : Fin n) (w : List (Fin n)) (t : Fin (μ x)) (o : WordIdx μ w) :
    bitWordList nb bx (x :: w) (t, o) = (List.finRange (nb x)).map (bx x t) ++ bitWordList nb bx w o :=
  SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp.bitWordList_cons ..

/-- The sum of the bits of a multiplicity index. -/
theorem sum_bits (x : Fin n) (t : Fin (μ x)) : ((List.finRange (nb x)).map (bx x t)).sum = ∑ j, bx x t j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- A multiplicity index has `nb x` bits. -/
theorem length_bits (x : Fin n) (t : Fin (μ x)) : ((List.finRange (nb x)).map (bx x t)).length = nb x := by simp

/-- **The cut form of a word at bits**: for every position, the marks there times the currents after it. -/
def wcut : List (Fin n) → List (ZMod 2) → List (ZMod 2) → ZMod 2
  | [], _, _ => 0
  | x :: w, yc, ym => (ym.take (nb x)).sum * (yc.drop (nb x)).sum + wcut w (yc.drop (nb x)) (ym.drop (nb x))

/-- **The correction of a word at bits**: for every position, `ξ` times its current times its mark. -/
def wcorr (ξ : Fin n → ZMod 2) : List (Fin n) → List (ZMod 2) → List (ZMod 2) → ZMod 2
  | [], _, _ => 0
  | x :: w, yc, ym => ξ x * (yc.take (nb x)).sum * (ym.take (nb x)).sum + wcorr ξ w (yc.drop (nb x)) (ym.drop (nb x))

/-- The total of the current bits of an index. -/
theorem tot_qCurOf : ∀ (w : List (Fin n)) (O : WordIdx (sqDim μ) w),
    tot (qCurOf μ nb bx) w O = (bitWordList nb bx w (fstO μ w O)).sum
  | [], _ => by simp [tot, bitWordList, wordBitList]
  | x :: w, O => by
    obtain ⟨t, O⟩ := O
    rw [tot, fstO, bitWordList_cons_eq, List.sum_append, sum_bits, tot_qCurOf w O]
    rfl

/-- The total of the mark bits of an index. -/
theorem tot_qMarkOf : ∀ (w : List (Fin n)) (O : WordIdx (sqDim μ) w),
    tot (qMarkOf μ nb bx) w O = (bitWordList nb bx w (sndO μ w O)).sum
  | [], _ => by simp [tot, bitWordList, wordBitList]
  | x :: w, O => by
    obtain ⟨t, O⟩ := O
    rw [tot, sndO, bitWordList_cons_eq, List.sum_append, sum_bits, tot_qMarkOf w O]
    rfl

/-- Taking and dropping a prefix of known length. -/
theorem take_drop_len {α : Type} (L r : List α) (k : ℕ) (h : L.length = k) :
    (L ++ r).take k = L ∧ (L ++ r).drop k = r := by
  subst h
  exact ⟨List.take_left, List.drop_left⟩

/-- Taking and dropping the bits of a letter. -/
theorem take_drop_bits (x : Fin n) (t : Fin (μ x)) (r : List (ZMod 2)) :
    ((List.finRange (nb x)).map (bx x t) ++ r).take (nb x) = (List.finRange (nb x)).map (bx x t) ∧
      ((List.finRange (nb x)).map (bx x t) ++ r).drop (nb x) = r :=
  take_drop_len _ r _ (length_bits μ nb bx x t)

/-- The cut form of an index is the word cut. -/
theorem cutForm_eq_wcut : ∀ (w : List (Fin n)) (O : WordIdx (sqDim μ) w),
    cutForm (qCurOf μ nb bx) (qMarkOf μ nb bx) w O =
      wcut nb w (bitWordList nb bx w (fstO μ w O)) (bitWordList nb bx w (sndO μ w O))
  | [], _ => rfl
  | x :: w, O => by
    obtain ⟨t, O⟩ := O
    simp only [cutForm, fstO, sndO, bitWordList_cons_eq, wcut, (take_drop_bits μ nb bx _ _ _).1,
      (take_drop_bits μ nb bx _ _ _).2, sum_bits, tot_qCurOf, cutForm_eq_wcut w O]
    rfl

/-- The correction of a squared coordinate: `ξ` times its current times its mark. -/
def corrOf (ξ : Fin n → ZMod 2) (x : Fin n) (t : Fin (sqDim μ x)) : ZMod 2 :=
  ξ x * qCurOf μ nb bx x t * qMarkOf μ nb bx x t

/-- The total of the correction bits of an index. -/
theorem tot_corrOf (ξ : Fin n → ZMod 2) : ∀ (w : List (Fin n)) (O : WordIdx (sqDim μ) w),
    tot (corrOf μ nb bx ξ) w O = wcorr nb ξ w (bitWordList nb bx w (fstO μ w O)) (bitWordList nb bx w (sndO μ w O))
  | [], _ => rfl
  | x :: w, O => by
    obtain ⟨t, O⟩ := O
    simp only [tot, fstO, sndO, bitWordList_cons_eq, wcorr, (take_drop_bits μ nb bx _ _ _).1,
      (take_drop_bits μ nb bx _ _ _).2, sum_bits, tot_corrOf ξ w O, corrOf, qCurOf, qMarkOf]

/-! ## Atoms at bits -/

/-- **The local mixed term of an atom at bits**: the cut forms of its output and input words. -/
def atomCut (wo wi : List (Fin n)) (y m : List (ZMod 2)) : ZMod 2 :=
  wcut nb wo (y.take (wordBits nb wo)) (m.take (wordBits nb wo)) +
    wcut nb wi (y.drop (wordBits nb wo)) (m.drop (wordBits nb wo))

/-- **The correction of an atom at bits.** -/
def atomCorr (ξ : Fin n → ZMod 2) (wo wi : List (Fin n)) (y m : List (ZMod 2)) : ZMod 2 :=
  wcorr nb ξ wo (y.take (wordBits nb wo)) (m.take (wordBits nb wo)) +
    wcorr nb ξ wi (y.drop (wordBits nb wo)) (m.drop (wordBits nb wo))

/-- **Conservation at bits**: the sums of the bits at the output and at the input agree. -/
def Conserves (wo : List (Fin n)) (y : List (ZMod 2)) : Prop :=
  (y.take (wordBits nb wo)).sum = (y.drop (wordBits nb wo)).sum

/-- Taking and dropping the local bits of an atom. -/
theorem take_drop_localBits (a : A) (o : WordIdx μ (out a)) (i : WordIdx μ (inp a)) :
    (localBits nb bx a o i).take (wordBits nb (out a)) = bitWordList nb bx (out a) o ∧
      (localBits nb bx a o i).drop (wordBits nb (out a)) = bitWordList nb bx (inp a) i :=
  take_drop_len _ _ _ (length_bitWordList nb bx (out a) o)

/-- **An atom supports a pair of port words** when it conserves the current and the mark. -/
def SupPair (a : A) (O : WordIdx (sqDim μ) (out a)) (I : WordIdx (sqDim μ) (inp a)) : Prop :=
  tot (qCurOf μ nb bx) (out a) O = tot (qCurOf μ nb bx) (inp a) I ∧
    tot (qMarkOf μ nb bx) (out a) O = tot (qMarkOf μ nb bx) (inp a) I

/-- A pair of indices satisfies the support condition iff the local bits of its first components
    and those of its second components are both conserved. -/
theorem supPair_iff (a : A) (O : WordIdx (sqDim μ) (out a)) (I : WordIdx (sqDim μ) (inp a)) :
    SupPair μ nb bx a O I ↔ Conserves nb (out a) (localBits nb bx a (fstO μ _ O) (fstO μ _ I)) ∧
      Conserves nb (out a) (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
  simp only [SupPair, Conserves, tot_qCurOf, tot_qMarkOf, (take_drop_localBits μ nb bx a _ _).1,
    (take_drop_localBits μ nb bx a _ _).2]

/-- The local mix of an atom. -/
theorem localMix_eq (a : A) (O : WordIdx (sqDim μ) (out a)) (I : WordIdx (sqDim μ) (inp a)) :
    localMix (qCurOf μ nb bx) (qMarkOf μ nb bx) a O I =
      atomCut nb (out a) (inp a) (localBits nb bx a (fstO μ _ O) (fstO μ _ I))
        (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
  simp only [localMix, atomCut, cutForm_eq_wcut, (take_drop_localBits μ nb bx a _ _).1,
    (take_drop_localBits μ nb bx a _ _).2]

/-- The local total of an atom. -/
theorem localTot_eq (ξ : Fin n → ZMod 2) (a : A) (O : WordIdx (sqDim μ) (out a)) (I : WordIdx (sqDim μ) (inp a)) :
    localTot (corrOf μ nb bx ξ) a O I =
      atomCorr nb ξ (out a) (inp a) (localBits nb bx a (fstO μ _ O) (fstO μ _ I))
        (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
  simp only [localTot, atomCorr, tot_corrOf, (take_drop_localBits μ nb bx a _ _).1,
    (take_drop_localBits μ nb bx a _ _).2]

/-! ## Supported paired assignments -/

/-- A product equal to `1` in `ZMod 2` has both factors `1`. -/
theorem zmod2_mul_eq_one (a b : ZMod 2) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  revert a b
  decide

/-- **The identities hold at a paired assignment** when they hold at its two parts. -/
theorem idInd_pair : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (x y : PWires μ e) (o o' : WordIdx μ v)
    (i i' : WordIdx μ u), PExpr.idInd (K := ZMod 2) μ e x o i = 1 → PExpr.idInd (K := ZMod 2) μ e y o' i' = 1 →
      PExpr.idInd (K := ZMod 2) (sqDim μ) e (pairW μ e x y) (pairO μ v o o') (pairO μ u i i') = 1
  | _, _, .atom _, _, _, _, _, _, _, _, _ => rfl
  | _, _, .id _, _, _, o, o', i, i', h, h' => by
    change (if o = i then (1 : ZMod 2) else 0) = 1 at h
    change (if o' = i' then (1 : ZMod 2) else 0) = 1 at h'
    have e1 : o = i := by by_contra hne; simp [hne] at h
    have e2 : o' = i' := by by_contra hne; simp [hne] at h'
    subst e1 e2
    show (if pairO μ _ o o' = pairO μ _ o o' then (1 : ZMod 2) else 0) = 1
    simp
  | _, _, .comp f g, x, y, o, o', i, i', h, h' => by
    change PExpr.idInd μ g x.2.2 o x.2.1 * PExpr.idInd μ f x.1 x.2.1 i = (1 : ZMod 2) at h
    change PExpr.idInd μ g y.2.2 o' y.2.1 * PExpr.idInd μ f y.1 y.2.1 i' = (1 : ZMod 2) at h'
    obtain ⟨hg, hf⟩ := zmod2_mul_eq_one _ _ h
    obtain ⟨hg', hf'⟩ := zmod2_mul_eq_one _ _ h'
    change PExpr.idInd (sqDim μ) g (pairW μ g x.2.2 y.2.2) (pairO μ _ o o') (pairO μ _ x.2.1 y.2.1) *
      PExpr.idInd (sqDim μ) f (pairW μ f x.1 y.1) (pairO μ _ x.2.1 y.2.1) (pairO μ _ i i') = (1 : ZMod 2)
    rw [idInd_pair g _ _ _ _ _ _ hg hg', idInd_pair f _ _ _ _ _ _ hf hf', one_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, x, y, o, o', i, i', h, h' => by
    change PExpr.idInd μ f x.1 (appendEquiv μ v v' o).1 (appendEquiv μ u u' i).1 *
      PExpr.idInd μ g x.2 (appendEquiv μ v v' o).2 (appendEquiv μ u u' i).2 = (1 : ZMod 2) at h
    change PExpr.idInd μ f y.1 (appendEquiv μ v v' o').1 (appendEquiv μ u u' i').1 *
      PExpr.idInd μ g y.2 (appendEquiv μ v v' o').2 (appendEquiv μ u u' i').2 = (1 : ZMod 2) at h'
    obtain ⟨hf, hg⟩ := zmod2_mul_eq_one _ _ h
    obtain ⟨hf', hg'⟩ := zmod2_mul_eq_one _ _ h'
    change PExpr.idInd (sqDim μ) f (pairW μ f x.1 y.1) (appendEquiv (sqDim μ) v v' (pairO μ _ o o')).1
        (appendEquiv (sqDim μ) u u' (pairO μ _ i i')).1 *
      PExpr.idInd (sqDim μ) g (pairW μ g x.2 y.2) (appendEquiv (sqDim μ) v v' (pairO μ _ o o')).2
        (appendEquiv (sqDim μ) u u' (pairO μ _ i i')).2 = (1 : ZMod 2)
    rw [appendEquiv_pairO, appendEquiv_pairO, idInd_pair f _ _ _ _ _ _ hf hf', idInd_pair g _ _ _ _ _ _ hg hg',
      one_mul]

variable {ν : Fin n → ℕ}

open Classical in
/-- **A wire assignment with the identities and supported occurrences is supported.** -/
theorem wireGood_of (Sup : ∀ k, WordIdx ν (out k) → WordIdx ν (inp k) → Prop) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (X : PWires ν e) (O : WordIdx ν v) (I : WordIdx ν u),
      PExpr.idInd (K := ZMod 2) ν e X O I = 1 →
      (∀ k, PExpr.occVal ν (fun a o i => decide (Sup a o i)) e k X O I = true) → WireGood Sup e X O I
  | _, _, .atom _, _, _, _, _, hk => of_decide_eq_true (hk ())
  | _, _, .id _, _, O, I, h, _ => by
    change (if O = I then (1 : ZMod 2) else 0) = 1 at h
    show O = I
    by_contra hne
    simp [hne] at h
  | _, _, .comp f g, X, O, I, h, hk => by
    change PExpr.idInd ν g X.2.2 O X.2.1 * PExpr.idInd ν f X.1 X.2.1 I = (1 : ZMod 2) at h
    obtain ⟨hg, hf⟩ := zmod2_mul_eq_one _ _ h
    exact ⟨wireGood_of Sup g _ _ _ hg fun k => hk (Sum.inr k), wireGood_of Sup f _ _ _ hf fun k => hk (Sum.inl k)⟩
  | _, _, .tensor f g, X, O, I, h, hk => by
    change PExpr.idInd ν f X.1 _ _ * PExpr.idInd ν g X.2 _ _ = (1 : ZMod 2) at h
    obtain ⟨hf, hg⟩ := zmod2_mul_eq_one _ _ h
    exact ⟨wireGood_of Sup f _ _ _ hf fun k => hk (Sum.inl k), wireGood_of Sup g _ _ _ hg fun k => hk (Sum.inr k)⟩

/-- **The bits at the ports of the wire assignment of a bit vector** are the bits of the vector there. -/
theorem occVal_localBits_symm (e : PExpr A inp out [] []) (k : POcc e) (δ : WireBit nb e → ZMod 2) :
    PExpr.occVal μ (localBits nb bx) e k ((bitWireEquiv nb bx e).symm δ) () () =
      (portLocs nb e k).map (closedVal nb e δ) := by
  rw [occVal_localBits]
  refine List.map_congr_left fun l _ => ?_
  rcases l with b | b | b
  · simp [locVal]
    rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- A list of zeros sums to zero. -/
theorem sum_eq_zero_of_mem {l : List (ZMod 2)} (h : ∀ c ∈ l, c = 0) : l.sum = 0 :=
  List.sum_eq_zero fun c hc => h c hc

/-- The cut of a word with zero marks vanishes. -/
theorem wcut_zero : ∀ (w : List (Fin n)) (yc ym : List (ZMod 2)), (∀ c ∈ ym, c = 0) → wcut nb w yc ym = 0
  | [], _, _, _ => rfl
  | x :: w, yc, ym, h => by
    rw [wcut, sum_eq_zero_of_mem fun c hc => h c (List.mem_of_mem_take hc), zero_mul, zero_add]
    exact wcut_zero w _ _ fun c hc => h c (List.mem_of_mem_drop hc)

/-- The correction of a word with zero marks vanishes. -/
theorem wcorr_zero (ξ : Fin n → ZMod 2) : ∀ (w : List (Fin n)) (yc ym : List (ZMod 2)), (∀ c ∈ ym, c = 0) →
    wcorr nb ξ w yc ym = 0
  | [], _, _, _ => rfl
  | x :: w, yc, ym, h => by
    rw [wcorr, sum_eq_zero_of_mem fun c hc => h c (List.mem_of_mem_take hc), mul_zero, zero_add]
    exact wcorr_zero ξ w _ _ fun c hc => h c (List.mem_of_mem_drop hc)

/-- Multiplying by zero gives zeros. -/
theorem mem_map_zero_mul {l : List (ZMod 2)} : ∀ c ∈ l.map (fun c => (0 : ZMod 2) * c), c = 0 := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact zero_mul d

/-- The cut of an atom with zero marks vanishes. -/
theorem wcut_zero_atom (wo wi : List (Fin n)) (y m : List (ZMod 2)) (h : ∀ c ∈ m, c = 0) :
    atomCut nb wo wi y m = 0 := by
  rw [atomCut, wcut_zero nb _ _ _ fun c hc => h c (List.mem_of_mem_take hc),
    wcut_zero nb _ _ _ fun c hc => h c (List.mem_of_mem_drop hc), add_zero]

/-- The correction of an atom with zero marks vanishes. -/
theorem wcorr_zero_atom (ξ : Fin n → ZMod 2) (wo wi : List (Fin n)) (y m : List (ZMod 2)) (h : ∀ c ∈ m, c = 0) :
    atomCorr nb ξ wo wi y m = 0 := by
  rw [atomCorr, wcorr_zero nb ξ _ _ _ fun c hc => h c (List.mem_of_mem_take hc),
    wcorr_zero nb ξ _ _ _ fun c hc => h c (List.mem_of_mem_drop hc), add_zero]

section Kernel

variable (e : PExpr A inp out [] []) (offL : A → List (Option (Fin 2))) (T : QBitTable A) (ξ : Fin n → ZMod 2)

/-- A zero of the global map satisfies every global row with zero target. -/
theorem globalMap_zero_rows {δ : WireBit nb e → ZMod 2} (h : globalMap nb e T δ = 0) :
    ∀ g ∈ globalRows nb e T, g.1 δ = 0 := by
  intro g hg
  obtain ⟨r, rfl⟩ := List.get_of_mem hg
  exact congrFun h r

/-- A zero of the global map satisfies every local row. -/
theorem rows_of_globalMap {δ : WireBit nb e → ZMod 2} (h : globalMap nb e T δ = 0) (k : POcc e) :
    ∀ r ∈ T.rowsT (PExpr.atomOf e k), listDot r.1 ((portLocs nb e k).map (closedVal nb e δ)) = 0 := by
  intro r hr
  have hm : (locForm nb e r.1 (portLocs nb e k), boolToF2 r.2) ∈ globalRows nb e T := by
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨k, Finset.mem_toList.2 (Finset.mem_univ k), ?_⟩)
    exact List.mem_map.2 ⟨r, hr, rfl⟩
  have := globalMap_zero_rows nb e T h _ hm
  rwa [locForm_apply] at this

/-- A zero of the global map takes equal values at identified locations. -/
theorem idLocs_of_globalMap {δ : WireBit nb e → ZMod 2} (h : globalMap nb e T δ = 0) :
    ∀ q ∈ idLocs nb e, closedVal nb e δ q.1 = closedVal nb e δ q.2 := by
  intro q hq
  have hm : (locProj nb e q.1 - locProj nb e q.2, (0 : ZMod 2)) ∈ globalRows nb e T :=
    List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
  have := globalMap_zero_rows nb e T h _ hm
  rw [LinearMap.sub_apply, locProj_apply, locProj_apply] at this
  exact sub_eq_zero.1 this

/-- The local value under the inverse bit-wire equivalence. -/
theorem locVal_symm (δ : WireBit nb e → ZMod 2) (l : Loc nb e) :
    locVal nb bx e ((bitWireEquiv nb bx e).symm δ) () () l = closedVal nb e δ l := by
  rcases l with b | b | b
  · simp [locVal]
    rfl
  · exact (b : Empty).elim
  · exact (b : Empty).elim

/-- The identification indicator under the inverse bit-wire equivalence. -/
theorem idInd_symm (δ : WireBit nb e → ZMod 2) (h : ∀ q ∈ idLocs nb e, closedVal nb e δ q.1 = closedVal nb e δ q.2) :
    PExpr.idInd (K := ZMod 2) μ e ((bitWireEquiv nb bx e).symm δ) () () = 1 :=
  (idInd_eq_one_iff nb bx e _ () ()).2 fun q hq => by rw [locVal_symm, locVal_symm]; exact h q hq

include bx in
open Classical in
/-- **The kernel condition of the effective attachments on the closed paths from the identities of the atoms at bits**
(Lemma 17.27, Clifford summands): when the slots are consistent (`hX`) with the lengths of the ports (`hlen`), the
local rows force the conservation of the current (`hcons`), every occurrence on a closed path conserves its marks
(`hmk`), and at every occurrence on a closed path the local mixed term plus the correction `ξ` at the bits of a
homogeneous solution and the marks of the slots is the effective attachment term (`hpat`), the effective attachment
form of every closed path vanishes on the homogeneous solutions. -/
theorem hker_closed_of_pat (closed : XPath nb e offL → Prop)
    (hX : ∀ k k' v f, (v, none) ∈ occSlots nb e offL k → (v, some f) ∉ occSlots nb e offL k')
    (hlen : ∀ k, (portLocs nb e k).length = (offL (PExpr.atomOf e k)).length)
    (hcons : ∀ k (y : List (ZMod 2)), y.length = (portLocs nb e k).length →
      (∀ r ∈ T.rowsT (PExpr.atomOf e k), listDot r.1 y = 0) →
      Conserves nb (out (PExpr.atomOf e k)) y)
    (hmk : ∀ k, closed (xPathOf nb e offL k) →
      Conserves nb (out (PExpr.atomOf e k)) (slotMarks offL (PExpr.atomOf e k)))
    (hpat : ∀ k, closed (xPathOf nb e offL k) → ∀ y : List (ZMod 2), y.length = (portLocs nb e k).length →
      (∀ r ∈ T.rowsT (PExpr.atomOf e k), listDot r.1 y = 0) →
      atomCut nb (out (PExpr.atomOf e k)) (inp (PExpr.atomOf e k)) y (slotMarks offL (PExpr.atomOf e k)) +
          atomCorr nb ξ (out (PExpr.atomOf e k)) (inp (PExpr.atomOf e k)) y (slotMarks offL (PExpr.atomOf e k)) =
        listDot (attEffRow T (PExpr.atomOf e k)) y) :
    ∀ p, closed p → ∀ δ, globalMap nb e T δ = 0 →
      pathAtt (xPathOf nb e offL) (fun k => locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k)) p δ =
        0 := by
  intro p hp δ hδ
  set X := (bitWireEquiv nb bx e).symm δ with hXdef
  set Y := (bitWireEquiv nb bx e).symm (xShift e offL (fun _ => True) p) with hYdef
  have hXb : ∀ k, PExpr.occVal μ (localBits nb bx) e k X () () = (portLocs nb e k).map (closedVal nb e δ) :=
    fun k => occVal_localBits_symm μ nb bx e k δ
  have hYb : ∀ k, PExpr.occVal μ (localBits nb bx) e k Y () () = (slotMarks offL (PExpr.atomOf e k)).map
      fun c => (if True ∧ xPathOf nb e offL k = p then 1 else 0) * c := fun k => by
    rw [occVal_localBits_symm μ nb bx e k, portBits_xShift hX hlen]
    convert rfl
  have hY1 : ∀ k, xPathOf nb e offL k = p →
      PExpr.occVal μ (localBits nb bx) e k Y () () = slotMarks offL (PExpr.atomOf e k) := fun k hk => by
    rw [hYb k]
    simp [hk]
  have hY0 : ∀ k, xPathOf nb e offL k ≠ p → ∀ c ∈ PExpr.occVal μ (localBits nb bx) e k Y () (), c = 0 :=
    fun k hk => by
      rw [hYb k]
      simp only [hk, and_false, ↓reduceIte]
      exact mem_map_zero_mul
  have hrow := rows_of_globalMap nb e T hδ
  have hSup : (fun a (O : WordIdx (sqDim μ) (out a)) (I : WordIdx (sqDim μ) (inp a)) =>
      decide (SupPair μ nb bx a O I)) = fun a O I =>
        (fun a yc ym => decide (Conserves nb (out a) yc ∧ Conserves nb (out a) ym)) a
          (localBits nb bx a (fstO μ _ O) (fstO μ _ I)) (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
    funext a O I
    simp only [supPair_iff]
  have hgood : WireGood (SupPair μ nb bx) e (pairW μ e X Y) () () := by
    refine wireGood_of (SupPair μ nb bx) e _ () () ?_ fun k => ?_
    · exact idInd_pair μ e X Y () () () ()
        (idInd_symm μ nb bx e δ (idLocs_of_globalMap nb e T hδ))
        (idInd_symm μ nb bx e _ fun q hq => by
          rw [closedVal_xShift, closedVal_xShift, locI_idLocs nb e 1 (noIds nb) q hq])
    · rw [hSup]
      have h := occVal_pair μ nb bx (fun a yc ym => decide (Conserves nb (out a) yc ∧ Conserves nb (out a) ym))
        e k X Y () () () ()
      refine h.trans (decide_eq_true ⟨?_, ?_⟩)
      · rw [hXb]
        exact hcons k _ (List.length_map _) (hrow k)
      · by_cases hk : xPathOf nb e offL k = p
        · rw [hY1 k hk]
          exact hmk k (hk ▸ hp)
        · unfold Conserves
          rw [sum_eq_zero_of_mem fun c hc => hY0 k hk c (List.mem_of_mem_take hc),
            sum_eq_zero_of_mem fun c hc => hY0 k hk c (List.mem_of_mem_drop hc)]
  have hMix : (localMix (qCurOf μ nb bx) (qMarkOf μ nb bx) : ∀ a, WordIdx (sqDim μ) (out a) →
      WordIdx (sqDim μ) (inp a) → ZMod 2) = fun a O I =>
        (fun a yc ym => atomCut nb (out a) (inp a) yc ym) a
          (localBits nb bx a (fstO μ _ O) (fstO μ _ I)) (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
    funext a O I
    exact localMix_eq μ nb bx a O I
  have hTot : (localTot (corrOf μ nb bx ξ) : ∀ a, WordIdx (sqDim μ) (out a) →
      WordIdx (sqDim μ) (inp a) → ZMod 2) = fun a O I =>
        (fun a yc ym => atomCorr nb ξ (out a) (inp a) yc ym) a
          (localBits nb bx a (fstO μ _ O) (fstO μ _ I)) (localBits nb bx a (sndO μ _ O) (sndO μ _ I)) := by
    funext a O I
    exact localTot_eq μ nb bx ξ a O I
  have hloc : ∀ k, PExpr.occVal (sqDim μ) (localMix (qCurOf μ nb bx) (qMarkOf μ nb bx)) e k (pairW μ e X Y) () () +
      PExpr.occVal (sqDim μ) (localTot (corrOf μ nb bx ξ)) e k (pairW μ e X Y) () () =
        if xPathOf nb e offL k = p then locForm nb e (attEffRow T (PExpr.atomOf e k)) (portLocs nb e k) δ else 0 := by
    intro k
    rw [hMix, hTot, occVal_pair μ nb bx _ e k X Y () () () (), occVal_pair μ nb bx _ e k X Y () () () (), hXb]
    by_cases hk : xPathOf nb e offL k = p
    · simp only [hk, ↓reduceIte]
      rw [hY1 k hk, locForm_apply]
      exact hpat k (hk ▸ hp) _ (List.length_map _) (hrow k)
    · simp only [hk, ↓reduceIte]
      rw [wcut_zero_atom, wcorr_zero_atom, add_zero]
      all_goals exact hY0 k hk
  have h0 := mixT_closed (qCurOf μ nb bx) (qMarkOf μ nb bx) (SupPair μ nb bx) (fun _ _ _ h => h.1)
    (fun _ _ _ h => h.2) e _ hgood
  have h1 := sum_localTot_closed (SupPair μ nb bx) (corrOf μ nb bx ξ) e _ hgood
  rw [mixT_eq_sum_occ] at h0
  rw [pathAtt, LinearMap.sum_apply, Finset.sum_filter, ← Finset.sum_congr rfl fun k _ => hloc k,
    Finset.sum_add_distrib, h0, h1, add_zero]

end Kernel

/-- **A row of ones forces conservation** (`hcons` from the parity row): when a homogeneous row has all coefficients
one on the bits, the sums at the output and the input agree. -/
theorem conserves_of_ones (wo : List (Fin n)) (y : List (ZMod 2)) (h : listDot (List.replicate y.length true) y = 0) :
    Conserves nb wo y := by
  have hs : listDot (List.replicate y.length true) y = y.sum := by
    clear h
    induction y with
    | nil => rfl
    | cons c y ih => simp [listDot, List.replicate_succ, ih, boolToF2]
  rw [hs, ← List.take_append_drop (wordBits nb wo) y, List.sum_append] at h
  unfold Conserves
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ h

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
