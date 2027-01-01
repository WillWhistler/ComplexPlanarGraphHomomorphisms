module

public import SymPlGH.Evaluation.Odd.Record.TermEntriesOf
public import SymPlGH.Evaluation.Odd.Record.TermEntryLines
public import SymPlGH.Evaluation.Odd.Record.WordTables

/-!
# The words of the entries of a comb as segments of the word of its root

Lemma 14.36 (in its proof, a relabelled table is the pullback of a native support and is
preserved), with Lemma 14.34 and Lemma 12.4, read in the labelled frame.

The atoms of a comb follow one another: each ends at the left lift of the next, and its right lift is its left lift
moved by the permutation of an untyped word of letters. When on the domain the word of the root of the comb is the
selection of the typed word of the comb (`combWord`) at positions whose codes combine under the operation, and the
atoms have fixed lengths there, the word of every entry of the comb is on the domain a segment of the word of the root,
of a fixed shape (`termWordOf_comb_segment`): the selection of a fixed typed word, a segment of the typed word of the
comb, at the positions of the root restricted to the segment (`segPos`, `selectedAt_segPos`), whose codes combine
(`posCode_segPos`). The segment is the typed word of an untyped word from the left lift of the entry, which is the left
lift of that word at the right lift of the entry (`combWord_segment`, `wordPerm_segment`). So the tables of the entries
of the blocks are preserved when the class condition is preserved on the typed words of line letters from a block
satisfying the condition (`termTabs_preserved_of_combs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Positions on a segment of a word -/

section Segments

/-- A slot of a letter cast along an equality of letters. -/
theorem sigma_readerCount_cast {x y : Fin R.letters} (h : x = y) (p : Fin (R.readerCount x)) :
    (⟨y, Fin.cast (congrArg R.readerCount h) p⟩ : Σ a : Fin R.letters, Fin (R.readerCount a)) = ⟨x, p⟩ := by
  subst h
  rfl

/-- The global slot of a slot of a letter cast along an equality of letters. -/
theorem sigma_letterSort_cast {x y : Fin R.letters} (h : x = y) (p : Fin (R.readerCount x)) :
    (⟨R.letterSort y, R.readerSlot y (Fin.cast (congrArg R.readerCount h) p)⟩ : Σ s, Fin (R.slots s)) =
        ⟨R.letterSort x, R.readerSlot x p⟩ := by
  subst h
  rfl

/-- **The positions of a segment of a word**: the word `w` sits in `wF` from the index `a`, and a letter of `w` reads
the slot of the letter of `wF` at its place. -/
def segPos {wF w : List (Fin R.letters)} (a : ℕ)
    (hw : ∀ j (hj : j < w.length), ∃ h : a + j < wF.length, wF[a + j] = w[j])
    (pos : (j : Fin wF.length) → Fin (R.readerCount (wF.get j))) (j : Fin w.length) :
    Fin (R.readerCount (w.get j)) :=
  Fin.cast (congrArg R.readerCount (hw j j.2).2) (pos ⟨a + j, (hw j j.2).1⟩)

/-- **The codes of the positions of a segment are the codes of the positions of the word at their places.** -/
theorem posCode_segPos {q : ℕ} (hq : R.slotWidth ≤ q) {wF w : List (Fin R.letters)} (a : ℕ)
    (hw : ∀ j (hj : j < w.length), ∃ h : a + j < wF.length, wF[a + j] = w[j])
    (pos : (j : Fin wF.length) → Fin (R.readerCount (wF.get j))) (j : Fin w.length) :
    posCode hq w (segPos a hw pos) j = posCode hq wF pos ⟨a + j, (hw j j.2).1⟩ := by
  unfold posCode segPos
  exact congrArg (fun y => Fin.castLE hq (R.globalSlot y)) (sigma_letterSort_cast (hw j j.2).2 _)

/-- **The selection of a word at positions, cut to a segment, is the selection of the segment at its positions.** -/
theorem selectedAt_segPos {wF w : List (Fin R.letters)} (a : ℕ)
    (hw : ∀ j (hj : j < w.length), ∃ h : a + j < wF.length, wF[a + j] = w[j])
    (pos : (j : Fin wF.length) → Fin (R.readerCount (wF.get j))) :
    ((selectedAt wF pos).drop a).take w.length = selectedAt w (segPos a hw pos) := by
  have hl : (((selectedAt wF pos).drop a).take w.length).length = (selectedAt w (segPos a hw pos)).length := by
    simp only [selectedAt, List.length_take, List.length_drop, List.length_ofFn]
    rcases Nat.eq_zero_or_pos w.length with h | h
    · omega
    · have := (hw (w.length - 1) (by omega)).1
      omega
  refine List.ext_getElem hl fun j h₁ h₂ => ?_
  simp only [selectedAt, List.getElem_take, List.getElem_drop, List.getElem_ofFn, segPos]
  exact (sigma_readerCount_cast (hw j (by simpa [selectedAt] using h₂)).2 _).symm

/-- **A word in the middle of a concatenation sits there from the length of the first part.** -/
theorem getElem_of_eq_append_mid {α : Type} {wF A w Rest : List α} (h : wF = A ++ (w ++ Rest)) :
    ∀ j (hj : j < w.length), ∃ h' : A.length + j < wF.length, wF[A.length + j] = w[j] := by
  subst h
  intro j hj
  refine ⟨by simp only [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hj

end Segments

/-! ## Concatenations over ranges -/

section Ranges

/-- **The concatenation over a range splits at two indices.** -/
theorem flatten_map_range_split {α : Type} (f : ℕ → List α) {s e n : ℕ} (hse : s ≤ e) (hen : e ≤ n) :
    ((List.range n).map f).flatten = ((List.range s).map f).flatten ++
      (((List.range' s (e - s)).map f).flatten ++ ((List.range' e (n - e)).map f).flatten) := by
  have h₁ : List.range' s (e - s) ++ List.range' e (n - e) = List.range' s (n - s) := by
    have := @List.range'_append_1 s (e - s) (n - e)
    rwa [show s + (e - s) = e by omega, show e - s + (n - e) = n - s by omega] at this
  have h₂ : List.range s ++ List.range' s (n - s) = List.range n := by
    have := @List.range'_append_1 0 s (n - s)
    rwa [← List.range_eq_range', Nat.zero_add, show s + (n - s) = n by omega, ← List.range_eq_range'] at this
  rw [← h₂, ← h₁, List.map_append, List.map_append, List.flatten_append, List.flatten_append]

/-- Concatenations of lists of the same lengths have the same length. -/
theorem length_flatten_map_congr {α β : Type} (f : ℕ → List α) (g : ℕ → List β) :
    ∀ l : List ℕ, (∀ j ∈ l, (f j).length = (g j).length) → ((l.map f).flatten).length = ((l.map g).flatten).length
  | [], _ => rfl
  | j :: l, h => by
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      rw [h j List.mem_cons_self, length_flatten_map_congr f g l fun i hi => h i (List.mem_cons_of_mem j hi)]

end Ranges

/-! ## The typed word of a comb -/

section CombWord

variable {laws : R.Laws} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The typed word of a comb**: the typed words of the untyped words `U j` of its atoms, each from the left lift of
its atom. -/
def combWord (U : ℕ → List (Fin n)) (as : List (TermEntry R H)) : List (Fin R.letters) :=
  ((List.range as.length).map fun j => T.word (U j) (termEntry as j).2.2).flatten

variable {U : ℕ → List (Fin n)} {as : List (TermEntry R H)}
  (hright : ∀ j < as.length, (termEntry as j).2.1 = wordPerm T.σ (U j) * (termEntry as j).2.2)
  (hchain : ∀ j, j + 1 < as.length → (termEntry as j).2.1 = (termEntry as (j + 1)).2.2)

include hright hchain in
/-- **The typed words of consecutive atoms are the typed word of their untyped words from the first left lift.** -/
theorem combWord_segment : ∀ m s, s + m ≤ as.length →
    ((List.range' s m).map fun j => T.word (U j) (termEntry as j).2.2).flatten =
      T.word ((List.range' s m).map U).flatten (termEntry as s).2.2
  | 0, _, _ => rfl
  | 1, s, _ => by simp
  | m + 2, s, h => by
      rw [List.range'_succ, List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons, T.word_append,
        combWord_segment (m + 1) (s + 1) (by omega), ← hchain s (by omega), hright s (by omega)]

include hright hchain in
/-- **The right lift of the last of consecutive atoms** is the first left lift moved by the permutation of their
untyped words. -/
theorem wordPerm_segment : ∀ m s, s + m + 1 ≤ as.length →
    wordPerm T.σ ((List.range' s (m + 1)).map U).flatten * (termEntry as s).2.2 = (termEntry as (s + m)).2.1
  | 0, s, h => by
      rw [show (List.range' s (0 + 1)).map U = [U s] by simp]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Nat.add_zero]
      exact (hright s (by omega)).symm
  | m + 1, s, h => by
      rw [List.range'_succ, List.map_cons, List.flatten_cons, wordPerm_append, mul_assoc, ← hright s (by omega),
        hchain s (by omega), wordPerm_segment m (s + 1) (by omega), show s + 1 + m = s + (m + 1) by omega]

end CombWord

/-! ## The entries of a comb as segments of its root -/

section Entries

variable {laws : R.Laws} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws}
  (VC : WordClasses T M) {G : Type} {es : List (TermEntry R H)} (P : DecoProgram) {N q : ℕ}
  (rd : (Fin N → Fin q) → DecoReading R) (left : G → R.Perms)
  (slotOf : (a : Fin R.letters) → ℕ → (Fin N → Fin q) → Fin (R.readerCount a)) (mem : ℕ → (Fin N → Fin q) → G)
  (D : (Fin N → Fin q) → Prop)

set_option quotPrecheck false in
/-- The word of an entry at a tuple. -/
local notation "TW" => termWordOf es P rd left slotOf mem

/-- **The table of an entry whose word is a segment of a selection is preserved** (the proof of Lemma 14.36): on the
domain the word of the entry is the segment, from the length of `A`, of a word that is the selection of `A ++ (w ++
Rest)` at positions whose codes combine, with `w` the typed word of an untyped word from the left lift `lf`, and the
class condition is preserved on the codes of the positions of `w` (`selTab_preserved`). -/
theorem entry_preserved_of_segment {op : Fin q → Fin q → Fin q → Fin q} (hDom : PreservesRelation op D)
    (hq : R.slotWidth ≤ q) [R.PrincipalReaders] (Wu root : (Fin N → Fin q) → SelWord R) (lf : H) (c : Fin M.blocks)
        (K : Fin VC.classes)
    (W' : List (Fin n)) {CW A Rest : List (Fin R.letters)} (hCW : CW = A ++ (T.word W' lf ++ Rest))
    (posF : (Fin N → Fin q) → (j : Fin CW.length) → Fin (R.readerCount (CW.get j)))
    (hroot : ∀ z, D z → root z = selectedAt CW (posF z))
    (hseg : ∀ z, D z → Wu z = ((root z).drop A.length).take W'.length)
    (hposF : ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
      posCode hq CW (posF fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
        op (posCode hq CW (posF z₁) j) (posCode hq CW (posF z₂) j) (posCode hq CW (posF z₃) j))
    (htest : PreservesRelation op fun t : Fin (T.word W' lf).length → Fin q =>
      ∃ pos, t = posCode hq (T.word W' lf) pos ∧
        (M.leftOf (selectedAt (T.word W' lf) pos) c).bind (VC.classOf lf) = some K) :
    PreservesRelation op fun z => D z ∧ (M.leftOf (Wu z) c).bind (VC.classOf lf) = some K := by
  have hw := getElem_of_eq_append_mid hCW
  refine selTab_preserved VC D hDom hq Wu lf c K (T.word W' lf) (fun z => segPos A.length hw (posF z))
    (fun z hz => ?_) (fun z₁ z₂ z₃ d₁ d₂ d₃ j => ?_) htest
  · rw [hseg z hz, hroot z hz, ← T.length_word W' lf]
    exact selectedAt_segPos A.length hw (posF z)
  · simp only [posCode_segPos hq A.length hw]
    exact hposF z₁ z₂ z₃ d₁ d₂ d₃ _

/-- **The class test at a typed word from a left lift**, from the class test at the left lift of the word at a right
lift, when the two lifts agree. -/
theorem classTest_of_leftLift {op : Fin q → Fin q → Fin q → Fin q} (hq : R.slotWidth ≤ q) (W' : List (Fin n))
    (ρ' lf : H) (hl : leftLift T.σ W' ρ' = lf) (c : Fin M.blocks) (K : Fin VC.classes)
    (h : PreservesRelation op fun t : Fin (T.word W' (leftLift T.σ W' ρ')).length → Fin q =>
      ∃ pos, t = posCode hq (T.word W' (leftLift T.σ W' ρ')) pos ∧
        (M.leftOf (selectedAt (T.word W' (leftLift T.σ W' ρ')) pos) c).bind
          (VC.classOf (leftLift T.σ W' ρ')) = some K) :
    PreservesRelation op fun t : Fin (T.word W' lf).length → Fin q =>
      ∃ pos, t = posCode hq (T.word W' lf) pos ∧
        (M.leftOf (selectedAt (T.word W' lf) pos) c).bind (VC.classOf lf) = some K := by
  subst hl
  exact h

/-- **The words of consecutive atoms of a comb are a segment of the word of its root** (Section 12): on the
domain, when the atoms have the lengths of the untyped words `U j`, the concatenation of the words of the atoms from
`s` to `s + m` is the segment of the word of the root from the length of the typed words of the atoms before `s`, of
the length of their untyped words. -/
theorem termWordOf_comb_segment {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (hne : as ≠ [])
    (U : ℕ → List (Fin n)) (hlen : ∀ j < as.length, ∀ z, D z → (TW (b + j) z).length = (U j).length)
    {s m : ℕ} (hsm : s + m ≤ as.length) {z : Fin N → Fin q} (hz : D z) :
    ((List.range' s m).map fun j => TW (b + j) z).flatten =
      ((TW (combRoot b as.length) z).drop
          ((List.range s).map fun j => T.word (U j) (termEntry as j).2.2).flatten.length).take
        ((List.range' s m).map U).flatten.length := by
  rw [termWordOf_combRoot P rd left slotOf mem hc hne z,
    flatten_map_range_split (fun j => TW (b + j) z) (Nat.le_add_right s m) hsm, Nat.add_sub_cancel_left]
  have hA : ((List.range s).map fun j => TW (b + j) z).flatten.length =
      ((List.range s).map fun j => T.word (U j) (termEntry as j).2.2).flatten.length :=
    length_flatten_map_congr _ _ _ fun j hj => by
      rw [hlen j (by rw [List.mem_range] at hj; omega) z hz, T.length_word]
  have hM : ((List.range' s m).map fun j => TW (b + j) z).flatten.length = ((List.range' s m).map U).flatten.length :=
    length_flatten_map_congr _ _ _ fun j hj => by
      rw [hlen j (by rw [List.mem_range'_1] at hj; omega) z hz]
  rw [← hA, List.drop_left, ← hM, List.take_left]

/-- **The words of the entries of a comb from consecutive atoms** (Lemma 14.37): an atom is the concatenation of
itself, a concatenation of the comb the concatenation of the atoms from `n - 2 - t` to the last. -/
theorem termWordOf_comb_entry {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (z : Fin N → Fin q) :
    (∀ j < as.length, TW (b + j) z = ((List.range' j 1).map fun i => TW (b + i) z).flatten) ∧
      ∀ t, t + 1 < as.length → TW (b + as.length + t) z =
        ((List.range' (as.length - 2 - t) (t + 2)).map fun i => TW (b + i) z).flatten := by
  refine ⟨fun j _ => by simp, fun t ht => ?_⟩
  rw [termWordOf_combCat es P rd left slotOf mem hc z t ht, List.range'_eq_map_range, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.add_assoc]

end Entries

/-! ## The tables of the entries of the blocks -/

section Blocks

variable {laws : R.Laws} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws}
  (VC : WordClasses T M) {G : Type} (bs : List (Option (TermBlock R H))) (P : DecoProgram) {N q : ℕ}
  (rd : (Fin N → Fin q) → DecoReading R) (left : G → R.Perms)
  (slotOf : (a : Fin R.letters) → ℕ → (Fin N → Fin q) → Fin (R.readerCount a)) (mem : ℕ → (Fin N → Fin q) → G)
  (D : (Fin N → Fin q) → Prop) (ok : H → Fin M.blocks → Bool)

set_option quotPrecheck false in
/-- The word of an entry of the blocks at a tuple. -/
local notation "TW" => termWordOf (blocksEntries bs) P rd left slotOf mem

/-- **The data of a comb at its root**: untyped words of its atoms whose permutations move the left lift of every
atom to its right lift, the atoms following one another to the right lift of the comb, of the lengths of those words on
the domain, the typed word of the comb of line letters, and on the domain the word of the root the selection of the
typed word of the comb at positions whose codes combine under the operation. -/
def CombAtRoot (T : LiftedLetters R n H) (M : MoritaLines R laws) (hq : R.slotWidth ≤ q)
    (op : Fin q → Fin q → Fin q → Fin q) (b : ℕ) (ρ : H)
    (as : List (TermEntry R H)) : Prop :=
  ∃ U : ℕ → List (Fin n),
    (∀ j < as.length, (termEntry as j).2.1 = wordPerm T.σ (U j) * (termEntry as j).2.2) ∧
    (∀ j, j + 1 < as.length → (termEntry as j).2.1 = (termEntry as (j + 1)).2.2) ∧
    (termEntry as (as.length - 1)).2.1 = ρ ∧
    (∀ j < as.length, ∀ z, D z → (TW (b + j) z).length = (U j).length) ∧
    (∀ y ∈ combWord T U as, M.isLine y) ∧
    ∃ posF : (Fin N → Fin q) → (j : Fin (combWord T U as).length) →
        Fin (R.readerCount ((combWord T U as).get j)),
      (∀ z, D z → TW (combRoot b as.length) z = selectedAt (combWord T U as) (posF z)) ∧
      ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
        posCode hq (combWord T U as) (posF fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
          op (posCode hq (combWord T U as) (posF z₁) j) (posCode hq (combWord T U as) (posF z₂) j)
            (posCode hq (combWord T U as) (posF z₃) j)

/-- **The table of the consecutive atoms of a comb is preserved** (the proof of Lemma 14.36): at the data of the comb at
its root, the concatenation of the words of the atoms from `s` to `s + m + 1` is on the domain the selection of the
typed word of their untyped words from the left lift of the first of them, a segment of the typed word of the comb, at
the positions of the root there; the class condition is read at the left lift of those untyped words at the right lift
of the last atom. -/
theorem comb_segment_preserved [R.PrincipalReaders] {op : Fin q → Fin q → Fin q → Fin q} (hDom : PreservesRelation op D)
    (hq : R.slotWidth ≤ q)
    (htestR : ∀ (W' : List (Fin n)) (ρ' : H) (c : Fin M.blocks) (K : Fin VC.classes), ok ρ' c = true →
      (∀ y ∈ T.word W' (leftLift T.σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin (T.word W' (leftLift T.σ W' ρ')).length → Fin q =>
        ∃ pos, t = posCode hq (T.word W' (leftLift T.σ W' ρ')) pos ∧
          (M.leftOf (selectedAt (T.word W' (leftLift T.σ W' ρ')) pos) c).bind
            (VC.classOf (leftLift T.σ W' ρ')) = some K)
    {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn (blocksEntries bs) b ρ as)
    (hroot : CombAtRoot bs P rd left slotOf mem D T M hq op b ρ as) {s m : ℕ} (hsm : s + m + 1 ≤ as.length)
    (Wu : (Fin N → Fin q) → SelWord R)
    (hWu : ∀ z, D z → Wu z = ((List.range' s (m + 1)).map fun i => TW (b + i) z).flatten)
    (c : Fin M.blocks) (K : Fin VC.classes) (hok : ok (termEntry as (s + m)).2.1 c = true) :
    PreservesRelation op fun z => D z ∧
      (M.leftOf (Wu z) c).bind (VC.classOf (termEntry as s).2.2) = some K := by
  obtain ⟨U, hright, hchain, -, hlen, hline, posF, hposR, hposF⟩ := hroot
  have hne : as ≠ [] := fun h => by rw [h] at hsm; simp at hsm
  set W' := ((List.range' s (m + 1)).map U).flatten with hW'
  have hseg := combWord_segment T hright hchain (m + 1) s (by omega)
  have hCW : combWord T U as = ((List.range s).map fun j => T.word (U j) (termEntry as j).2.2).flatten ++
      (T.word W' (termEntry as s).2.2 ++
        ((List.range' (s + (m + 1)) (as.length - (s + (m + 1)))).map fun j =>
          T.word (U j) (termEntry as j).2.2).flatten) := by
    rw [combWord, flatten_map_range_split (fun j => T.word (U j) (termEntry as j).2.2) (Nat.le_add_right s (m + 1))
      (by omega), Nat.add_sub_cancel_left, hseg]
  have hl : leftLift T.σ W' (termEntry as (s + m)).2.1 = (termEntry as s).2.2 := by
    rw [← wordPerm_segment T hright hchain m s hsm, leftLift, inv_mul_cancel_left]
  refine entry_preserved_of_segment VC D hDom hq Wu (TW (combRoot b as.length)) (termEntry as s).2.2 c K W' hCW posF
    hposR (fun z hz => ?_) hposF (classTest_of_leftLift VC hq W' _ _ hl c K (htestR W' _ c K hok ?_))
  · rw [hWu z hz]
    exact termWordOf_comb_segment P rd left slotOf mem D hc hne U hlen (by omega) hz
  · rw [hl]
    intro y hy
    exact hline y (by rw [hCW]; exact List.mem_append_right _ (List.mem_append_left _ hy))

/-- **The tables of the entries of the blocks are preserved** (the proof of Lemma 14.36; the hypothesis `hpres` of the
facts of the fold at the term tables): when the operation preserves the domain, every comb of the blocks has its data at
its root, and the class condition is preserved on the typed words of line letters from a block satisfying the
condition (`routeWordClassTestR` at the route), the word of every entry is on the domain a segment of the word of the
root of its comb at the positions of the root (`comb_segment_preserved`), and the empty word is constant. -/
theorem termTabs_preserved_of_combs [R.PrincipalReaders] {op : Fin q → Fin q → Fin q → Fin q} (hDom :
    PreservesRelation op D)
    (hq : R.slotWidth ≤ q)
    (htestR : ∀ (W' : List (Fin n)) (ρ' : H) (c : Fin M.blocks) (K : Fin VC.classes), ok ρ' c = true →
      (∀ y ∈ T.word W' (leftLift T.σ W' ρ'), M.isLine y) →
      PreservesRelation op fun t : Fin (T.word W' (leftLift T.σ W' ρ')).length → Fin q =>
        ∃ pos, t = posCode hq (T.word W' (leftLift T.σ W' ρ')) pos ∧
          (M.leftOf (selectedAt (T.word W' (leftLift T.σ W' ρ')) pos) c).bind
            (VC.classOf (leftLift T.σ W' ρ')) = some K)
    (hcomb : ∀ b ρ as, BlockComb bs b ρ as → as ≠ [] → CombAtRoot bs P rd left slotOf mem D T M hq op b ρ as) :
    ∀ u < (blocksEntries bs).length, ∀ c K, ok (termEntry (blocksEntries bs) u).2.1 c = true →
      PreservesRelation op fun z => D z ∧
        (M.leftOf (TW u z) c).bind (VC.classOf (termEntry (blocksEntries bs) u).2.2) = some K := by
  intro u hu c K hok
  obtain ⟨b, ρ, as, hbc, hc, ⟨j, hj, rfl, he⟩ | ⟨t, ht, rfl, he⟩ | ⟨rfl, rfl, he⟩⟩ := exists_blockComb_cases bs hu
  · have hne : as ≠ [] := fun h => by rw [h] at hj; simp at hj
    rw [he] at hok ⊢
    exact comb_segment_preserved VC bs P rd left slotOf mem D ok hDom hq htestR hc (hcomb b ρ as hbc hne)
      (s := j) (m := 0) (by omega) (TW (b + j))
      (fun z _ => (termWordOf_comb_entry P rd left slotOf mem hc z).1 j hj) c K
      (by simpa using hok)
  · have hne : as ≠ [] := fun h => by rw [h] at ht; simp at ht
    obtain ⟨-, -, -, hlast, -⟩ := hcomb b ρ as hbc hne
    rw [he] at hok ⊢
    refine comb_segment_preserved VC bs P rd left slotOf mem D ok hDom hq htestR hc (hcomb b ρ as hbc hne)
      (s := as.length - 2 - t) (m := t + 1) (by omega) (TW (b + as.length + t))
      (fun z _ => (termWordOf_comb_entry P rd left slotOf mem hc z).2 t ht) c K ?_
    rw [show as.length - 2 - t + (t + 1) = as.length - 1 by omega, hlast]
    exact hok
  · rw [he] at hok ⊢
    have h0 : ∀ z, TW u z = [] := fun z =>
      termWordOf_nil (blocksEntries bs) P rd left slotOf mem (by rw [he]) z
    rintro z₁ z₂ z₃ ⟨d₁, h₁⟩ ⟨d₂, -⟩ ⟨d₃, -⟩
    refine ⟨hDom _ _ _ d₁ d₂ d₃, ?_⟩
    rw [h0] at h₁ ⊢
    exact h₁

end Blocks

end SymPlGH.Evaluation.Odd.Record
