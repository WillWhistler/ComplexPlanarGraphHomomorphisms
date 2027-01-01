module

public import SymPlGH.Evaluation.Odd.Record.TermEntriesOf
public import SymPlGH.Evaluation.Odd.Record.TypedLines
public import SymPlGH.Evaluation.Odd.Record.Row.RowReach
public import SymPlGH.Even.Direct.Typed.TypedWordTabs

/-!
# The classes at the concatenations of a comb of line words

Lemma 14.36, read in the labelled frame.

When every atom of a comb denotes the typed selected word of a selected word of line letters, read from its left lift
to its right lift (`AtomLine`), the right child of every concatenation of the comb denotes the typed selected word of
the concatenation of the selected words of the atoms it joins, from the left lift of its first atom to the right lift of
the comb (`comb_suffix_line`). The visible classes are closed along selected words of line letters and every such word
carries a class into one class (`WordClasses.word_closed`, `WordClasses.word_congr`, Lemma 14.36); so at a block whose
pair
with the right lift of the comb has a class, the classes are closed along the right child of every concatenation and
congruent along its atom (`combCat_classes`), which is the hypothesis at the concatenations of
`termLaws_blocksEntries`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] {laws : R.Laws} {n : ℕ}
  (T : LiftedLetters R n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (M : MoritaLines R laws)

/-- **An atom denoting a selected word of line letters**: the word is the typed selected word of a selected word of
line letters at the left lift of the atom, and the right lift is the lift after its letters. -/
def AtomLine (e : TermEntry R H) (w : SelWord R) : Prop :=
  ∃ tw : TSel readers, w = T.selWord readers hreaders tw e.2.2 ∧ e.2.1 = wordPerm T.σ (TSel.letters tw) * e.2.2 ∧
    ∀ a ∈ TSel.letters tw, ∀ l, M.isLine (T.lo l a)

/-- **A typed selected word is the selection of its typed word at some slots.** -/
theorem selWord_selectedAt (tw : TSel readers) (l : H) :
    ∃ pos : (j : Fin (T.word (TSel.letters tw) l).length) →
        Fin (R.readerCount ((T.word (TSel.letters tw) l).get j)),
      selectedAt (T.word (TSel.letters tw) l) pos = T.selWord readers hreaders tw l :=
  exists_selectedAt _ _ (T.letters_selWord readers hreaders tw l rfl)

variable {G : Type} {es : List (TermEntry R H)} (P : DecoProgram) {N q : ℕ} (rd : (Fin N → Fin q) → DecoReading R)
  (left : G → R.Perms) (slotOf : (a : Fin R.letters) → ℕ → (Fin N → Fin q) → Fin (R.readerCount a))
  (mem : ℕ → (Fin N → Fin q) → G)

/-- **The words of the atoms of a comb from an atom to the last** denote one selected word of line letters, from the
left
lift of the first of them to the right lift of the comb. -/
theorem comb_suffix_line {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (z : Fin N → Fin q)
    (hchain : ∀ j, j + 1 < as.length → (termEntry as j).2.1 = (termEntry as (j + 1)).2.2)
    (hlast : as ≠ [] → (termEntry as (as.length - 1)).2.1 = ρ)
    (hA : ∀ j < as.length, AtomLine T readers hreaders M (termEntry as j) (termWordOf es P rd left slotOf mem (b + j)
        z)) :
    ∀ m j, j + m + 1 = as.length → ∃ tw : TSel readers,
      ((List.range (m + 1)).map fun s => termWordOf es P rd left slotOf mem (b + j + s) z).flatten =
          T.selWord readers hreaders tw (termEntry as j).2.2 ∧
        ρ = wordPerm T.σ (TSel.letters tw) * (termEntry as j).2.2 ∧ ∀ a ∈ TSel.letters tw, ∀ l, M.isLine (T.lo l a)
  | 0, j, hj => by
      obtain ⟨tw, hw, hr, hl⟩ := hA j (by omega)
      have hne : as ≠ [] := fun h => by rw [h] at hj; simp at hj
      refine ⟨tw, ?_, ?_, hl⟩
      · simp only [zero_add, List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, Nat.add_zero, hw]
      · rw [← hlast hne, show as.length - 1 = j by omega, hr]
  | m + 1, j, hj => by
      obtain ⟨tw, hw, hr, hl⟩ := hA j (by omega)
      obtain ⟨tw', hw', hr', hl'⟩ := comb_suffix_line z hchain hlast hA m (j + 1) (by omega)
      have hc := hchain j (by omega)
      refine ⟨tw ++ tw', ?_, ?_, ?_⟩
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
        have e : ((List.range (m + 1)).map ((fun s => termWordOf es P rd left slotOf mem (b + j + s) z) ∘
            Nat.succ)).flatten = ((List.range (m + 1)).map fun s =>
              termWordOf es P rd left slotOf mem (b + (j + 1) + s) z).flatten := by
          congr 1
          refine List.map_congr_left fun s _ => ?_
          simp only [Function.comp_apply]
          congr 1
          omega
        rw [e, hw', Nat.add_zero, hw, LiftedLetters.selWord_append T readers hreaders tw tw' _ _ (hc.symm.trans hr)]
      · rw [hr', ← hc, hr]
        simp only [TSel.letters, List.map_append, wordPerm_append, mul_assoc]
      · intro a ha
        rw [TSel.letters, List.map_append, List.mem_append] at ha
        rcases ha with ha | ha
        · exact hl a ha
        · exact hl' a ha

/-- **The word of the right child of the concatenation `t` of a comb** is the concatenation of the words of the atoms
from `n - 1 - t` to the last. -/
theorem termWordOf_rightChild {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as)
    (z : Fin N → Fin q) {t : ℕ} (ht : t + 1 < as.length) :
    termWordOf es P rd left slotOf mem (b + as.length + t - 1) z =
      ((List.range (t + 1)).map fun s => termWordOf es P rd left slotOf mem (b + (as.length - 1 - t) + s) z).flatten :=
          by
  rcases t with _ | t
  · simp only [zero_add, List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Nat.add_zero, Nat.sub_zero]
    congr 1
    omega
  · rw [show b + as.length + (t + 1) - 1 = b + as.length + t by omega,
      termWordOf_combCat es P rd left slotOf mem hc z t (by omega)]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    congr 1
    omega

/-- **The word of the root of a comb of atoms** is the concatenation of the words of its atoms. -/
theorem termWordOf_combRoot {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (hne : as ≠ [])
    (z : Fin N → Fin q) :
    termWordOf es P rd left slotOf mem (combRoot b as.length) z =
      ((List.range as.length).map fun s => termWordOf es P rd left slotOf mem (b + s) z).flatten := by
  have hn : 0 < as.length := List.length_pos_of_ne_nil hne
  obtain ⟨m, hm⟩ : ∃ m, as.length = m + 1 := ⟨as.length - 1, by omega⟩
  rcases m with _ | m
  · rw [hm, combRoot, show combLen 1 = 1 from rfl, Nat.add_sub_cancel]
    simp
  · have e : combRoot b as.length = b + as.length + m := by
      rw [combRoot, combLen, ite_eq_right (by omega)]
      omega
    rw [e, termWordOf_combCat es P rd left slotOf mem hc z m (by omega), show m + 2 = as.length by omega]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    congr 1
    omega

/-- **The lifts of the root of a comb of atoms**: the right lift of the comb and the left lift of its first atom, when
the last atom ends at the right lift. -/
theorem termEntry_combRoot {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (hne : as ≠ [])
    (hlast : (termEntry as (as.length - 1)).2.1 = ρ) :
    (termEntry es (combRoot b as.length)).2 = (ρ, (termEntry as 0).2.2) := by
  have hn : 0 < as.length := List.length_pos_of_ne_nil hne
  obtain ⟨m, hm⟩ : ∃ m, as.length = m + 1 := ⟨as.length - 1, by omega⟩
  rcases m with _ | m
  · rw [hm, combRoot, show combLen 1 = 1 from rfl, Nat.add_sub_cancel, ← Nat.add_zero b, hc.atom hn]
    rw [hm] at hlast
    exact Prod.ext hlast rfl
  · have e : combRoot b as.length = b + as.length + m := by
      rw [combRoot, combLen, ite_eq_right (by omega)]
      omega
    rw [e, hc.cat (by omega), combCat, show as.length - 2 - m = 0 by omega]

/-- **The root of a comb of no atom** is the empty word at the right lift. -/
theorem termEntry_combRoot_nil {b : ℕ} {ρ : H} (hc : CombIn es b ρ []) :
    termEntry es (combRoot b ([] : List (TermEntry R H)).length) = (.nil, ρ, ρ) := by
  have h := hc.cases (u := b) le_rfl (by simp [combLen])
  rcases h with ⟨j, hj, -⟩ | ⟨t, ht, -⟩ | ⟨-, -, he⟩
  · simp at hj
  · simp at ht
  · rw [combRoot, show combLen ([] : List (TermEntry R H)).length = 1 from rfl, Nat.add_sub_cancel]
    exact he

variable (VC : WordClasses T M)

/-- **The classes at the concatenations of a comb of line words** (Lemma 14.36): when the pair of the right lift of the
comb and a block has a class, the classes are closed along the right child of every concatenation and congruent along
its atom. -/
theorem combCat_classes {b : ℕ} {ρ : H} {as : List (TermEntry R H)} (hc : CombIn es b ρ as) (z : Fin N → Fin q)
    (hchain : ∀ j, j + 1 < as.length → (termEntry as j).2.1 = (termEntry as (j + 1)).2.2)
    (hlast : as ≠ [] → (termEntry as (as.length - 1)).2.1 = ρ)
    (hA : ∀ j < as.length, AtomLine T readers hreaders M (termEntry as j) (termWordOf es P rd left slotOf mem (b + j)
        z))
    {t : ℕ} (ht : t + 1 < as.length) {c : Fin M.blocks} (hvc : (VC.classOf ρ c).isSome) :
    (∀ d, M.leftOf (termWordOf es P rd left slotOf mem (b + as.length + t - 1) z) c = some d →
        (VC.classOf (termEntry as (as.length - 1 - t)).2.2 d).isSome) ∧
      ∀ c₁ c₂ : Fin M.blocks, VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₁ =
          VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₂ →
        (VC.classOf (termEntry as (as.length - 1 - t)).2.2 c₁).isSome →
        (M.leftOf (termWordOf es P rd left slotOf mem (b + (as.length - 2 - t)) z) c₁).bind
            (VC.classOf (termEntry as (as.length - 2 - t)).2.2) =
          (M.leftOf (termWordOf es P rd left slotOf mem (b + (as.length - 2 - t)) z) c₂).bind
            (VC.classOf (termEntry as (as.length - 2 - t)).2.2) := by
  refine ⟨fun d hd => ?_, fun c₁ c₂ e₁ e₂ => ?_⟩
  · obtain ⟨tw, hw, hr, hl⟩ := comb_suffix_line T readers hreaders M P rd left slotOf mem z hchain hlast hA t
      (as.length - 1 - t) (by omega)
    rw [termWordOf_rightChild P rd left slotOf mem hc z ht, hw] at hd
    obtain ⟨pos, hpos⟩ := selWord_selectedAt T readers hreaders tw (termEntry as (as.length - 1 - t)).2.2
    rw [← hpos] at hd
    exact VC.word_closed _ _ pos (SymPlGH.Record.Direct.word_lines T _ _ hl) c d (by rw [← hr]; exact hvc) hd
  · obtain ⟨tw, hw, hr, hl⟩ := hA (as.length - 2 - t) (by omega)
    have hch := hchain (as.length - 2 - t) (by omega)
    rw [show as.length - 2 - t + 1 = as.length - 1 - t by omega] at hch
    rw [hw]
    obtain ⟨pos, hpos⟩ := selWord_selectedAt T readers hreaders tw (termEntry as (as.length - 2 - t)).2.2
    rw [← hpos]
    rw [← hch, hr] at e₁ e₂
    exact VC.word_congr _ _ pos (SymPlGH.Record.Direct.word_lines T _ _ hl) c₁ c₂ e₁ e₂

end SymPlGH.Evaluation.Odd.Record
