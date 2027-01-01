module

public import SymPlGH.Paper.Section14RecordProgramClearToks
public import SymPlGH.Paper.Section14RecordProgramLeafFace

/-!
# The sectors of a cleared tree, by machines (proof of Theorem 14.10, `Clearing`)

The contour of the chains with their gaps is the tokens of each chain followed by the gap after it (`chainToks_eq`).
Every token other than a corner leaf lies in the sector numbered by the corner leaves before it (`secTags_eq`), and
the sector `j` is the list of those tokens numbered `j` (`splitCorners_getD`). The cups of a sector are read at the
letters of the items before them (`secCups_eq`). Each of these is a machine on the tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run eqP eqP_run flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run takeP takeP_run filterWithProgram filterWithProgram_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run addP addP_run singleProgram singleProgram_run
  subP subP_run)

/-! ## The contour of the chains -/

/-- **The contour of the chains with their gaps**, chain by chain. -/
theorem chainToks_eq : ∀ (ch : List RTree) (gp : List (Option ℕ)), chainToks ch gp =
    (List.range ch.length).flatMap fun i => (ch.getD i (.equality .nil)).toks ++
      if i + 1 < ch.length ∧ i < gp.length then [CTok.gap (gp.getD i none)] else []
  | [], _ => rfl
  | [c], _ => by simp [chainToks]
  | c :: c' :: cs, gp => by
    have ih := chainToks_eq (c' :: cs)
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rcases gp with _ | ⟨g, gs⟩
    · rw [chainToks, ih []]
      simp
    · rw [chainToks, ih gs]
      simp only [List.getD_cons_zero, List.length_cons, List.getD_cons_succ]
      simp

/-! ## Sectors -/

/-- A corner leaf. -/
def CTok.isCorner : CTok → Bool
  | .corner _ => true
  | _ => false

/-- **The tokens other than corner leaves, each with its sector**, from the sector `n`. -/
def secTags : List CTok → ℕ → List (ℕ × CTok)
  | [], _ => []
  | t :: rest, n => if t.isCorner then secTags rest (n + 1) else (n, t) :: secTags rest n

theorem cdSplitCorners_ne_nil : ∀ l : List CTok, splitCorners l ≠ []
  | [] => by simp [splitCorners]
  | .corner _ :: rest => by simp [splitCorners]
  | .item it :: rest => by
    simp only [splitCorners]
    rcases splitCorners rest with _ | ⟨s, ss⟩ <;> simp
  | .gap g :: rest => by
    simp only [splitCorners]
    rcases splitCorners rest with _ | ⟨s, ss⟩ <;> simp

theorem secTags_shift : ∀ (l : List CTok) (n : ℕ), secTags l n = (secTags l 0).map fun p => (p.1 + n, p.2)
  | [], _ => rfl
  | t :: rest, n => by
    simp only [secTags]
    rw [secTags_shift rest (n + 1), secTags_shift rest 1, secTags_shift rest n]
    split_ifs <;> simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 n]

/-- The tokens of a sector from the tagged tokens. -/
def secOf (tags : List (ℕ × CTok)) (j : ℕ) : List CTok := (tags.filter fun p => p.1 == j).map Prod.snd

theorem secOf_shift (tags : List (ℕ × CTok)) (j : ℕ) :
    secOf (tags.map fun p => (p.1 + 1, p.2)) (j + 1) = secOf tags j := by
  simp [secOf, List.filter_map, Function.comp_def]

theorem secOf_shift_zero (tags : List (ℕ × CTok)) : secOf (tags.map fun p => (p.1 + 1, p.2)) 0 = [] := by
  simp [secOf, List.filter_map, Function.comp_def]

/-- **The sectors of a contour** are the tokens of each sector. -/
theorem splitCorners_getD : ∀ (l : List CTok) (j : ℕ), (splitCorners l).getD j [] = secOf (secTags l 0) j
  | [], j => by cases j <;> simp [splitCorners, secTags, secOf]
  | .corner c :: rest, j => by
    simp only [splitCorners, secTags, CTok.isCorner, if_true]
    rw [secTags_shift rest 1]
    rcases j with _ | j
    · simp [secOf_shift_zero]
    · rw [List.getD_cons_succ, splitCorners_getD rest j, secOf_shift]
  | .item it :: rest, j => by
    have hne := cdSplitCorners_ne_nil rest
    have ih := splitCorners_getD rest
    simp only [splitCorners, secTags, CTok.isCorner, Bool.false_eq_true, if_false]
    rcases e : splitCorners rest with _ | ⟨s, ss⟩
    · exact absurd e hne
    · simp only
      rw [e] at ih
      rcases j with _ | j
      · have := ih 0
        simp only [List.getD_cons_zero] at this
        simp [secOf, this]
      · have := ih (j + 1)
        simp only [List.getD_cons_succ] at this
        rw [List.getD_cons_succ, this]
        simp [secOf]
  | .gap g :: rest, j => by
    have hne := cdSplitCorners_ne_nil rest
    have ih := splitCorners_getD rest
    simp only [splitCorners, secTags, CTok.isCorner, Bool.false_eq_true, if_false]
    rcases e : splitCorners rest with _ | ⟨s, ss⟩
    · exact absurd e hne
    · simp only
      rw [e] at ih
      rcases j with _ | j
      · have := ih 0
        simp only [List.getD_cons_zero] at this
        simp [secOf, this]
      · have := ih (j + 1)
        simp only [List.getD_cons_succ] at this
        rw [List.getD_cons_succ, this]
        simp [secOf]

/-- **The number of sectors** is one more than the corner leaves. -/
theorem splitCorners_length : ∀ l : List CTok, (splitCorners l).length = (l.filter CTok.isCorner).length + 1
  | [] => rfl
  | .corner c :: rest => by
    rw [splitCorners, List.length_cons, splitCorners_length rest]; simp [List.filter_cons, CTok.isCorner]
  | .item it :: rest => by
    have := splitCorners_length rest
    simp only [splitCorners, List.filter_cons, CTok.isCorner, Bool.false_eq_true, if_false]
    rcases e : splitCorners rest with _ | ⟨s, ss⟩
    · exact absurd e (cdSplitCorners_ne_nil rest)
    · rw [e] at this; simpa using this
  | .gap g :: rest => by
    have := splitCorners_length rest
    simp only [splitCorners, List.filter_cons, CTok.isCorner, Bool.false_eq_true, if_false]
    rcases e : splitCorners rest with _ | ⟨s, ss⟩
    · exact absurd e (cdSplitCorners_ne_nil rest)
    · rw [e] at this; simpa using this

theorem mapIdx_pair_cons {α : Type} (a : α) (l : List α) :
    ((a :: l).mapIdx fun k t => (k, t)) = (0, a) :: (l.mapIdx fun k t => (k, t)).map fun p => (p.1 + 1, p.2) := by
  rw [List.mapIdx_cons]
  congr 1
  apply List.ext_getElem (by simp); intro n h₁ h₂; simp

/-- **The tagged tokens in closed form**: every token other than a corner leaf with the corner leaves before it. -/
theorem secTags_eq : ∀ (l : List CTok) (n : ℕ), secTags l n = (l.mapIdx fun k t => (k, t)).filterMap fun p =>
    if p.2.isCorner then none else some (((l.take p.1).filter CTok.isCorner).length + n, p.2)
  | [], _ => rfl
  | t :: rest, n => by
    rw [mapIdx_pair_cons, List.filterMap_cons, List.filterMap_map]
    cases h : t.isCorner
    · simp only [secTags, h, Bool.false_eq_true, if_false, List.take_zero, List.filter_nil, List.length_nil,
        Nat.zero_add]
      rw [secTags_eq rest n]
      congr 1
      congr 1
      funext p
      simp [Function.comp_def, List.take_succ_cons, List.filter_cons, h]
    · simp only [secTags, h, if_true]
      rw [secTags_eq rest (n + 1)]
      congr 1
      funext p
      simp only [Function.comp_def, List.take_succ_cons, List.filter_cons, h, if_true, List.length_cons]
      split_ifs <;> simp only [Option.some.injEq, Prod.mk.injEq, and_true] <;> omega

end SymPlGH.Paper.Section14Record
