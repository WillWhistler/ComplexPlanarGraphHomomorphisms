module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Encoding.NaturalSizeSum

/-! Binary lengths of cup widths and of their running sum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)

theorem cup_nb_le {n m : ℕ} (h : n ≤ m) : NB.size n ≤ NB.size m :=
  natBitEncoding_size_mono h

theorem cup_nb_add (n m : ℕ) : NB.size (n + m) ≤ NB.size n + NB.size m + 2 :=
  (natBitEncoding_size_add_le n m).trans (by unfold NB; omega)

theorem cup_nb_add_max (n m : ℕ) : NB.size (n + m) ≤ max (NB.size n) (NB.size m) + 1 := by
  simp only [NB, natBitEncoding_size_eq_natSize]
  exact natSize_add_le_max n m

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A single copy of the table pays for the maximum width. Each additional
port can contribute at most one carry bit beyond that maximum. -/
theorem sWLen_cash_le (w : List SItem) :
    NB.size (sWLen Cat ws w) ≤ LNB.size (wordLens (Cat.plusProgram ws)) + swBits.size w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a w ih =>
    have ha : (portWordAt (Cat.plusProgram ws) a).length = (wordLens (Cat.plusProgram ws)).getD a.1 0 := by
      obtain ⟨i,b⟩ := a
      cases b <;> simp [portWordAt, WordNode.dualWord, word_length]
    have hv : NB.size ((wordLens (Cat.plusProgram ws)).getD a.1 0) ≤ LNB.size (wordLens (Cat.plusProgram ws)) :=
      lsize_getD_le _ _
    rw [sWLen, spellW_cons, List.length_append, ha]
    apply (cup_nb_add_max _ _).trans
    simp only [swBits, sWLen, listBitEncoding_size_cons'] at ih ⊢
    omega

theorem sWLen_cash (w : List SItem) :
    NB.size (sWLen Cat ws w) ≤ 4 * (LNB.size (wordLens (Cat.plusProgram ws)) + swBits.size w + 10) := by
  have := sWLen_cash_le Cat ws w
  omega

/-- The same estimate applies at both levels of the list of blocks. -/
theorem sum_sWLen_cash_le (Xs : List (List SItem)) :
    NB.size ((Xs.map (sWLen Cat ws)).sum) ≤
      LNB.size (wordLens (Cat.plusProgram ws)) + (listBitEncoding swBits).size Xs := by
  induction Xs with
  | nil => exact Nat.zero_le _
  | cons X Xs ih =>
    rw [List.map_cons, List.sum_cons, listBitEncoding_size_cons']
    apply (cup_nb_add_max _ _).trans
    have := sWLen_cash_le Cat ws X
    omega

theorem sum_sWLen_cash (Xs : List (List SItem)) :
    NB.size ((Xs.map (sWLen Cat ws)).sum) ≤
      4 * (LNB.size (wordLens (Cat.plusProgram ws)) + (listBitEncoding swBits).size Xs + 10) := by
  have := sum_sWLen_cash_le Cat ws Xs
  omega


end SymPlGH.Paper.Section14Record
