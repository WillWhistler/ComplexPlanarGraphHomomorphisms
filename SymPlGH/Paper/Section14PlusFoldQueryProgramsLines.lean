module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsOffsets

/-!
# The letters of the nodes read as line letters (proof of Lemma 14.36)

The data of the strings read a line letter at every node of the program. The letter of a node is kept when it is a
line letter, and replaced by a fixed line letter otherwise (`lineLetter`); at a node whose letter is a line letter the
letter is unchanged (`lineLetter_of`), and every letter read is a line letter (`lineLetter_isLine`). As a program it is
one finite table after the program of the letters (`lineLetterP`, `lineLetterP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

attribute [local instance] Classical.propDecidable

variable {n : ℕ} (line : Fin n → Prop) (a₀ : Fin n)

/-- **The line letter of a letter**: the letter when it is a line letter, the fixed letter `a₀` otherwise. -/
def lineLetter (a : Fin n) : Fin n := if line a then a else a₀

theorem lineLetter_of {a : Fin n} (h : line a) : lineLetter line a₀ a = a := by simp [lineLetter, h]

theorem lineLetter_isLine (h₀ : line a₀) (a : Fin n) : line (lineLetter line a₀ a) := by
  unfold lineLetter
  split_ifs with h
  · exact h
  · exact h₀

variable {I : Type} {eI : BitEncoding I} (letterP : Program (I × ℕ) (Fin n) (prodBitEncoding eI NB) (finBitEncoding n))

/-- **The line letters of the nodes**, as a program: one finite table after the letters. -/
def lineLetterP : Program (I × ℕ) (Fin n) (prodBitEncoding eI NB) (finBitEncoding n) :=
  (ofFiniteDomain (finBitEncoding n) (finBitEncoding n) (lineLetter line a₀)).comp letterP

theorem lineLetterP_run (z : I × ℕ) : (lineLetterP line a₀ letterP).run z = lineLetter line a₀ (letterP.run z) := by
  simp [lineLetterP]

end SymPlGH.Paper.Section14Record
