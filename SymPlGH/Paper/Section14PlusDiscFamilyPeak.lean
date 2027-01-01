module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace
public import SymPlGH.Paper.Section14PlusDiscFamilyFold

/-! Bounds on token sizes for symbolic insertion of a cup in Lemma 14.36. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


/-- The largest token size excluding the spelled front length. -/
def peakTokens (ts : List (DTok P)) : ℕ := payMax (some ts)

theorem peakTokens_nil : peakTokens (P := P) [] = 0 := rfl

theorem peakTokens_cons (t : DTok P) (ts : List (DTok P)) :
    peakTokens (t :: ts) = max ((dtokBits P).size (zeroLen t)) (peakTokens ts) := rfl

theorem peakTokens_append (ts us : List (DTok P)) :
    peakTokens (ts ++ us) = max (peakTokens ts) (peakTokens us) := by
  induction ts with
  | nil => simp [peakTokens_nil]
  | cons t ts ih => rw [List.cons_append, peakTokens_cons, ih, peakTokens_cons, max_assoc]

theorem peakTokens_le_sum (ts : List (DTok P)) : peakTokens ts ≤ paySum (some ts) := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [peakTokens_cons]
    change _ ≤ (dtokBits P).size (zeroLen t) + paySum (some ts)
    omega

theorem zeroLen_tag_size (a : ℕ) (v : List (List SItem)) (r : Option (SPiece P))
    (l : List (CExpr P.R.signature)) (m : ℕ) :
    (dtokBits P).size (zeroLen (a, v, r, l, m)) =
      2 * NB.size a + 4 + NB.size 0 + 2 * (listBitEncoding swBits).size v
        + 2 * (optionBitEncoding (spieceBits P)).size r +
          2 * (listBitEncoding (compressBits (S := P.R.signature))).size l := by
  simp only [zeroLen, dtokBits, prodBitEncoding_size]
  omega

theorem peakTags : NB.size 0 ≤ 20 ∧ NB.size 1 ≤ 20 ∧ NB.size 2 ≤ 20 ∧ NB.size 3 ≤ 20 ∧ NB.size 4 ≤ 20 ∧
    NB.size 5 ≤ 20 ∧ NB.size 6 ≤ 20 ∧ NB.size 7 ≤ 20 ∧ NB.size 8 ≤ 20 ∧ NB.size 9 ≤ 20 ∧
    NB.size 10 ≤ 20 ∧ NB.size 11 ≤ 20 ∧ NB.size 12 ≤ 20 := by decide


end SymPlGH.Paper.Section14Record
