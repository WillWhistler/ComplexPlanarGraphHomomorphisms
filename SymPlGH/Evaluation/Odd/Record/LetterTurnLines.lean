module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The cups and caps of the letters on line letters

Lemma 13.23 (the letters read as lines), Section 12 (the word handles read the cups and caps of the letters on lines).

Over a record datum the genuine cup of a letter is a line expression exactly when the datum letter and its dual are
line letters (`lineExpr_letterCupOf_iff`), and so is the genuine cap (`lineExpr_letterCapOf_iff`): the cup and cap
coupons carry the letter and its dual and nothing else. When the line letters are closed under the dual, the cups and
caps of a line letter and of its dual are line expressions (`lineExpr_letterCupOf_of_dual`,
`lineExpr_letterCapOf_of_dual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (Letter dualLetter letterCupOf letterCapOf datumCup datumCap datumCup_input
  datumCup_output datumCap_input datumCap_output)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (M : MoritaLines R laws)
  (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))

/-- **The cup of a letter is a line expression exactly when the letter and its dual are line letters.** -/
theorem lineExpr_letterCupOf_iff (a : Letter) :
    LineExpr M (letterCupOf lo hdual a) ↔ M.isLine (lo a) ∧ M.isLine (R.dual (lo a)) := by
  unfold letterCupOf
  rw [lineExpr_castTarget' _ _, lineExpr_castSource' _ _]
  change (∀ b ∈ R.signature.input (datumCup R (lo a)) ++ R.signature.output (datumCup R (lo a)), M.isLine b) ↔ _
  rw [datumCup_input, datumCup_output]
  simp

/-- **The cap of a letter is a line expression exactly when the letter and its dual are line letters.** -/
theorem lineExpr_letterCapOf_iff (a : Letter) :
    LineExpr M (letterCapOf lo hdual a) ↔ M.isLine (R.dual (lo a)) ∧ M.isLine (lo a) := by
  unfold letterCapOf
  rw [lineExpr_castTarget' _ _, lineExpr_castSource' _ _]
  change (∀ b ∈ R.signature.input (datumCap R (lo a)) ++ R.signature.output (datumCap R (lo a)), M.isLine b) ↔ _
  rw [datumCap_input, datumCap_output]
  simp

variable {M} in
/-- **When the line letters are closed under the dual, the cups of a line letter and of its dual are line
expressions.** -/
theorem lineExpr_letterCupOf_of_dual (hd : ∀ b, M.isLine b → M.isLine (R.dual b)) (a : Letter)
    (ha : M.isLine (lo a)) :
    LineExpr M (letterCupOf lo hdual a) ∧ LineExpr M (letterCupOf lo hdual (dualLetter a)) := by
  refine ⟨(lineExpr_letterCupOf_iff M lo hdual a).mpr ⟨ha, hd _ ha⟩,
    (lineExpr_letterCupOf_iff M lo hdual (dualLetter a)).mpr ⟨?_, ?_⟩⟩
  · rw [hdual]
    exact hd _ ha
  · rw [hdual]
    exact hd _ (hd _ ha)

variable {M} in
/-- **When the line letters are closed under the dual, the caps of a line letter and of its dual are line
expressions.** -/
theorem lineExpr_letterCapOf_of_dual (hd : ∀ b, M.isLine b → M.isLine (R.dual b)) (a : Letter)
    (ha : M.isLine (lo a)) :
    LineExpr M (letterCapOf lo hdual a) ∧ LineExpr M (letterCapOf lo hdual (dualLetter a)) := by
  refine ⟨(lineExpr_letterCapOf_iff M lo hdual a).mpr ⟨hd _ ha, ha⟩,
    (lineExpr_letterCapOf_iff M lo hdual (dualLetter a)).mpr ⟨?_, ?_⟩⟩
  · rw [hdual]
    exact hd _ (hd _ ha)
  · rw [hdual]
    exact hd _ ha

end SymPlGH.Evaluation.Odd.Record
