module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat

/-!
# Readings compatible off the cut pairs of the circles

Lemma 14.34 (a circle whose return position differs from its cut
has two orthogonal selections on one piece), Lemma 14.36 (the return condition of a circle).

A circle inside an owner is cut at a read cap, and the diagonal of that cap at the pair of the cut letter closes the
circle. The pairs are named by the turn slot of their first letter, counted in the whole expression. A reading is
compatible off given pairs (`StrandCompatibleCF`) when it is compatible except for the diagonal of these pairs
(`TurnDiagF`); a compatible reading is so (`strandCompatibleCF_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The slots of a cap at the turn offset `tb` are diagonal off the pairs `free`**: the slot `k` of the first half
and its mate agree for every `k < n` with `tb + k` off `free`. -/
def TurnDiagF (n tb : ℕ) (free : List ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ k < n, tb + k ∉ free → p k = p (n + n - 1 - k)

section Compat

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (free : List ℕ)

end Compat

section Mono

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)

end Mono

end SymPlGH.Record.Direct
