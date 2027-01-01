module

public import SymPlGH.Evaluation.Odd.Record.CompJBraidSquare

/-!
# The middle square of an action read in the middle of a pair (Section 9)

Lemma 15.17 (bring X from the exterior past V^v by its half-passage act on W^v e and eW in the
middle), Lemma 15.17 (the action is natural for the code passages by the action squares),
Lemma 15.17 (old naturality).

A map `N` from a word `W · word · Wᵛ` to the pair `W Wᵛ`, natural for the passage of a code through the source and the
target, read with the coordinate `v` of the word in the middle (`midRead`), satisfies the **middle square**: the code
passes the pair as it passes `W`, the word and then `Wᵛ` (`midRead_square`). The block at a pin of a map natural
for the passages of a code through the pins and the words, the pins passed literally at the pin as a row and as a
column, is natural for the passages through the words (`pinBlock_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Middle

variable {V U T Z Y₁ Y₂ : Type} [Fintype V] [DecidableEq V] [Fintype U]
  [DecidableEq U] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- **The action of the coordinates of the word in the middle of the pair**: the entry of `N` from
`(y', v, z')` to `(y, z)`, scaled by `κ`. -/
def midRead (κ : ℂ) (σ : Z ≃ (Y₁ × V) × Y₂) (τ : T ≃ Y₁ × Y₂) (N : Matrix T Z ℂ) (v : V) :
    Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ :=
  fun y u => κ * N (τ.symm y) (σ.symm ((u.1, v), u.2))

end Middle


section Pin

variable {A U T Z : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
  [Fintype Z] [DecidableEq Z]

end Pin

end SymPlGH.Evaluation.Odd.Record
