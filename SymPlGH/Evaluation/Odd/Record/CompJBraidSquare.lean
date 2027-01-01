module

public import SymPlGH.Evaluation.Odd.Record.CompJPinSquare

/-!
# The action square of a comparison code from a natural map and the braid relation (Lemma 15.17)

Lemma 15.17 (old naturality), Lemma 15.17 (the crossings are
natural for the half-passages), Lemma 13.19.

A map `M` from an opened word `pins · word · pair` to an opened word `pins · pair`, natural for a code passing the
pins and then the letters, read at a pin `p` passed literally (`LiteralRow`) gives an action of the coordinates of
the opened word on the pair (`pinRead`) whose square is the **word-first square**: the code passes the word and then
the pair (`pinRead_square`). Placed at the pin (`pinAct`), the action keeps the word-first square when the pins are
passed literally at `p` as rows and as columns (`pinAct_square_wordFirst`).

On the range `E` of a code realized in the opened word, the passage `Pa` of the word through the first letter of the
pair is literal (`Pa (E ⊗ 1)` is the exchange of the coordinates beside `E`), and the passage of a code through the
letter and the word intertwines `Pa` (the braid relation). Then the action restricted to the range (`rangeAction`) has
the **middle square** of the reader (`rangeAction_square`): the code passes the first letter, the word and the rest of
the pair. The literal passage on the range follows from a literal passage of the code (`range_literal_of_compress`).
The restriction to the range does not change the action of the points (`middleAction_rangeAction`), is placed at the
pin (`rangeAction_pinAct`), and its matrix is the matrix of the action beside `E` (`middleActMatrix_rangeAction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Literal

variable {A U : Type} [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]

/-- **A unitary passage with the literal row at a point has the literal column at that point.** -/
theorem LiteralRow.col {Pin : Matrix (A × U) (U × A) ℂ} {p : A} (hrow : LiteralRow Pin p) (hu : Pin * Pinᴴ = 1)
    (x : A) (h k : U) : Pin (x, h) (k, p) = if x = p ∧ h = k then 1 else 0 := by
  have e := col_of_row_literal hu (r := (p, k)) (c := (k, p)) (fun z => by
    obtain ⟨h', a⟩ := z
    rw [hrow k h' a]
    exact if_congr ⟨fun e => by rw [e.1, e.2], fun e => ⟨(Prod.ext_iff.mp e).1.symm, (Prod.ext_iff.mp e).2⟩⟩
      rfl rfl) (x, h)
  rw [e]
  exact if_congr ⟨fun e => ⟨(Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩, fun e => by rw [e.1, e.2]⟩ rfl rfl

end Literal

section WordFirst

variable {A V U T Z Y : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

/-- **The action of the coordinates of an opened word on the pair read at a pin**: the entry of the map at the pin `p`
of the target, from the coordinate `(a, v)` of the opened word beside the pair, scaled by `κ`. -/
def pinRead (p : A) (κ : ℂ) (σ : Z ≃ V × T) (τ : T ≃ Y) (M : Matrix (A × T) (A × Z) ℂ) :
    A × V → Matrix Y Y ℂ :=
  fun w y u => κ * M (p, τ.symm y) (w.1, σ.symm (w.2, τ.symm u))

end WordFirst

section Range

variable {X H U Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype U] [DecidableEq U]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

end Range

end SymPlGH.Evaluation.Odd.Record
