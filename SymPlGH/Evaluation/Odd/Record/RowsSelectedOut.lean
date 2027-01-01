module

public import SymPlGH.Evaluation.Odd.Record.RowsSelected
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLineWords
public import SymPlGH.Evaluation.Odd.Record.LineCoefficients

/-!
# Rows between a selected input and a selected output

Lemma 14.37 (rows before restricting to
lines).

The lines of a selected word lie in its selected part (`WordLines.selAt_castLine`), and the selection is self-adjoint, so
the coefficient of an output line does not see the selection of the output word. Together with the input side
(`WordLines.fullRowOf_congr_sel`), the rows of a twisted node at a selected input and a selected output depend only on
its value at the unit cut down by the two selections (`WordLines.fullRowOf_congr_selOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}

/-- **The lines of a selected word lie in its selected part.** -/
theorem WordLines.selAt_castLine (W : WordLines M) (sw : SelWord R) {u : List (Fin R.letters)} (e : sw.letters = u)
    (b c : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c)) :
    R.selAt laws u (R.posOf sw) *ᵥ W.castLine sw e b c j k = W.castLine sw e b c j k := by
  have := W.slot_castLine_sel 1 sw e b c j k
  rwa [SelWord.move_one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mulVec] at this

/-- **Rows depend on the value at the unit between the selected input and the selected output only** (Section 14): the
input lines of a selected word, moved by the twist, are selected at its moved positions, and the output lines are
selected at the positions of the output word. -/
theorem WordLines.fullRowOf_congr_selOut (W : WordLines M) (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)}
    {e e' : Expr R.signature u v} {ℓ : Expr.Labels R.Perms R.readerCount e}
    {ℓ' : Expr.Labels R.Perms R.readerCount e'} (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v)
    (he : R.selAt laws v (R.posOf sv) * R.unitOf laws e ℓ * R.selAt laws u (R.posOf (SelWord.move h su)) =
      R.selAt laws v (R.posOf sv) * R.unitOf laws e' ℓ' * R.selAt laws u (R.posOf (SelWord.move h su)))
    (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e' ℓ' h su sv eu ev c := by
  have key : ∀ (b : Fin M.blocks) (j : Fin (M.size b)),
      R.selAt laws v (R.posOf sv) *ᵥ (R.unitOf laws e ℓ *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j ⟨0, hsize c⟩)) =
      R.selAt laws v (R.posOf sv) *ᵥ (R.unitOf laws e' ℓ' *ᵥ
        ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) *ᵥ
          W.castLine su eu b c j ⟨0, hsize c⟩)) := by
    intro b j
    rw [← W.slot_castLine_sel h su eu b c j ⟨0, hsize c⟩, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext q
  unfold WordLines.fullRowOf WordLines.trueRow WordLines.coefOf
  rw [← RecordDatum.inner_selAt_of_sel v (R.posOf sv) _ _ (W.selAt_castLine sv ev _ _ _ _), key,
    RecordDatum.inner_selAt_of_sel v (R.posOf sv) _ _ (W.selAt_castLine sv ev _ _ _ _)]

end SymPlGH.Evaluation.Odd.Record
