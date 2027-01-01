module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTLCharts
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyMirrorPositions
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.Words
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
/-!
# The turned block actions on a piece at the position of its place, on the whole chart (Lemma 15.17)

Lemma 15.17 (both ends of a letter carry one position of `Z`; the opened
reader of a slot is the opened projection `Θ_i` of the place of the slot; `κ(j_i ⊗ x) = x p_i`).

A selected piece is cut from the opened reader of one slot, the opened projection of one place, so the whole piece
sits at the positions of that place: `(1 ⊗ Π_b) Φ(P) = [b = p] Φ(P)`. Its Kronecker parts over the coordinates of the
code need not sit at positions one by one. The selector reading of a block action is therefore taken on the whole
chart (`RecordDatum.wordMatChart_comp_wholeEigen`): the letter parts `P_w = ∑_b c_(w b) Π_b` act on `Φ(P)` by
`c_(w p)`, and the reference reading `E_p = ∑_w c_(w p) B_w` acts on `Φ(P)` as `G₀` as soon as it does on every
reference part of `Φ(P)` (`RecordDatum.kron_one_mul_chart_of_parts`). On side `false` the reference parts pass `dᵛ`
in position form and the piece sits at the position `p'` of `dᵛ` as well.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Whole

variable {r m : Type} [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]

/-- `1 ⊗ (∑_b c_b Π_b) = ∑_b c_b (1 ⊗ Π_b)`. -/
theorem one_kron_sum_smul {κ : Type} [Fintype κ] (Pr : κ → Matrix m m ℂ) (c : κ → ℂ) :
    (1 : Matrix r r ℂ) ⊗ₖ (∑ b, c b • Pr b) = ∑ b, c b • ((1 : Matrix r r ℂ) ⊗ₖ Pr b) := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **A reference law on the parts holds on the whole matrix**: from `Y = ∑_l Bb_l ⊗ N_l` and `E Bb_l = G₀ Bb_l`,
`(E ⊗ 1) Y = (G₀ ⊗ 1) Y`. -/
theorem kron_one_mul_of_parts {χ : Type} [Fintype χ] (Bb : χ → Matrix r r ℂ) (N : χ → Matrix m m ℂ)
    (Y : Matrix (r × m) (r × m) ℂ) (hY : Y = ∑ l, Bb l ⊗ₖ N l) (Er G₀ : Matrix r r ℂ)
    (hG : ∀ l, Er * Bb l = G₀ * Bb l) :
    (Er ⊗ₖ (1 : Matrix m m ℂ)) * Y = (G₀ ⊗ₖ (1 : Matrix m m ℂ)) * Y := by
  rw [hY, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hG l]

end Whole

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
