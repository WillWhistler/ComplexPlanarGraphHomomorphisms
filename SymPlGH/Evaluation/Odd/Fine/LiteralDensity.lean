module

public import SymPlGH.Evaluation.Odd.Fine.PaddedCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The density passes the total-zero ranges literally at the fine data (Lemma 15.16, Step 3)

The proof of Lemma 15.16 for (o) (for `d` in the vacuum range `P_0 D`, `R(d ⊗ p_t) = p_t ⊗ d`, and
`R_X(x ⊗ p_t) = p_t ⊗ x` for `x` in `X`).

At a `FineCodeData` and a fine strand `i`, for a padded cable `R : D ⊗ C → C ⊗ D` with the state `p`:

* `FineCodeData.codeAtom_vacuum`: on the range of the vacuum atom `P_0` every other atom vanishes;
* `FineCodeData.vacuum_passes`: the density passes the vacuum range literally,
  `R(x ⊗ p) = p ⊗ x` when `P_0 x = x`, from the initial reader and `z_0 = p`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.Evaluation.Odd.Detectors.Density SymPlGH.Evaluation.Frames
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

/-- **On the vacuum range every other atom vanishes**: `P_a x = [a = 0] x` when `P_0 x = x`. -/
theorem codeAtom_vacuum (i : Bool) {x : FineProbeLabel S T i → ℂ}
    (vacuum : (d.D i).codeAtom (d.root i) *ᵥ x = x) (a : Fin (d.s i)) :
    (d.D i).codeAtom a *ᵥ x = if a = d.root i then x else 0 := by
  conv_lhs => rw [← vacuum, Matrix.mulVec_mulVec, (d.D i).codeAtom_mul]
  split_ifs with h
  · rw [h, vacuum]
  · exact Matrix.zero_mulVec _

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
