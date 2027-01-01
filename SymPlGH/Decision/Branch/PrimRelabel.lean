module

public import SymPlGH.Assembly.Sheet

/-!
# Renumbering the classes of a periodic lift

Permuting the classes of each shore of a periodic lift, with the core permuted alike, is again
a periodic lift of the same edge (`liftRelabel`). With the swaps of the class of
colour `0` and the class `0` (`colourZeroLift`) colour `0` lies in class `0` on both
shores, as the certificates of Lemma 45.1 require.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Assembly

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- **A periodic lift with its classes renumbered.** -/
noncomputable def liftRelabel (L : PeriodicLift D) (σ τ : Equiv.Perm (Fin L.order)) :
    PeriodicLift D where
  order := L.order
  order_pos := L.order_pos
  rowClass x := σ (L.rowClass x)
  colClass y := τ (L.colClass y)
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  row_card a := by
    rw [← L.row_card (σ.symm a)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [← Equiv.eq_symm_apply])
  col_card b := by
    rw [← L.col_card (τ.symm b)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by
      rw [← Equiv.eq_symm_apply])
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase := L.rowPhase
  colPhase := L.colPhase
  core := L.core.submatrix σ.symm τ.symm
  rowPhase_torsion := L.rowPhase_torsion
  colPhase_torsion := L.colPhase_torsion
  core_torsion a b := L.core_torsion _ _
  hadamard := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, L.hadamard]
    ext i j
    simp [Matrix.one_apply]
  entry x y := by
    rw [L.entry]
    simp

/-- **The lift with colour `0` in class `0` on both shores.** -/
noncomputable def colourZeroLift (L : PeriodicLift D) (hl : 0 < l) (hr : 0 < r) : PeriodicLift D :=
  liftRelabel L (Equiv.swap ⟨0, L.order_pos⟩ (L.rowClass ⟨0, hl⟩))
    (Equiv.swap ⟨0, L.order_pos⟩ (L.colClass ⟨0, hr⟩))

/-- After the relabelling, the row of colour `0` lies in class `0`. -/
theorem colourZeroLift_row (L : PeriodicLift D) (hl : 0 < l) (hr : 0 < r) :
    (colourZeroLift L hl hr).rowClass ⟨0, hl⟩ = ⟨0, (colourZeroLift L hl hr).order_pos⟩ := by
  simp [colourZeroLift, liftRelabel]

/-- After the relabelling, the column of colour `0` lies in class `0`. -/
theorem colourZeroLift_col (L : PeriodicLift D) (hl : 0 < l) (hr : 0 < r) :
    (colourZeroLift L hl hr).colClass ⟨0, hr⟩ = ⟨0, (colourZeroLift L hl hr).order_pos⟩ := by
  simp [colourZeroLift, liftRelabel]

end SymPlGH.Decision.Branch
