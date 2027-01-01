module

public import SymPlGH.Paper.Section15PiecesChartArcBend
public import SymPlGH.Paper.Section15StepsShoreChartsGluing

/-!
# Realisability of the bent action on a word

Insert the cup beside the input word, reassociate the two factors of
the cup and apply the action on the first one.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {U X Z : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {W : WordChart R U} {Y : WordChart R X} {T : WordChart R Z}

private theorem chart_arc_unit_right (hW : W.Realisable W 1) :
    W.Realisable (W.tensor (emptyWord (R := R))) (coordRelabel (Equiv.prodPUnit U)) := by
  exact R.currentCodeMapBank_recastCuts hW rfl (Nat.add_zero W.k)
    (u' := W.side) (v' := (W.tensor (emptyWord (R := R))).side)
    (p' := W.current) (q' := (W.tensor (emptyWord (R := R))).current)
    rfl (by simp [WordChart.tensor, emptyWord]) rfl (by simp [WordChart.tensor, emptyWord])
    (Equiv.refl U) (Equiv.prodPUnit U) (A' := W.chart) (B' := (W.tensor (emptyWord (R := R))).chart)
    (by ext; rfl)
    (by
      ext w ⟨x, u⟩
      simp only [WordChart.tensor, emptyWord, Matrix.of_apply, mul_one]
      congr 1)

variable {B : Matrix X (U × X) ℂ} {c : Matrix (X × Z) Unit ℂ}

/-- The action bent around a realisable cup is realisable. -/
theorem chart_arc_bend_wire (hW : W.Realisable W 1) (hY : Y.Realisable Y 1) (hT : T.Realisable T 1)
    (hB : (W.tensor Y).Realisable Y B) (hc : (emptyWord (R := R)).Realisable (Y.tensor T) c) :
    W.Realisable (Y.tensor T) (chartArcBend B c) := by
  have h := ((chart_arc_unit_right hW).comp (hW.tensor hc)).comp (hW.assocL hY hT)
  refine (h.comp (hB.tensor hT)).of_eq ?_
  rw [chartArcBend, coordRelabel_mul, mul_coordRelabel, Matrix.submatrix_submatrix]
  rfl

/-- A nonzero multiplier on the action is carried unchanged through the bend. -/
theorem chart_arc_bend_wire_smul (hW : W.Realisable W 1) (hY : Y.Realisable Y 1) (hT : T.Realisable T 1)
    (hB : ∃ t : ℂ, t ≠ 0 ∧ (W.tensor Y).Realisable Y (t • B))
    (hc : (emptyWord (R := R)).Realisable (Y.tensor T) c) :
    ∃ t : ℂ, t ≠ 0 ∧ W.Realisable (Y.tensor T) (t • chartArcBend B c) := by
  obtain ⟨t, ht, hr⟩ := hB
  refine ⟨t, ht, (chart_arc_bend_wire hW hY hT hr hc).of_eq ?_⟩
  rw [chartArcBend, Matrix.smul_kronecker, Matrix.smul_mul, chartArcBend]

end SymPlGH.Paper.Section15Steps
