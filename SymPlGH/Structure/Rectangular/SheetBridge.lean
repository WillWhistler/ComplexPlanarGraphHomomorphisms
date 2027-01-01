module

public import SymPlGH.Structure.Rectangular.BridgeTest
public import SymPlGH.Structure.Rectangular.UnaryTest

/-!
# The two-bridge test at a sheet

Theorem 26.1 at a periodic lift. A periodic lift is, after
division by its scale, a unimodular table whose rows of distinct
classes are orthogonal with the common squared Gram norm
`(colSize · order)²` (Hadamard core) and whose classes have one size,
so `bridge_support_constant` applies with no root-of-unity replacement
(`PeriodicLift.bridge_support_constant`).

`EdgeProblem.BridgeClassified S` is the remaining input: the weighted
classification of Theorem 2.4 for the bridge of a separating
specialization of an actual one-mark unary, with the counting weight
and with the unary, on its support. It is the conclusion of
`positiveVertexWeightClass_of_publicFiniteQuery` once the
weighted bridge is shown jointly available (Section 18). From it:

* `twoBridgeTest_of_bridgeClassified : S.BridgeClassified → S.TwoBridgeTest`;
* `unaryTestOfNonhard_of_bridgeClassified`:
  `UnaryTestOfNonhard` from `BridgeClassified` at every nonhard sheet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Structure.Tools
open PlanarHom.Structures PlanarCounting.Statement
open scoped BigOperators ComplexConjugate Classical

section Lift

variable {l r : ℕ} {D : Fin l → Fin r → ℂ}

/-- The lift normalized by its scale. -/
def _root_.SymPlGH.Assembly.PeriodicLift.unit (P : PeriodicLift D) (x : Fin l) (y : Fin r) : ℂ := D x y / P.scale

/-- Each unit entry of a periodic lift is the row phase times the column phase times the core entry
    of the two classes. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.unit_eq (P : PeriodicLift D) (x : Fin l) (y : Fin r) :
    P.unit x y = P.rowPhase x * P.colPhase y * P.core (P.rowClass x) (P.colClass y) := by
  rw [PeriodicLift.unit, P.entry, div_eq_iff P.scale_ne_zero]
  ring

private theorem norm_one_of_torsion {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hz⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one hz hn.ne'

/-- Every unit entry of a periodic lift has absolute value one. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.unit_norm (P : PeriodicLift D) (x : Fin l) (y : Fin r) : ‖P.unit x y‖ = 1 := by
  rw [P.unit_eq, norm_mul, norm_mul, norm_one_of_torsion (P.rowPhase_torsion x),
    norm_one_of_torsion (P.colPhase_torsion y), norm_one_of_torsion (P.core_torsion _ _)]
  norm_num

/-- Orthogonality of rows of distinct classes, with the common Gram norm. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.unit_gram (P : PeriodicLift D) (z x : Fin l) :
    Complex.normSq (∑ y, P.unit z y * conj (P.unit x y)) =
      if P.rowClass z = P.rowClass x then ((P.colSize * P.order : ℕ) : ℝ) ^ 2 else 0 := by
  let H := P.core
  have phase (y : Fin r) : P.colPhase y * conj (P.colPhase y) = 1 :=
    unit_mul_conj (norm_one_of_torsion (P.colPhase_torsion y))
  have regroup : (∑ y, P.unit z y * conj (P.unit x y)) =
      P.rowPhase z * conj (P.rowPhase x) *
        ∑ y, H (P.rowClass z) (P.colClass y) * conj (H (P.rowClass x) (P.colClass y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [P.unit_eq, P.unit_eq]
    simp only [map_mul]
    linear_combination (P.rowPhase z * conj (P.rowPhase x) * H (P.rowClass z) (P.colClass y) *
      conj (H (P.rowClass x) (P.colClass y))) * phase y
  have fibres (g : Fin P.order → ℂ) : (∑ y, g (P.colClass y)) = P.colSize * ∑ b, g b := by
    rw [← Finset.sum_fiberwise Finset.univ P.colClass (fun y => g (P.colClass y)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2], Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    have := P.col_card b
    rw [Fintype.card_subtype] at this
    exact_mod_cast this
  have hadamard (a a' : Fin P.order) : (∑ b, H a b * conj (H a' b)) =
      if a = a' then (P.order : ℂ) else 0 := by
    have h := congrFun (congrFun P.hadamard a) a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h
  rw [regroup, fibres (fun b => H (P.rowClass z) b * conj (H (P.rowClass x) b)), hadamard]
  split_ifs
  · rw [map_mul, map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq (P.rowPhase z),
      Complex.normSq_eq_norm_sq (P.rowPhase x), norm_one_of_torsion (P.rowPhase_torsion z),
      norm_one_of_torsion (P.rowPhase_torsion x), Complex.normSq_mul, Complex.normSq_natCast,
      Complex.normSq_natCast]
    push_cast
    ring
  · simp

/-- A periodic lift has at least one column. -/
theorem _root_.SymPlGH.Assembly.PeriodicLift.nonempty_cols (P : PeriodicLift D) : Nonempty (Fin r) := by
  have h := P.col_card ⟨0, P.order_pos⟩
  have : 0 < Fintype.card {y // P.colClass y = ⟨0, P.order_pos⟩} := by
    rw [h]; exact P.colSize_pos
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp this
  exact ⟨y.val⟩

end Lift

end SymPlGH.Structure.Rectangular
