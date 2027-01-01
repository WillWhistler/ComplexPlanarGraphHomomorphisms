module

public import SymPlGH.Problem.Actual.ActualTwinIndicators
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceValues

/-!
# Class moment ratios from actual phased twin tests

Parallel copies of a phased twin test read a class moment at
their summed endpoint. A neutral cross bundle sums that
endpoint on the declared shore. A further full-phase power
removes the external phase.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

private theorem couponOne_left_right
    (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1) (a : Fin l) (b : Fin r) :
    D.nativeOrientedTable 0 (Fin.castAdd r a) (Fin.natAdd l b) ^ (D.couponExponent * D.period) = 1 := by
  rw [D.nativeOrientedTable_left_right]
  change (D.leftPhase a * D.core (D.leftClass a) (D.rightClass b) * D.rightPhase b) ^
    (D.couponExponent * D.period) = 1
  rw [mul_pow,mul_pow,show D.leftPhase a ^ (D.couponExponent * D.period) = 1 by
      rw [Nat.mul_comm,pow_mul,D.leftPhase_pow,one_pow],
    show D.core (D.leftClass a) (D.rightClass b) ^ (D.couponExponent * D.period) = 1 by
      rw [pow_mul,periodic,one_pow],
    show D.rightPhase b ^ (D.couponExponent * D.period) = 1 by
      rw [Nat.mul_comm,pow_mul,D.rightPhase_pow,one_pow],mul_one,mul_one]

private theorem phasePower_shift (exponent : ℕ) (degree : Fin D.period)
    (a : Fin l) (cancels : D.leftPhase a ^ (exponent+1) = 1) :
    (D.leftPhase a ^ exponent) ^ (D.period-degree.val) = D.leftPhase a ^ degree.val := by
  have nonzero : D.leftPhase a ≠ 0 := by
    intro zero
    have powered := D.leftPhase_pow a
    rw [zero,zero_pow D.period_pos.ne'] at powered
    exact zero_ne_one powered
  apply mul_right_cancel₀ (pow_ne_zero (D.period-degree.val) nonzero)
  rw [← mul_pow,← pow_succ,cancels,one_pow,← pow_add,
    Nat.add_sub_of_le degree.isLt.le,D.leftPhase_pow]

/-- Join the shifted phase test to the constant cross-shore
bundle. All new internal colours are summed on their native shore. -/
private theorem classMoment_read (exponent : ℕ) (n : Fin D.period)
    (cancels : ∀ a, D.leftPhase a ^ (exponent+1) = 1)
    (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1)
    (a : Fin l) (b : Fin r) :
    ((Matrix.of fun x y => D.leftNativePhasedTwin exponent x y ^ (D.period-n.val)) *
      (Matrix.of fun x y => D.nativeOrientedTable 0 x y ^ (D.couponExponent * D.period)))
      (Fin.castAdd r a) (Fin.natAdd l b) =
      D.leftPhase a ^ (D.period-n.val) * classMoment D.leftClass D.leftPhase (D.leftClass a) n.val := by
  have positive : 0 < D.period-n.val := Nat.sub_pos_of_lt n.isLt
  rw [Matrix.mul_apply,Fin.sum_univ_add]
  simp only [Matrix.of_apply,leftNativePhasedTwin,Fin.addCases_left,Fin.addCases_right,
    zero_pow positive.ne',zero_mul,Finset.sum_const_zero,add_zero,D.couponOne_left_right periodic,mul_one]
  rw [classMoment,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases same : D.leftClass x = D.leftClass a
  · rw [ite_eq_left same.symm,ite_eq_left same,mul_pow,D.phasePower_shift exponent n x (cancels x)]
  · rw [ite_eq_right (Ne.symm same),ite_eq_right same,zero_pow positive.ne',mul_zero]

/-- A finite binary frame forces torsion ratios between every pair
of nonzero moments at a fixed left residue. -/
theorem leftMoment_ratios_of_phaseTwin {exponent : ℕ}
    (actualTwin : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.leftNativePhasedTwin exponent))
    (cancels : ∀ a, D.leftPhase a ^ (exponent+1) = 1)
    (couponPositive : 0 < D.couponExponent) (periodic : ∀ i j, D.core i j ^ D.couponExponent = 1)
    (reachesClasses : Function.Surjective D.leftClass) (b : Fin r)
    (torsion : ∀ A : Matrix (Fin (l+r)) (Fin (l+r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l+r) × Fin (l+r) => A p.1 p.2))
    (n : Fin D.period) :
    HasTorsionRatios (fun i => classMoment D.leftClass D.leftPhase i n.val) := by
  let step := D.period - n.val
  let period := D.couponExponent * D.period
  let W := (Matrix.of fun x y => D.leftNativePhasedTwin exponent x y ^ step) *
    (Matrix.of fun x y => D.nativeOrientedTable 0 x y ^ period)
  let V := Matrix.of fun x y => W x y ^ D.period
  have core : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) (D.nativeOrientedTable 0) :=
    .of_label _ _ ⟨0,rfl⟩
  have wav : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) W :=
    (actualTwin.pointwise_pow step (Nat.sub_pos_of_lt n.isLt)).mul
      (core.pointwise_pow period (Nat.mul_pos couponPositive D.period_pos))
  have read (a : Fin l) : V (Fin.castAdd r a) (Fin.natAdd l b) =
      classMoment D.leftClass D.leftPhase (D.leftClass a) n.val ^ D.period := by
    change W (Fin.castAdd r a) (Fin.natAdd l b) ^ D.period = _
    rw [show W (Fin.castAdd r a) (Fin.natAdd l b) = _ from
      D.classMoment_read exponent n cancels periodic a b, mul_pow,
      ← pow_mul,Nat.mul_comm step D.period,pow_mul,D.leftPhase_pow,one_pow,one_mul]
  intro i j iLive jLive
  obtain ⟨a,ha⟩ := reachesClasses i
  obtain ⟨a',ha'⟩ := reachesClasses j
  have iEntry : V (Fin.castAdd r a) (Fin.natAdd l b) ≠ 0 := by
    rw [read,ha]
    exact pow_ne_zero _ iLive
  have jEntry : V (Fin.castAdd r a') (Fin.natAdd l b) ≠ 0 := by
    rw [read,ha']
    exact pow_ne_zero _ jLive
  have ratio := torsion V (wav.pointwise_pow D.period D.period_pos)
    (Fin.castAdd r a,Fin.natAdd l b) (Fin.castAdd r a',Fin.natAdd l b) iEntry jEntry
  change IsOfFinOrder (V (Fin.castAdd r a) (Fin.natAdd l b) /
    V (Fin.castAdd r a') (Fin.natAdd l b)) at ratio
  rw [read,read,ha,ha',← div_pow] at ratio
  obtain ⟨power,positive,one⟩ := isOfFinOrder_iff_pow_eq_one.mp ratio
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨D.period*power,
    Nat.mul_pos D.period_pos positive,by rw [pow_mul,one]⟩

/-- The exact swap of the physical shores transports all binary
torsion readouts with the same list of permitted occurrences. -/
theorem swapped_binary_torsion
    (torsion : ∀ A : Matrix (Fin (l+r)) (Fin (l+r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l+r) × Fin (l+r) => A p.1 p.2))
    (A : Matrix (Fin (r+l)) (Fin (r+l)) F.K)
    (actual : PlanarBinaryGraphValue (Set.range D.shoreExchanged.nativeOrientedTable) A) :
    HasTorsionRatios (fun p : Fin (r+l) × Fin (r+l) => A p.1 p.2) := by
  let e : Fin (l+r) ≃ Fin (r+l) := exchangeColours
  have transported := actual.reindexColours e (Set.range D.nativeOrientedTable) (by
    rintro _ ⟨s,rfl⟩
    rw [D.shoreExchanged_orientedTable s]
    exact ⟨1-s,rfl⟩)
  have ratio := torsion _ transported
  intro x y hx hy
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using
    ratio (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2)
      (by simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using hx)
      (by simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using hy)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
