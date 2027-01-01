module

public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTransport
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyChartGlue
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCrossedSupport
/-!
# The copy glued over the cuts under the position of the cell (Section 15 and Lemma 15.17)

Lemma 15.17 (`h_i` the central support of `S_i` on its right), Lemma 15.17 (the copy
identification `κ(j_i ⊗ x) = x p_i` on the pieces), Section 15 (the chart is a partial isometry onto the pad of the
position).

The cuts are a family `p_a = R(q_(j a)) L(e_x) P_i` under the position `E = L(e)`: `q_j` the right blocks, `e_x` the
left blocks of the reference under the position, `P_i` the vacuum block units. They cover the position,
`Σ_a p_a = E`, not the unit.

* `sum_refRightMat_mul_position`: central `q_j` summing to the unit cover `E` by the cuts `R(q_j) E`;
* `refRightMat_glue_apply`: for orthogonal idempotents `q_j` and a cut `p` under `q_(j a)`,
  `R(Σ_j q_j k_j) p = R(k_(j a)) p`;
* `eq_sum_refRightMat_of_position`: `Z = Σ_a R(k_a) p_a` from `Z E = Z` and the cover;
* `eq_refRightMat_of_position`: **if `Z E = Z`, the cuts `p_a` lie under the right blocks `q_(j a)` and cover `E`,
  and `Z p_a = R(k_(j a)) p_a` for every `a`, then `Z = R_ε E` with `ε = Σ_j q_j k_j`**;
* `eq_of_position_glue`: the chart of the copy is the state `x` whose operator is `R_ε E`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The glued multiplication on a cut under one right block** (Lemma 15.17): for orthogonal idempotents `q_j` and
`R(q_(j₀)) p = p`, `R(Σ_j q_j k_j) p = R(k_(j₀)) p`. -/
theorem refRightMat_glue_apply (d : Fin R.letters) {J : Type} [Fintype J] [DecidableEq J]
    (q k : J → R.Reg → L.K) (hqq : ∀ j j', R.prod (q j') (q j) = if j = j' then q j else 0) (j₀ : J)
    (p : Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K)
    (hp : refRightMat laws d (q j₀) * p = p) :
    refRightMat laws d (∑ j, R.prod (q j) (k j)) * p = refRightMat laws d (k j₀) * p := by
  have h0 : refRightMat laws d (0 : R.Reg → L.K) = 0 := by
    have h := refRightMat_smul (laws := laws) d (0 : L.K) (0 : R.Reg → L.K)
    rw [zero_smul, zero_smul] at h
    exact h
  have hterm : ∀ j, refRightMat laws d (R.prod (q j) (k j)) * p =
      if j₀ = j then refRightMat laws d (k j₀) * p else 0 := by
    intro j
    calc refRightMat laws d (R.prod (q j) (k j)) * p
        = refRightMat laws d (k j) * (refRightMat laws d (q j) * (refRightMat laws d (q j₀) * p)) := by
          rw [hp, ← Matrix.mul_assoc, refRightMat_mul]
      _ = refRightMat laws d (k j) * (refRightMat laws d (if j = j₀ then q j else 0) * p) := by
          rw [← Matrix.mul_assoc (refRightMat laws d (q j)), refRightMat_mul, hqq j j₀]
      _ = if j₀ = j then refRightMat laws d (k j₀) * p else 0 := by
          by_cases hj : j₀ = j
          · subst hj
            simp only [ite_true, hp]
          · have hj' : ¬ j = j₀ := fun h => hj h.symm
            simp only [hj, hj', ite_false, h0, Matrix.zero_mul, Matrix.mul_zero]
  rw [refRightMat_sum, Finset.sum_mul, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq]
  simp

/-- **The reference multiplications on the cuts under the position glue** (Lemma 15.17): if `Z E = Z`, the
cuts `p_a` lie under the right blocks `q_(j a)` (orthogonal idempotents) and cover `E`, and
`Z p_a = R(k_(j a)) p_a` for every `a`, then `Z = R_ε E` with `ε = Σ_j q_j k_j`. -/
theorem eq_refRightMat_of_position (d : Fin R.letters) {J : Type} [Fintype J] [DecidableEq J]
    (q k : J → R.Reg → L.K) (hqq : ∀ j j', R.prod (q j') (q j) = if j = j' then q j else 0)
    {A : Type} [Fintype A] (blk : A → J)
    (p : A → Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K)
    (E Z : Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K)
    (hcover : ∑ a, p a = E) (hpq : ∀ a, refRightMat laws d (q (blk a)) * p a = p a) (hZE : Z * E = Z)
    (hk : ∀ a, Z * p a = refRightMat laws d (k (blk a)) * p a) :
    Z = refRightMat laws d (∑ j, R.prod (q j) (k j)) * E := by
  rw [← hZE, ← hcover, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hk a, refRightMat_glue_apply d q k hqq (blk a) (p a) (hpq a)]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
