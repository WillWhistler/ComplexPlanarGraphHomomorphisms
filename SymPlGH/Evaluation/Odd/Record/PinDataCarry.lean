module

public import SymPlGH.Evaluation.Odd.Record.PinDataOfLine
public import SymPlGH.Evaluation.Odd.Record.PinWitnessCarry

/-!
# The pinned data of a piece on factors carrying the exterior pin (Lemmas 13.19 and 15.17)

Lemma 13.19 (moving `γ_i(d)` from the left to the right of `Y` by `c_Y` equals passing `d` through
`Y`), Lemma 15.17 (an old passage can move the points).

A piece whose reference factors `A_x = R(c h_x)` are images passing the reference through the line of their code,
and an action read on pins `ρ_s = R(b_s)` carried by the line with coefficients `d`: the pins cross the factors with
the coefficients `d` (`RecordDatum.pinsCross_carried_of_line`). When the pins are orthogonal idempotents, move through
the host word by `Pm`, and the piece is read on the refined factors `A_x ρ_r` with slices `σ_(r, x)`, the pinwise law
at the same pin gives the pinned data of the reader laws on the refined factors
(`RecordDatum.pinDataLeft_of_carry`, `RecordDatum.pinDataRight_of_carry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record (ImagesPass)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A right multiplication is the combination of the right multiplications by the basis vectors. -/
theorem rightMulM_eq_sum_single (m : Matrix R.Reg (R.Reg × R.Reg) ℂ) (v : R.Reg → ℂ) :
    rightMulM m v = ∑ w, v w • rightMulM m (Pi.single w 1) := by
  ext k' k
  simp only [rightMulM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Pins carried by the line cross the factors of a central multiple of images passing the line**
(Lemmas 13.19 and 15.17): with `A_x = R(c h_x)` and pins `ρ_s = R(b_s)` carried by the line with
coefficients `d`, `ρ_s A_z = ∑_(x, s')
d_(s z x s') A_x ρ_(s')`. -/
theorem pinsCross_carried_of_line {m : Matrix R.Reg (R.Reg × R.Reg) ℂ}
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (hmR : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b)) {c : R.Reg → L.K} (hc : R.IsCentral c)
    {Λ T : Type} [Fintype Λ] [Fintype T] (h : Λ → R.Reg → L.K) {line : Matrix (Λ × R.Reg) (R.Reg × Λ) ℂ}
    (hp : ImagesPass m (fun x t => L.complexEmbedding (h x t)) line) (b : T → R.Reg → ℂ)
    (d : T → Λ → Λ → T → ℂ) (hd : ∀ s z x u, ∑ w, lineᴴ (u, x) (z, w) * b s w = ∑ s', d s z x s' * b s' u)
    (s : T) (z : Λ) :
    rightMulM m (b s) * (R.rightMul (R.prod c (h z))).map L.complexEmbedding =
      ∑ x, ∑ s', d s z x s' • ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (b s')) := by
  have L1 : rightMulM m (b s) * (R.rightMul (R.prod c (h z))).map L.complexEmbedding =
      ∑ x, ∑ u, (∑ w, lineᴴ (u, x) (z, w) * b s w) •
        ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
    calc rightMulM m (b s) * (R.rightMul (R.prod c (h z))).map L.complexEmbedding
        = ∑ w, b s w • (rightMulM m (Pi.single w 1) * (R.rightMul (R.prod c (h z))).map L.complexEmbedding) := by
          rw [rightMulM_eq_sum_single m (b s), Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => Matrix.smul_mul _ _ _
      _ = ∑ w, ∑ x, ∑ u, (lineᴴ (u, x) (z, w) * b s w) •
            ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [pinData_cross_of_line hm hmR hc h hp w z, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [smul_smul, mul_comm]
      _ = ∑ x, ∑ u, ∑ w, (lineᴴ (u, x) (z, w) * b s w) •
            ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_smul]
  have L2 : ∑ x, ∑ s', d s z x s' • ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (b s')) =
      ∑ x, ∑ u, (∑ s', d s z x s' * b s' u) •
        ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ s', d s z x s' • ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (b s'))
        = ∑ s', ∑ u, (d s z x s' * b s' u) •
            ((R.rightMul (R.prod c (h x))).map L.complexEmbedding * rightMulM m (Pi.single u 1)) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [rightMulM_eq_sum_single m (b s'), Matrix.mul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ => by rw [Matrix.mul_smul, smul_smul]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_smul]
  rw [L1, L2]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by rw [hd]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
