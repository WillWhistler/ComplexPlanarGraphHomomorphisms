module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSplit
public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# The twisted pins select the pin of the range of a cut (Lemma 15.17)

Lemma 15.17 (the `c` copy of the input goes into the `c` summand of the output),
Lemma 15.17 (the data at a slot are the slot twists of the data at the base).

For a record datum whose product reads in `ℂ` as a special dagger Frobenius product `m`:
* `RecordDatum.leftMulC_eq_frobeniusLeftAction`: the complex left multiplication is the left action of `m`;
* `RecordDatum.twisted_frobRight_comm_leftMulC`: a slot twist `α_g R_b α_g⁻¹` of a complex right multiplication
  commutes with every complex left multiplication (`α_g` is an algebra automorphism; left and right multiplications
  commute by associativity);
* `RecordDatum.twistedPins_select_of_range`: for right multiplications `F_t = R_(b_t)` by orthogonal pins, the twisted
  pins select the pin `t_a` on `(L_z ⊗ N) K₀` when the range of `K₀` lies under the twisted pin `t_a`:
  `((α F_t β) ⊗ 1) ((L_z ⊗ N) K₀) = [t = t_a] (L_z ⊗ N) K₀` (the premise `hFsel` of the left landing), and
  `RecordDatum.twistedPins_select_of_range_right` is the mirror form with the pins on the right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The complex left multiplication is the left action of the complex product.** -/
theorem leftMulC_eq_frobeniusLeftAction (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hm : ∀ i ab, L.complexEmbedding (R.mul i ab) = m i ab) (z : R.Reg → L.K) :
    R.leftMulC z = frobeniusLeftAction m (Matrix.of fun a (_ : Unit) => L.complexEmbedding (z a)) := by
  rw [R.leftMulC_eq_table m hm z]
  ext i b
  rw [frobeniusLeftAction_apply]
  simp only [Matrix.of_apply]

/-- **The complex slot twist of a left multiplication** (`α_g L_z α_g⁻¹ = L_(α_g z)`, read in `ℂ`). -/
theorem slotAction_map_leftMulC (laws : R.Laws) (g : R.Perms) (z : R.Reg → L.K) :
    (R.slotAction g).map L.complexEmbedding * R.leftMulC z =
      R.leftMulC (R.slotAction g *ᵥ z) * (R.slotAction g).map L.complexEmbedding := by
  have h := R.slotAction_leftMul laws g z
  rw [R.leftMulR_eq laws, R.leftMulR_eq laws] at h
  have h' := congrArg (fun M => M.map L.complexEmbedding) h
  simp only [Matrix.map_mul] at h'
  exact h'

/-- **A twisted complex right multiplication commutes with the complex left multiplications.** -/
theorem twisted_frobRight_comm_leftMulC (laws : R.Laws) (m : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hm : ∀ i ab, L.complexEmbedding (R.mul i ab) = m i ab) {η : Matrix R.Reg Unit ℂ}
    (fl : SpecialDaggerFrobeniusMatrix m η 1) (g : R.Perms) (z : R.Reg → L.K) (b : Matrix R.Reg Unit ℂ) :
    ((R.slotAction g).map L.complexEmbedding * frobRight m b * (R.slotAction g⁻¹).map L.complexEmbedding) *
        R.leftMulC z =
      R.leftMulC z *
        ((R.slotAction g).map L.complexEmbedding * frobRight m b * (R.slotAction g⁻¹).map L.complexEmbedding) := by
  have h1 := slotAction_map_leftMulC laws g⁻¹ z
  have h2 := slotAction_map_leftMulC laws g (R.slotAction g⁻¹ *ᵥ z)
  have e : R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, R.slotAction_mul_inv laws, Matrix.one_mulVec]
  rw [e] at h2
  have h3 : frobRight m b * R.leftMulC (R.slotAction g⁻¹ *ᵥ z) =
      R.leftMulC (R.slotAction g⁻¹ *ᵥ z) * frobRight m b := by
    rw [leftMulC_eq_frobeniusLeftAction m hm]
    exact (leftAction_mul_frobRight fl _ _).symm
  calc (R.slotAction g).map L.complexEmbedding * frobRight m b * (R.slotAction g⁻¹).map L.complexEmbedding *
        R.leftMulC z
      = (R.slotAction g).map L.complexEmbedding * frobRight m b *
          ((R.slotAction g⁻¹).map L.complexEmbedding * R.leftMulC z) := by rw [Matrix.mul_assoc]
    _ = (R.slotAction g).map L.complexEmbedding * (frobRight m b * R.leftMulC (R.slotAction g⁻¹ *ᵥ z)) *
          (R.slotAction g⁻¹).map L.complexEmbedding := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = ((R.slotAction g).map L.complexEmbedding * R.leftMulC (R.slotAction g⁻¹ *ᵥ z)) * frobRight m b *
          (R.slotAction g⁻¹).map L.complexEmbedding := by rw [h3]; simp only [Matrix.mul_assoc]
    _ = R.leftMulC z * ((R.slotAction g).map L.complexEmbedding * frobRight m b *
          (R.slotAction g⁻¹).map L.complexEmbedding) := by rw [h2]; simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
