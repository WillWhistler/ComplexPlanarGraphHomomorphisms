module

public import SymPlGH.Evaluation.Odd.Codes.FrobCarrierTensor
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Inserting a cup beside a carrier

A cup intertwining the literal unit passage with the passage through two
copies of a carrier may be inserted to the right of any carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

/-- Insert the cup on the right, with the first two output factors grouped. -/
def chartBesideCup (U : Type) [DecidableEq U] {Y : Type}
    (cup : Matrix (Y × Y) Unit ℂ) : Matrix ((U × Y) × Y) U ℂ :=
  Matrix.of fun p u => if p.1.1 = u then cup (p.1.2, p.2) () else 0

theorem chartBesideCup_apply {U : Type} [DecidableEq U] {Y : Type}
    (cup : Matrix (Y × Y) Unit ℂ) (i : U) (y z : Y) (j : U) :
    chartBesideCup U cup ((i, y), z) j = if i = j then cup (y, z) () else 0 := rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {U Y : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
  (V : F.Carrier U) (W : F.Carrier Y)

private theorem chartBesideCup_pass (s : σ) (a b : (F.code s).H)
    (i : U) (y z : Y) (j : U) (v w : Y) :
    passageBlock (((V.tensor W).tensor W).pass s) a b ((i, y), z) ((j, v), w) =
      ∑ t, passageBlock (V.pass s) t b i j *
        passageBlock ((W.tensor W).pass s) a t (y, z) (v, w) := by
  simp only [FrobCodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- If the cup is a map of carriers, inserting it beside `V` is a map of carriers. -/
theorem chartBesideCup_hom (N : F.Carrier Unit)
    (hn : ∀ s a b, passageBlock (N.pass s) a b = if a = b then 1 else 0)
    (cup : Matrix (Y × Y) Unit ℂ) (hc : FrobCodeFamily.Carrier.Hom N (W.tensor W) cup) :
    FrobCodeFamily.Carrier.Hom V ((V.tensor W).tensor W) (chartBesideCup U cup) := by
  intro s a b
  ext ⟨⟨i, y⟩, z⟩ j
  have hcup (t : (F.code s).H) :
      (passageBlock ((W.tensor W).pass s) a t * cup) (y, z) () =
        if a = t then cup (y, z) () else 0 := by
    rw [hc, hn]
    split <;> simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, chartBesideCup_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = ∑ t, passageBlock (V.pass s) t b i j *
        (passageBlock ((W.tensor W).pass s) a t * cup) (y, z) () := by
      simp only [chartBesideCup_pass, Finset.sum_mul, mul_assoc, Matrix.mul_apply,
        Fintype.sum_prod_type, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [hcup, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact mul_comm _ _

end SymPlGH.Paper.Section15Steps
