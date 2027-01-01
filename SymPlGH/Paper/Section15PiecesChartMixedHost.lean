module

public import SymPlGH.Paper.Section15PiecesChartMixedHat
public import SymPlGH.Paper.Section15PiecesChartMixedValue

/-!
# The host value of the product of two different pairs
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

variable {Xo Yo : Type} [Fintype Xo] [Fintype Yo]

/-- The action of the product, before either incoming wire has been read. -/
def chartMixedHat (ι : Matrix (stringWire d (pairWord true)) Xo ℂ)
    (κ : Matrix (stringWire d (pairWord true)) Yo ℂ) (x : Xo) (y : Yo) :
    Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  ∑ t, (pairsMul d true * (ι ⊗ₖ κ)) t (x,y) •
    ((loopHat d true (pairSplit d true t).1)ᵀ ⊗ₖ loopHat d true (pairSplit d true t).2)

private theorem chart_swap_sum {V E : Type} [Fintype V] [AddCommMonoid E] [Module ℂ E]
    (A : Matrix V (Xo × Yo) ℂ) (B : Matrix V (Yo × Xo) ℂ)
    (C : Matrix (Yo × Xo) (Xo × Yo) ℂ) (h : A = B * C) (f : V → E) (x : Xo) (y : Yo) :
    ∑ t, A t (x,y) • f t = ∑ w, ∑ z, C (w,z) (x,y) • (∑ t, B t (w,z) • f t) := by
  rw [h]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
  rw [mul_comm]

theorem chartMixedHat_swap (ι : Matrix (stringWire d (pairWord true)) Xo ℂ)
    (κ : Matrix (stringWire d (pairWord true)) Yo ℂ) (C : Matrix (Yo × Xo) (Xo × Yo) ℂ)
    (hc : stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ κ) = (κ ⊗ₖ ι) * C)
    (he : pairsMul d true * (ι ⊗ₖ κ) =
      pairsMul d true * stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ κ))
    (x : Xo) (y : Yo) :
    chartMixedHat d ι κ x y = ∑ w, ∑ z, C (w,z) (x,y) • chartMixedHat d κ ι w z := by
  have h : pairsMul d true * (ι ⊗ₖ κ) = pairsMul d true * (κ ⊗ₖ ι) * C := by
    rw [he, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  exact chart_swap_sum _ _ C h
    (fun t => (loopHat d true (pairSplit d true t).1)ᵀ ⊗ₖ loopHat d true (pairSplit d true t).2) x y
end SymPlGH.Paper.Section15Steps

