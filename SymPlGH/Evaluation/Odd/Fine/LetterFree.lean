module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks
public import SymPlGH.Evaluation.Odd.Chains.BimDim
public import SymPlGH.Evaluation.Odd.Chains.CyclicTrace

/-!
# An opened carrier is free on both sides (the proof of Lemma 15.16)

The proof of Lemma 15.16 (for every carrier `X` with a unitary passage of `K`,
`F(X) = K ⊗ X` with the right action through that passage, and `x ⊗ k ↦ (1 ⊗ x) k` is a right
`K`-linear bijection `X ⊗ K → F(X)`, so `W` is free of rank `q` on each side), with the field
`free` of the one-shore data, used for surjectivity by unitarity and dimension.

For an opened carrier `F(Y)` at a component:

* `trace_letter_left`, `trace_letter_right`: the left and the right action of `x` have trace
  `|Y| τ(x)` (the right action is the left action of `V Vᴴ x` on `K` conjugated by the passage, and
  right and left multiplications have the same trace in a special Frobenius algebra);
* `card_tensor_letter`, `card_letter_tensor`: `dim (X ⊗ F(Y)) = |Y| dim X = dim (F(Y) ⊗ X)`;
* `bimDim_tensor_comm`: so `F(Y)` commutes with every bimodule in dimension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- The trace of the left action of `x` on an opened letter is the dimension times the corner
    trace. -/
theorem trace_letter_left (x : cornerAlg hV) :
    (D.letter.bim.left x).trace = Fintype.card D.Y * (cornerRefFrobenius hV).τ x := by
  rw [letter_left_val]
  exact (by rw [trace_kronecker, trace_one, cornerTau_eq_trace (laws := laws) (hp := hp)]; ring :
    (((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ).trace =
      Fintype.card D.Y * (cornerRefFrobenius hV).τ x)

/-- The trace of the right action of an element of the reference on `K ⊗ Y`. -/
theorem trace_openedRight {S : Matrix X X ℂ} (hS : S ∈ regularAlg m laws) :
    (openedRight m η D.c S).trace = Fintype.card D.Y * S.trace := by
  unfold openedRight
  rw [Matrix.trace_mul_cycle, D.cu', Matrix.one_mul, trace_kronecker, trace_one,
    frobRight_eq_rightAction, trace_rightAction laws,
    ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one S) hS]

/-- The trace of the right action of a corner element `x` equals the size of `Y` times the
    reference Frobenius trace of `x`. -/
theorem trace_rightW (x : cornerAlg hV) :
    (D.rightW (Supported.pre x : Matrix X X ℂ)).trace =
      Fintype.card D.Y * (cornerRefFrobenius hV).τ x := by
  have hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (Supported.pre x : Matrix X X ℂ) * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  rw [rightW, Matrix.trace_mul_cycle, W_proj, ← D.pass,
    ← openedRight_mul laws D.cu' (Supported.pre x).2,
    D.trace_openedRight (Subalgebra.mul_mem _ (Supported.pre x).2 hp),
    cornerTau_eq_trace (laws := laws) (hp := hp), hx]
  congr 1
  rw [Matrix.trace_mul_cycle Vᴴ (Supported.pre x : Matrix X X ℂ) V]
  exact Matrix.trace_mul_comm _ _

/-- The trace of the right action of `x` on an opened letter is the dimension times the corner
    trace. -/
theorem trace_letter_right (x : cornerAlg hV) :
    (D.letter.bim.right (op x)).trace = Fintype.card D.Y * (cornerRefFrobenius hV).τ x := by
  rw [letter_right, unop_op]
  exact D.trace_rightW x

end OpenedCarrierData


end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The dimension of a balanced product is the trace of its balancing projection. -/
theorem card_tensorObj (M N : BimCat F) :
    (Fintype.card (tensorObj M N).bim.ι : ℂ) = (M.bim.balancing N.bim F.toSeparability).trace := by
  change ((Fintype.card (Fin (bc M N).d) : ℕ) : ℂ) = _
  rw [Fintype.card_fin]
  exact (bc M N).d_eq_trace

/-- **A bimodule whose left and right actions have the trace `c τ` commutes with every bimodule in
dimension.** -/
theorem bimDim_tensor_comm (P N : BimCat F) (c : ℂ) (hl : ∀ x, (N.bim.left x).trace = c * F.τ x)
    (hr : ∀ x, (N.bim.right (op x)).trace = c * F.τ x) :
    bimDimData.dim (P ⊗ N) = bimDimData.dim (N ⊗ P) := by
  change Fintype.card (tensorObj P N).bim.ι = Fintype.card (tensorObj N P).bim.ι
  apply Nat.cast_injective (R := ℂ)
  rw [card_tensorObj, card_tensorObj, RefBimodule.trace_balancing_of_free_left _ _ F c hl,
    RefBimodule.trace_balancing_of_free _ _ F c hr]

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **The opening of a carrier commutes with every bimodule in dimension** (the field `free`). -/
theorem OpenedCarrierData.bimDim_tensor_comm (D : OpenedCarrierData laws std hV hp)
    (P : BimCat (cornerRefFrobenius hV)) :
    BimCat.bimDimData.dim (P ⊗ D.letter) = BimCat.bimDimData.dim (D.letter ⊗ P) :=
  BimCat.bimDim_tensor_comm P D.letter (Fintype.card D.Y) D.trace_letter_left D.trace_letter_right

end SymPlGH.Evaluation.Odd.Fine
