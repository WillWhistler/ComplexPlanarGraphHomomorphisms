module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusRanks

/-!
# Position traces with block traces depending on the block (Lemma 15.17, Lemma 15.16)

Lemma 15.17 and Lemma 15.16 (the dimension count of
`F(Z_R) = Σ_j E_(z^R_j)`).

For a point `z` of the reference passing an opened carrier through blocks `B_b` with central images
`z_b`, the trace of the left action of `z` against the right action of `T` is
`Σ_b Tr B_b · Tr(L_(z_b) T)` (`trace_leftAction_openedRight_central`); on the corner
(`trace_corner_openedRight_central`) and on the opened carrier as a bimodule
(`OpenedCarrierData.trace_left_right_central`). The forms take block traces that do not
depend on `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  {ι : Type} [Fintype ι]

section Matrix

variable (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
  {z : Matrix X Unit ℂ} {B : ι → Matrix Y Y ℂ} {zb : ι → Matrix X Unit ℂ}
  (hz : ∀ e : Matrix Y Unit ℂ, c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
  (laws : SpecialDaggerFrobeniusMatrix m η 1)

include passMul hz laws in
/-- **The trace of a passing point against a right action, with central images**:
`Tr((L_z ⊗ 1) r(T)) = ∑_b Tr B_b · Tr(L_(z_b) T)`. -/
theorem trace_leftAction_openedRight_central (cu' : c * cᴴ = 1)
    (central : ∀ b, frobeniusLeftAction m (zb b) = frobeniusRightAction m (zb b))
    {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T).trace =
      ∑ b, (B b).trace * (frobeniusLeftAction m (zb b) * T).trace := by
  unfold openedRight
  rw [trace_leftAction_conj passMul hz cu']
  refine Finset.sum_congr rfl fun b _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [frobRight_eq_rightAction, central b, rightAction_mul laws, trace_rightAction laws,
    leftAction_product laws, ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT,
    Matrix.trace_mul_comm, ← central b]

include passMul hz laws in
/-- **The corner form**: `Tr(((Vᴴ L_z V) ⊗ 1)(Vᴴ ⊗ 1) r(T) (V ⊗ 1)) = ∑_b Tr B_b · Tr(Vᴴ L_(z_b) T V)`. -/
theorem trace_corner_openedRight_central {r : ℕ} {V : Matrix X (Fin r) ℂ}
    (hV : CornerData (regularAlg m laws) V) (hp : V * Vᴴ ∈ regularAlg m laws) (cu' : c * cᴴ = 1)
    (pass : PassesCarrier m η c (V * Vᴴ))
    (central : ∀ b, frobeniusLeftAction m (zb b) = frobeniusRightAction m (zb b))
    {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    (((Vᴴ * frobeniusLeftAction m z * V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T * (V ⊗ₖ (1 : Matrix Y Y ℂ)))).trace =
      ∑ b, (B b).trace * (Vᴴ * (frobeniusLeftAction m (zb b) * T) * V).trace := by
  have hZ : frobeniusLeftAction m z ∈ regularAlg m laws :=
    frobeniusLeftAction_intertwines m z laws.assoc
  have hpp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  have hVx : V * (Vᴴ * frobeniusLeftAction m z * V) * Vᴴ =
      frobeniusLeftAction m z * (V * Vᴴ) := by
    calc V * (Vᴴ * frobeniusLeftAction m z * V) * Vᴴ =
          V * Vᴴ * frobeniusLeftAction m z * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = frobeniusLeftAction m z * (V * Vᴴ) * (V * Vᴴ) := by rw [hV.central _ hZ]
      _ = frobeniusLeftAction m z * (V * Vᴴ) := by rw [Matrix.mul_assoc, hpp]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← mul_kron_one, ← mul_kron_one, hVx, mul_kron_one, ← pass, Matrix.mul_assoc,
    ← openedRight_mul laws cu' hT,
    trace_leftAction_openedRight_central passMul hz laws cu' central ((regularAlg m laws).mul_mem hT hp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_mul_comm (Vᴴ * _), ← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

end Matrix

section Corner

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **Lemma 15.17 with block traces depending on the block**: for a point `z` of the reference
passing the carrier through blocks `B_b` with central images `z_b`,
`Tr_W(l(x) r(k)) = ∑_b Tr B_b · Tr(Vᴴ L_(z_b) k̃ V)` for the corner image `x` of `z` and any
preimage `k̃` of `k`. -/
theorem trace_left_right_central {z : Matrix X Unit ℂ} {B : ι → Matrix D.Y D.Y ℂ}
    {zb : ι → Matrix X Unit ℂ}
    (hz : ∀ e : Matrix D.Y Unit ℂ, D.c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
    (central : ∀ b, frobeniusLeftAction m (zb b) = frobeniusRightAction m (zb b))
    (x : cornerAlg hV) (hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction m z * V)
    (k : cornerAlg hV) :
    (D.letter.bim.left x * D.letter.bim.right (op k)).trace =
      ∑ b, (B b).trace *
        (Vᴴ * (frobeniusLeftAction m (zb b) * (Supported.pre k : Matrix X X ℂ)) * V).trace := by
  rw [letter_left_val, letter_right, unop_op, hx, rightW, W_adj]
  exact trace_corner_openedRight_central D.passMul hz laws hV hp D.cu' D.pass central (Supported.pre k).2

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
