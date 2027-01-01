module

public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.CornerCompress

@[expose] public section

attribute [local simp] Function.swap

/-!
# The traces of a product of two passing points on an opened carrier (Lemma 15.17, the positions `z_c = z^L_l z^R_r`)

Lemma 15.17, Lemma 15.16, Section 44 Theorem 44.3 (the right and the left support of a cut
wire), Lemma 13.19 (opened points).

Coordinates as in `Fine/OpenedPosition.lean`: a special dagger Frobenius reference `m` on `X` with unit `η`, and a
passage `c : X ⊗ Y → Y ⊗ X` natural for the product. If `z₁` and `z₂` pass with blocks, `c (z_k ⊗ e) = ∑_b B^k_b e ⊗ z^k_b`,
then their product `z₁ z₂ = L_{z₁} z₂` passes with the products of the blocks:

* `pass_point_mul`: `c ((z₁ z₂) ⊗ e) = ∑_(b, b') B¹_b B²_b' e ⊗ (z¹_b z²_b')`; the passage carries the left action of `z₁`
  (`pass_leftAction`) and then passes `z₂`;
* `sum_point_mul`: the images `z¹_b z²_b'` sum to the unit when the `z¹_b` and the `z²_b'` do.

With `trace_left_right` this reduces the rank statement `Tr_W(l(z₁ z₂) r(k)) = a τ(k)` of a product of positions to
the traces of the products of the blocks of the two codes.

The transposed statement `Tr_W(l(k) r(x)) = a τ(k)` (the left support, Theorem 44.3) is read from a decomposition of
the right action: if `r(T) = ∑ᵢ Mᵢ ⊗ Nᵢ` on `K ⊗ Y` with `∑ᵢ Mᵢ = 1` and `Tr Nᵢ = a` (for a position, the opened reader
of Lemma 13.19, `PointedSlots.rightAct_point`), then `Tr_W(l(k) r(x)) = a τ(k)` at the corner image `x` of `T`
(`OpenedCarrierData.trace_left_right_of_sum`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}

include m in
/-- **The passage of a product of two passing points** is read from the products of their blocks. -/
theorem pass_point_mul
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {z₁ z₂ : Matrix X Unit ℂ}
    {B₁ : ι₁ → Matrix Y Y ℂ} {zb₁ : ι₁ → Matrix X Unit ℂ} {B₂ : ι₂ → Matrix Y Y ℂ} {zb₂ : ι₂ → Matrix X Unit ℂ}
    (hz₁ : ∀ e : Matrix Y Unit ℂ, c * (z₁ ⊗ₖ e) = ∑ b, (B₁ b * e) ⊗ₖ zb₁ b)
    (hz₂ : ∀ e : Matrix Y Unit ℂ, c * (z₂ ⊗ₖ e) = ∑ b, (B₂ b * e) ⊗ₖ zb₂ b) (e : Matrix Y Unit ℂ) :
    c * ((frobeniusLeftAction m z₁ * z₂) ⊗ₖ e) =
      ∑ b : ι₁ × ι₂, (B₁ b.1 * B₂ b.2 * e) ⊗ₖ (frobeniusLeftAction m (zb₁ b.1) * zb₂ b.2) := by
  have h1 : (frobeniusLeftAction m z₁ * z₂) ⊗ₖ e =
      (frobeniusLeftAction m z₁ ⊗ₖ (1 : Matrix Y Y ℂ)) * (z₂ ⊗ₖ e) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [h1, ← Matrix.mul_assoc, pass_leftAction passMul hz₁, Matrix.mul_assoc, hz₂, Matrix.mul_sum,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_assoc]

/-- **The images of the product sum to the unit** when those of the two points do. -/
theorem sum_point_mul {η : Matrix X Unit ℂ} (hunit : frobeniusLeftAction m η = 1) {ι₁ ι₂ : Type} [Fintype ι₁]
    [Fintype ι₂] {zb₁ : ι₁ → Matrix X Unit ℂ} {zb₂ : ι₂ → Matrix X Unit ℂ} (h₁ : ∑ b, zb₁ b = η)
    (h₂ : ∑ b, zb₂ b = η) :
    ∑ b : ι₁ × ι₂, frobeniusLeftAction m (zb₁ b.1) * zb₂ b.2 = η := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Matrix.mul_sum]
  rw [h₂, ← Matrix.sum_mul, ← frobeniusLeftAction_sum m Finset.univ, h₁, hunit, Matrix.one_mul]

/-- **The trace against a sum of Kronecker products**: `Tr((K ⊗ 1) ∑ᵢ Mᵢ ⊗ Nᵢ) = a Tr K` when every `Nᵢ` has the
trace `a` and the `Mᵢ` sum to one. -/
theorem trace_kron_mul_sum {ι : Type} [Fintype ι] (K : Matrix X X ℂ) (M : ι → Matrix X X ℂ)
    (N : ι → Matrix Y Y ℂ) {a : ℂ} (hN : ∀ i, (N i).trace = a) (hM : ∑ i, M i = 1) :
    ((K ⊗ₖ (1 : Matrix Y Y ℂ)) * ∑ i, M i ⊗ₖ N i).trace = a * K.trace := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, hN]
  rw [← Finset.sum_mul, ← Matrix.trace_sum, ← Matrix.mul_sum, hM, Matrix.mul_one, mul_comm]

/-- **The trace against a diagonal matrix**: `Tr(D A) = ∑ⱼ D_jj A_jj` when `D` vanishes off the diagonal. -/
theorem trace_diag_mul (D A : Matrix Y Y ℂ) (hD : ∀ y x, y ≠ x → D y x = 0) :
    (D * A).trace = ∑ j, D j j * A j j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun x _ hx => by rw [hD j x (Ne.symm hx), zero_mul]) (by simp)]

section Corner

variable {η : Matrix X Unit ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- **The left action against the corner right action**: for `k = Vᴴ K V`,
`Tr(l(k) r_W(T)) = Tr((K p ⊗ 1) r(T))` with `p = V Vᴴ`, on the full opening `K ⊗ Y`. -/
theorem trace_left_rightW (k : cornerAlg hV) (T : Matrix X X ℂ) :
    (D.letter.bim.left k * (show Matrix D.letter.bim.ι D.letter.bim.ι ℂ from D.rightW T)).trace =
      ((((Supported.pre k : Matrix X X ℂ) * (V * Vᴴ)) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
        openedRight m η D.c T).trace := by
  set K : Matrix X X ℂ := (Supported.pre k : Matrix X X ℂ)
  have hk : (k : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * K * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  have hKp : V * (Vᴴ * K * V) * Vᴴ = K * (V * Vᴴ) := by
    calc V * (Vᴴ * K * V) * Vᴴ = V * Vᴴ * K * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = K * (V * Vᴴ) * (V * Vᴴ) := by rw [hV.central K (Supported.pre k).2]
      _ = K * (V * Vᴴ) := by
        rw [Matrix.mul_assoc K, Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ V, hV.iso, Matrix.one_mul]
  rw [letter_left_val, hk]
  unfold rightW
  rw [W_adj]
  simp only [W]
  have e : (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((Vᴴ * K * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
      (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = (K * (V * Vᴴ)) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hKp]
  rw [← e]
  calc (((Vᴴ * K * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
          openedRight m η D.c T * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)))).trace
      = ((((Vᴴ * K * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
          openedRight m η D.c T) * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ))).trace := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

/-- **The left action against a separable right action** (Theorem 44.3, Lemma 15.17 for the left support): if the
right action of `T` on the full opening is `∑ᵢ Mᵢ ⊗ Nᵢ` with `∑ᵢ Mᵢ = 1` and `Tr Nᵢ = a`, then
`Tr_W(l(k) r(x)) = a τ(k)` for the corner image `x = Vᴴ T V` and every `k` of the corner. -/
theorem trace_left_right_of_sum {ι : Type} [Fintype ι] {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws)
    (M : ι → Matrix X X ℂ) (N : ι → Matrix D.Y D.Y ℂ) (hR : openedRight m η D.c T = ∑ i, M i ⊗ₖ N i)
    (hM : ∑ i, M i = 1) {a : ℂ} (hN : ∀ i, (N i).trace = a)
    (x : cornerAlg hV) (hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * T * V) (k : cornerAlg hV) :
    (D.letter.bim.left k * D.letter.bim.right (op x)).trace = a * (cornerRefFrobenius hV).τ k := by
  have hpre : Vᴴ * (Supported.pre x : Matrix X X ℂ) * V = Vᴴ * T * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec, hx]
  have hk : (k : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (Supported.pre k : Matrix X X ℂ) * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  rw [letter_right, unop_op, D.rightW_congr (Supported.pre x).2 hT hpre, trace_left_rightW, hR,
    trace_kron_mul_sum _ _ _ hN hM, cornerTau_eq_trace (laws := laws) (hp := hp), hk]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
