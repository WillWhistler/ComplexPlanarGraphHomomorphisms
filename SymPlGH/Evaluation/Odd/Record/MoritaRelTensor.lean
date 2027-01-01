module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenMultLines
public import SymPlGH.Evaluation.Odd.Record.RelativeTensor
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.MoritaColumns

@[expose] public section

attribute [local simp] Function.swap

/-!
# Relative tensor products of opened letters and of letter lines

Lemma 13.19 (the tensorator `F(Y) ⊗ F(Z) → F(YZ)`, `u ⊗ (k ⊗ z) ↦ (u k) ⊗ z`, is unitary on the balanced
range), Lemma 13.23 (a relative tensor product over a simple block of partial Morita lines is a partial Morita line,
`(C^l ⊗ (C^d)^*) ⊗_(Mat_d) (C^d ⊗ (C^r)^*)` being `C^l ⊗ (C^r)^*`), Section 14.

For the relative tensor product `relTensor a v X = ∑_t (v · e_t) ⊗ X_t` of `v ∈ F(Y_a)` and `X ∈ F(Y_w)`:

* it is linear in each factor, and with an elementary tensor `r ⊗ x` in the second factor it is
  `(v · r) ⊗ x` (`MoritaRel.relTensor_rtens`);
* a right-linear map on `F(Y_a)` acts on the first factor (`MoritaRel.firstOn_relTensor`), and the passed operator of
  an operator commuting with left multiplication acts on the second (`MoritaRel.passOn_relTensor`);
* every vector of `F(Y_a Y_w)` is a sum of relative tensor products (`MoritaRel.sum_relTensor_split`);
* the transported readers of a selected word are self-adjoint (`MoritaRel.adj_selProj`).

For Morita lines `M` of the datum (matrix units orthogonal with `‖e_(b,j,k)‖² = n_b`):

* `MoritaLines.ucoord X d l l'` is the coordinate of `X ∈ R ⊗ W` at the matrix unit `e_(d,l,l')`, a vector of `W`,
  with `X = ∑ e_(d,l,l') ⊗ ucoord X d l l'` (`MoritaLines.sum_ucoord`), the Hermitian product
  `⟨X, X'⟩ = ∑ n_d ⟨ucoord X d l l', ucoord X' d l l'⟩` (`MoritaLines.inner_eq_sum_ucoord`), and left multiplication
  by a matrix unit moving the coordinates (`MoritaLines.ucoord_leftMul`);
* a line of a letter in front: `relTensor a (line a i b c μ j k) X = ∑_l line a i b c μ j l ⊗ ucoord X c k l`
  (`MoritaLines.relTensor_line`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace MoritaRel

/-! ### The Hermitian product of coordinates -/

section Inner

/-- The record inner product is additive in its second argument. -/
theorem inner_add_right {X : Type} [Fintype X] (w x y : X → L.K) :
    R.inner w (x + y) = R.inner w x + R.inner w y := by
  simp only [RecordDatum.inner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The record inner product is linear in its second argument under scalar multiplication. -/
alias inner_smul_right := SymPlGH.Evaluation.Odd.Record.WordLines.inner_smul_right

/-- The record inner product commutes with finite sums in its second argument. -/
theorem inner_sum_right {X ι : Type} [Fintype X] (w : X → L.K) (s : Finset ι) (x : ι → X → L.K) :
    R.inner w (∑ i ∈ s, x i) = ∑ i ∈ s, R.inner w (x i) := by
  simp only [RecordDatum.inner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The record inner product is conjugate-linear in its first argument. -/
theorem inner_smul_left {X : Type} [Fintype X] (w x : X → L.K) (s : L.K) :
    R.inner (s • w) x = R.conj s * R.inner w x := by
  simp only [RecordDatum.inner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The record inner product commutes with finite sums in its first argument. -/
theorem inner_sum_left {X ι : Type} [Fintype X] (w : ι → X → L.K) (s : Finset ι) (x : X → L.K) :
    R.inner (∑ i ∈ s, w i) x = ∑ i ∈ s, R.inner (w i) x := by
  simp only [RecordDatum.inner, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The record inner product with zero on the left is zero. -/
theorem inner_zero_left {X : Type} [Fintype X] (x : X → L.K) : R.inner (0 : X → L.K) x = 0 := by
  simp [RecordDatum.inner]

/-- The record inner product with zero on the right is zero. -/
theorem inner_zero_right {X : Type} [Fintype X] (x : X → L.K) : R.inner x (0 : X → L.K) = 0 := by
  simp [RecordDatum.inner]

/-- `⟨w, A u⟩ = ⟨A^* w, u⟩`. -/
theorem inner_mulVec (laws : R.Laws) {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y L.K) (w : X → L.K)
    (u : Y → L.K) : R.inner w (A *ᵥ u) = R.inner (R.adj A *ᵥ w) u := by
  simp only [RecordDatum.inner, Matrix.mulVec, dotProduct, RecordDatum.adj, Matrix.map_apply,
    Matrix.transpose_apply, map_sum, map_mul, R.conj_conj laws, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Inner

/-! ### Elementary tensors -/

section Tensors

/-- The elementary tensor `u ⊗ x` of a vector of `R ⊗ Y` and a vector of `W`, on `R ⊗ (Y ⊗ W)`. -/
def stens {Y W : Type} (u : R.Reg × Y → L.K) (x : W → L.K) : R.Reg × (Y × W) → L.K :=
  fun p => u (p.1, p.2.1) * x p.2.2

/-- The elementary tensor `r ⊗ x` of an element of `R` and a vector of `W`, on `R ⊗ W`. -/
def rtens {W : Type} (r : R.Reg → L.K) (x : W → L.K) : R.Reg × W → L.K :=
  fun p => r p.1 * x p.2

/-- The simple tensor with zero on the left is zero. -/
@[simp] theorem stens_zero_left {Y W : Type} (x : W → L.K) : stens (R := R) (0 : R.Reg × Y → L.K) x = 0 := by
  funext p; simp [stens]

/-- The simple tensor with zero on the right is zero. -/
@[simp] theorem stens_zero_right {Y W : Type} (u : R.Reg × Y → L.K) : stens u (0 : W → L.K) = 0 := by
  funext p; simp [stens]

/-- The inner product of two simple tensors is the product of the inner products of their factors.
-/
theorem inner_stens {Y W : Type} [Fintype Y] [Fintype W] (u u' : R.Reg × Y → L.K) (x x' : W → L.K) :
    R.inner (stens u x) (stens u' x') = R.inner u u' * R.inner x x' := by
  simp only [RecordDatum.inner, stens, map_mul]
  rw [Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The inner product of two register tensors is the product of the inner products of their factors.
-/
theorem inner_rtens {W : Type} [Fintype W] (r r' : R.Reg → L.K) (x x' : W → L.K) :
    R.inner (rtens r x) (rtens r' x') = R.inner r r' * R.inner x x' := by
  simp only [RecordDatum.inner, rtens, map_mul]
  rw [Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Tensors

/-! ### The right action and the relative tensor product -/

variable (laws : R.Laws)

/-- Right multiplication is linear in the element: `R_z = ∑_t z_t R_(e_t)`. -/
theorem rightMulR_eq_sum (z : R.Reg → L.K) :
    rightMulR (R.regAlgebra laws) z = ∑ t, z t • rightMulR (R.regAlgebra laws) (Pi.single t 1) := by
  ext i a
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rightMulR_single]
  simp only [rightMulR, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The right action is linear in the acting element.** -/
theorem passRightAct_eq_sum {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (z : R.Reg → L.K) :
    passRightAct (R.regAlgebra laws) P z = ∑ t, z t • passRightAct (R.regAlgebra laws) P (Pi.single t 1) := by
  rw [passRightAct, rightMulR_eq_sum laws z, kronecker_sum', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, passRightAct]

/-- The right action of a register vector `z` through a passage is the combination `∑ t, z t •` of
the right actions of the basis vectors. -/
theorem passRightAct_mulVec_sum {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (z : R.Reg → L.K) (v : R.Reg × Y → L.K) :
    passRightAct (R.regAlgebra laws) P z *ᵥ v =
      ∑ t, z t • (passRightAct (R.regAlgebra laws) P (Pi.single t 1) *ᵥ v) := by
  rw [passRightAct_eq_sum laws P z, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun t _ => Matrix.smul_mulVec _ _ _

/-- **The right action of the datum in the text's form** (`RecordDatum.actRight`, Lemma 13.19) is the right action
`c^{-1} (I ⊗ R_z) c` of the passage. -/
theorem actRight_eq (a : Fin R.letters) (v : R.Reg × Fin (R.letterDim a) → L.K) (z : R.Reg → L.K) :
    R.actRight a v z = passRightAct (R.regAlgebra laws) (R.refPassage laws a) z *ᵥ v := by
  funext ⟨b', y'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [rightAct_text (R.regAlgebra laws) (R.regAlgebra_assoc laws) (R.refPassage laws a)
    (R.passLeft_letter laws a) (R.passUnit_letter laws a) laws.mul_unit]
  simp only [RecordDatum.actRight, RecordDatum.rightAct, Matrix.of_apply, Fintype.sum_prod_type,
    RecordDatum.refPassage, RecordDatum.regAlgebra]
  refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The left action of the datum in the text's form is left multiplication on the reference factor. -/
theorem actLeft_eq (a : Fin R.letters) (z : R.Reg → L.K) (v : R.Reg × Fin (R.letterDim a) → L.K) :
    R.actLeft a z v =
      (leftMulR (R.regAlgebra laws) z ⊗ₖ (1 : Matrix (Fin (R.letterDim a)) (Fin (R.letterDim a)) L.K)) *ᵥ v := by
  funext p
  rw [kron_one_right_mulVec]
  rfl

/-- Left multiplication applied to an element is the product. -/
theorem leftMulR_mulVec (x y : R.Reg → L.K) : leftMulR (R.regAlgebra laws) x *ᵥ y = R.prod x y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, leftMulR, RecordDatum.regAlgebra, Matrix.of_apply, RecordDatum.prod,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Right multiplication applied to an element is the product. -/
theorem rightMulR_mulVec (z y : R.Reg → L.K) : rightMulR (R.regAlgebra laws) z *ᵥ y = R.prod y z := by
  funext i
  simp only [Matrix.mulVec, dotProduct, rightMulR, RecordDatum.regAlgebra, Matrix.of_apply, RecordDatum.prod,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- `⟨y, x z⟩ = ⟨x^* y, z⟩` in `R`. -/
theorem inner_prod_left (x y z : R.Reg → L.K) : R.inner y (R.prod x z) = R.inner (R.prod (R.star x) y) z := by
  rw [← leftMulR_mulVec laws, inner_mulVec laws, R.adj_leftMul laws, leftMulR_mulVec laws]

section GeneralPassage

variable {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W]

omit [Fintype W] in
/-- The relative tensor product over any passage as a sum of elementary tensors: `v ⊗_R X = ∑_t (v · e_t) ⊗ X_t`. -/
theorem relTensorP_eq_sum_stensP (P : RefPassage R.Reg Y L.K) (v : R.Reg × Y → L.K) (X : R.Reg × W → L.K) :
    relTensorP (R.regAlgebra laws) P v X =
      ∑ t, stens (passRightAct (R.regAlgebra laws) P (Pi.single t 1) *ᵥ v) (fun w => X (t, w)) := by
  funext p
  simp only [relTensorP, stens, Finset.sum_apply]

variable [DecidableEq W]

omit [DecidableEq Y] in
/-- A map on the first word acts on the first factor of an elementary tensor. -/
theorem firstOn_stensP (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (u : R.Reg × Y → L.K) (x : W → L.K) :
    firstOn T W *ᵥ stens u x = stens (T *ᵥ u) x := by
  funext ⟨p, y, w⟩
  simp only [Matrix.mulVec, dotProduct, firstOn, stens, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A right-linear map on the first word acts on the first factor of a relative tensor product** (Lemma 13.19). -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.firstOn_relTensorP (P : RefPassage R.Reg Y L.K)
    (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (hT : RightLin (R.regAlgebra laws) P P T) (v : R.Reg × Y → L.K)
    (X : R.Reg × W → L.K) :
    firstOn T W *ᵥ relTensorP (R.regAlgebra laws) P v X = relTensorP (R.regAlgebra laws) P (T *ᵥ v) X := by
  have h : ∀ t, T *ᵥ (passRightAct (R.regAlgebra laws) P (Pi.single t 1) *ᵥ v) =
      passRightAct (R.regAlgebra laws) P (Pi.single t 1) *ᵥ (T *ᵥ v) := by
    intro t
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT]
  rw [relTensorP_eq_sum_stensP laws, relTensorP_eq_sum_stensP laws, Matrix.mulVec_sum]
  simp only [firstOn_stensP, h]

/-- **An operator commuting with left multiplication, passed through the first word, acts on the second factor of a
relative tensor product** (Lemma 13.19). -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.passOn_relTensorP (P : RefPassage R.Reg Y L.K)
    (S : Matrix (R.Reg × W) (R.Reg × W) L.K)
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)))
    (v : R.Reg × Y → L.K) (X : R.Reg × W → L.K) :
    passOn P S *ᵥ relTensorP (R.regAlgebra laws) P v X = relTensorP (R.regAlgebra laws) P v (S *ᵥ X) := by
  have cancel : ∀ x : Y × (R.Reg × W) → L.K, passFirst P W *ᵥ (passFirstInv P W *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, passFirst_mul_inv, Matrix.one_mulVec]
  rw [passOn, relTensorP_eq, relTensorP_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cancel]
  congr 1
  funext q
  rw [onSecond_mulVec]
  simp only [relSplit]
  rw [show (fun r => ∑ s, (P.c *ᵥ v) (q.1, s) *
      ((leftMulR (R.regAlgebra laws) (Pi.single s 1) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) r) =
      ∑ s, (P.c *ᵥ v) (q.1, s) •
        ((leftMulR (R.regAlgebra laws) (Pi.single s 1) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) from by
    funext r; simp [Finset.sum_apply]]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hS, ← Matrix.mulVec_mulVec]
  rfl

end GeneralPassage

section RelTensor

variable (a : Fin R.letters) {W : Type} [Fintype W]

/-- The relative tensor product commutes with finite sums in its second argument. -/
theorem relTensor_sum_right {ι : Type} (v : R.Reg × Fin (R.letterDim a) → L.K) (s : Finset ι)
    (X : ι → R.Reg × W → L.K) : relTensor R laws a v (∑ i ∈ s, X i) = ∑ i ∈ s, relTensor R laws a v (X i) := by
  funext p
  simp only [relTensor, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- The relative tensor product is linear in its second argument under scalar multiplication. -/
theorem relTensor_smul_right (v : R.Reg × Fin (R.letterDim a) → L.K) (s : L.K) (X : R.Reg × W → L.K) :
    relTensor R laws a v (s • X) = s • relTensor R laws a v X := by
  funext p
  simp only [relTensor, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The relative tensor product commutes with finite sums in its first argument. -/
theorem relTensor_sum_left {ι : Type} (v : ι → R.Reg × Fin (R.letterDim a) → L.K) (s : Finset ι)
    (X : R.Reg × W → L.K) : relTensor R laws a (∑ i ∈ s, v i) X = ∑ i ∈ s, relTensor R laws a (v i) X := by
  funext p
  simp only [relTensor, Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The relative tensor product is linear in its first argument under scalar multiplication. -/
theorem relTensor_smul_left (s : L.K) (v : R.Reg × Fin (R.letterDim a) → L.K) (X : R.Reg × W → L.K) :
    relTensor R laws a (s • v) X = s • relTensor R laws a v X := by
  funext p
  simp only [relTensor, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The relative tensor product with zero on the left is zero. -/
@[simp] theorem relTensor_zero_left (X : R.Reg × W → L.K) :
    relTensor R laws a (0 : R.Reg × Fin (R.letterDim a) → L.K) X = 0 := by
  funext p
  simp [relTensor]

/-- The relative tensor product with zero on the right is zero. -/
@[simp] theorem relTensor_zero_right (v : R.Reg × Fin (R.letterDim a) → L.K) :
    relTensor R laws a v (0 : R.Reg × W → L.K) = 0 := by
  funext p
  simp [relTensor]

/-- **An elementary tensor in the second factor**: `v ⊗_R (r ⊗ x) = (v · r) ⊗ x`. -/
theorem relTensor_rtens (v : R.Reg × Fin (R.letterDim a) → L.K) (r : R.Reg → L.K) (x : W → L.K) :
    relTensor R laws a v (rtens r x) =
      stens (passRightAct (R.regAlgebra laws) (R.refPassage laws a) r *ᵥ v) x := by
  funext p
  rw [passRightAct_mulVec_sum laws]
  simp only [relTensor, rtens, stens, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq W]

/-- **A right-linear map on the first letter acts on the first factor.** -/
theorem firstOn_relTensor (T : Matrix (R.Reg × Fin (R.letterDim a)) (R.Reg × Fin (R.letterDim a)) L.K)
    (hT : RightLin (R.regAlgebra laws) (R.refPassage laws a) (R.refPassage laws a) T)
    (v : R.Reg × Fin (R.letterDim a) → L.K) (X : R.Reg × W → L.K) :
    firstOn T W *ᵥ relTensor R laws a v X = relTensor R laws a (T *ᵥ v) X :=
  firstOn_relTensorP laws (R.refPassage laws a) T hT v X

/-- **A passed operator acts on the second factor** when it commutes with left multiplication. -/
theorem passOn_relTensor (S : Matrix (R.Reg × W) (R.Reg × W) L.K)
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * S =
      S * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)))
    (v : R.Reg × Fin (R.letterDim a) → L.K) (X : R.Reg × W → L.K) :
    passOn (R.refPassage laws a) S *ᵥ relTensor R laws a v X = relTensor R laws a v (S *ᵥ X) :=
  passOn_relTensorP laws (R.refPassage laws a) S hS v X

/-- Left multiplication by the unit, in coordinates: `∑_s 1_s (e_s · X) = X`. -/
theorem sum_unit_leftMul (X : R.Reg × W → L.K) (r₁ : R.Reg) (r₂ : W) :
    ∑ s, R.unit s * ((leftMulR (R.regAlgebra laws) (Pi.single s 1) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) (r₁, r₂) =
      X (r₁, r₂) := by
  simp only [kron_one_right_mulVec, leftMulR_single_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hu : ∀ t, ∑ s, R.unit s * ((R.regAlgebra laws).mul r₁ (s, t) * X (t, r₂)) =
      (if r₁ = t then 1 else 0) * X (t, r₂) := by
    intro t
    rw [← laws.unit_mul r₁ t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by simp only [RecordDatum.regAlgebra]; ring
  simp only [hu, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Every vector of `F(Y_a Y_w)` is a sum of relative tensor products**: with `c_a u = ∑_y e_y ⊗ u_y`,
`u = ∑_y c_a^{-1}(e_y ⊗ 1) ⊗_R u_y`. -/
theorem sum_relTensor_split (u : R.Reg × (Fin (R.letterDim a) × W) → L.K) :
    u = ∑ y, relTensor R laws a
      ((R.refPassage laws a).cinv *ᵥ fun q => if q.1 = y then R.unit q.2 else 0)
      (fun r => (passFirst (R.refPassage laws a) W *ᵥ u) (y, r)) := by
  have each : ∀ y, relTensor R laws a
      ((R.refPassage laws a).cinv *ᵥ fun q => if q.1 = y then R.unit q.2 else 0)
      (fun r => (passFirst (R.refPassage laws a) W *ᵥ u) (y, r)) =
      passFirstInv (R.refPassage laws a) W *ᵥ
        fun q => if q.1 = y then (passFirst (R.refPassage laws a) W *ᵥ u) q else 0 := by
    intro y
    change relTensorP (R.regAlgebra laws) (R.refPassage laws a)
      ((R.refPassage laws a).cinv *ᵥ fun q => if q.1 = y then R.unit q.2 else 0)
      (fun r => (passFirst (R.refPassage laws a) W *ᵥ u) (y, r)) = _
    rw [relTensorP_eq]
    congr 1
    funext ⟨y', r₁, r₂⟩
    simp only [relSplit]
    rw [Matrix.mulVec_mulVec, (R.refPassage laws a).c_cinv, Matrix.one_mulVec]
    by_cases h : y' = y
    · subst h
      simp only [ite_true]
      rw [sum_unit_leftMul laws]
    · simp only [ite_eq_right h, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun y _ => each y, ← Matrix.mulVec_sum]
  have hsum : (∑ y, fun q : Fin (R.letterDim a) × (R.Reg × W) =>
      if q.1 = y then (passFirst (R.refPassage laws a) W *ᵥ u) q else 0) =
      passFirst (R.refPassage laws a) W *ᵥ u := by
    funext q
    simp [Finset.sum_apply]
  rw [hsum, Matrix.mulVec_mulVec, passFirstInv_mul, Matrix.one_mulVec]

end RelTensor

/-! ### The transported readers are self-adjoint -/

section Adjoint

/-- The record adjoint of a map acting on the first factor acts on the first factor by the adjoint.
-/
theorem adj_firstOn {Y W : Type} [DecidableEq W] (T : Matrix (R.Reg × Y) (R.Reg × Y) L.K) :
    R.adj (firstOn T W) = firstOn (R.adj T) W := by
  ext p q
  simp only [RecordDatum.adj, firstOn, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_mul]
  by_cases h : p.2.2 = q.2.2
  · simp [h]
  · simp [h, Ne.symm h]

/-- The record adjoint of the passage of a map through a letter is the passage of its adjoint. -/
theorem adj_passOn (a : Fin R.letters) {W : Type} [Fintype W] [DecidableEq W]
    (S : Matrix (R.Reg × W) (R.Reg × W) L.K) :
    R.adj (passOn (R.refPassage laws a) S) = passOn (R.refPassage laws a) (R.adj S) := by
  unfold passOn
  rw [R.adj_mul, R.adj_mul, R.adj_passFirst (R.refPassage laws a) (R.unitary_letter laws a),
    R.adj_passFirstInv laws (R.refPassage laws a) (R.unitary_letter laws a), R.adj_onSecond, Matrix.mul_assoc]

/-- **The transported readers of a selected word are self-adjoint.** -/
theorem adj_selProj : ∀ sw : SelWord R, R.adj (selProj R laws sw) = selProj R laws sw
  | [] => by simp [selProj, R.adj_one]
  | ⟨a, i⟩ :: rest => by
      rw [R.selProj_cons laws a i rest, R.adj_mul, adj_passOn laws, adj_selProj rest, adj_firstOn,
        laws.reader_herm]
      exact (R.firstOn_passOn_comm _ (R.reader_rightLin_letter laws a i)
        (fun x => R.selProj_leftLinear laws rest x)).symm

/-- The projection onto a selected word is self-adjoint for the record inner product. -/
theorem inner_selProj (sw : SelWord R) (w u : sw.Coords → L.K) :
    R.inner w (selProj R laws sw *ᵥ u) = R.inner (selProj R laws sw *ᵥ w) u := by
  rw [inner_mulVec laws, adj_selProj laws]

end Adjoint

end MoritaRel

/-! ### Coordinates in the matrix units -/

namespace MoritaLines

variable {laws : R.Laws} (M : MoritaLines R laws)

/-- The size of every block is nonzero in the field. -/
theorem size_ne (b : Fin M.blocks) : (M.size b : L.K) ≠ 0 := by
  intro h
  have h' := congrArg L.complexEmbedding h
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at h'
  exact (M.size_pos b).ne' h'

/-- Every matrix unit of a block has squared norm the size of the block. -/
theorem unit_inner_self (b : Fin M.blocks) (j k : Fin (M.size b)) :
    R.inner (M.unit b j k) (M.unit b j k) = M.size b := by
  simp [M.unit_inner]

/-- Matrix units of one block are orthogonal, each with squared norm the size of the block. -/
theorem unit_inner_same (b : Fin M.blocks) (j k j' k' : Fin (M.size b)) :
    R.inner (M.unit b j k) (M.unit b j' k') = if j = j' ∧ k = k' then (M.size b : L.K) else 0 := by
  simp [M.unit_inner]

/-- Matrix units of different blocks are orthogonal. -/
theorem unit_inner_ne {b b' : Fin M.blocks} (h : b ≠ b') (j k : Fin (M.size b)) (j' k' : Fin (M.size b')) :
    R.inner (M.unit b j k) (M.unit b' j' k') = 0 := by
  simp [M.unit_inner, h]

/-- The coordinates of an element of `R` in the matrix units are its Hermitian products with them divided by the
sizes of the blocks. -/
theorem coord_eq (z : R.Reg → L.K) (b : Fin M.blocks) (j k : Fin (M.size b)) :
    M.coord z b j k = R.inner (M.unit b j k) z / M.size b := by
  have h : R.inner (M.unit b j k) z = M.coord z b j k * M.size b := by
    conv_lhs => rw [M.expand z]
    simp only [MoritaRel.inner_sum_right, MoritaRel.inner_smul_right]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single j, Finset.sum_eq_single k]
    · rw [M.unit_inner_self]
    · intro k' _ hk
      rw [M.unit_inner_same]
      simp [Ne.symm hk]
    · simp
    · intro j' _ hj
      refine Finset.sum_eq_zero fun k' _ => ?_
      rw [M.unit_inner_same]
      simp [Ne.symm hj]
    · simp
    · intro b' _ hb
      refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
      rw [M.unit_inner_ne (Ne.symm hb)]
      simp
    · simp
  rw [h, mul_div_assoc, div_self (M.size_ne b), mul_one]

/-- Every element of `R` is the combination of the matrix units with its Hermitian products with them divided by
the sizes of the blocks. -/
theorem expand_inner (z : R.Reg → L.K) :
    z = ∑ b, ∑ j, ∑ k, (R.inner (M.unit b j k) z / M.size b) • M.unit b j k := by
  conv_lhs => rw [M.expand z]
  simp only [M.coord_eq]

/-- **The coordinate of `X ∈ R ⊗ W` at the matrix unit `e_(d,l,l')`**, a vector of `W`. -/
def ucoord {W : Type} (X : R.Reg × W → L.K) (d : Fin M.blocks) (l l' : Fin (M.size d)) : W → L.K :=
  fun w => R.inner (M.unit d l l') (fun t => X (t, w)) / M.size d

/-- Every vector is the sum of its unit coordinates times the matrix units. -/
theorem sum_ucoord {W : Type} (X : R.Reg × W → L.K) :
    X = ∑ d, ∑ l, ∑ l', MoritaRel.rtens (M.unit d l l') (M.ucoord X d l l') := by
  funext ⟨t, w⟩
  have h := congrFun (M.expand_inner fun t => X (t, w)) t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Finset.sum_apply, MoritaRel.rtens, ucoord]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The Hermitian product in the coordinates of the matrix units.** -/
theorem inner_eq_sum_ucoord {W : Type} [Fintype W] (X X' : R.Reg × W → L.K) :
    R.inner X X' = ∑ d, ∑ l, ∑ l', (M.size d : L.K) * R.inner (M.ucoord X d l l') (M.ucoord X' d l l') := by
  conv_lhs => rw [M.sum_ucoord X, M.sum_ucoord X']
  simp only [MoritaRel.inner_sum_left, MoritaRel.inner_sum_right, MoritaRel.inner_rtens]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  rw [Finset.sum_eq_single d, Finset.sum_eq_single l, Finset.sum_eq_single l']
  · rw [M.unit_inner_self]
  · intro m' _ hm
    rw [M.unit_inner_same]
    simp [hm]
  · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun m' _ => ?_
    rw [M.unit_inner_same]
    simp [hm]
  · simp
  · intro d' _ hd
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun m' _ => ?_
    rw [M.unit_inner_ne hd]
    simp
  · simp

/-- The coordinate of `e_(d,l,m) X` at `e_(d',s,s')` is the Hermitian product of `e_(d,m,l) e_(d',s,s')` with `X`,
divided by `n_(d')`. -/
theorem ucoord_leftMul_eq {W : Type} [Fintype W] [DecidableEq W] (d : Fin M.blocks) (l m : Fin (M.size d))
    (X : R.Reg × W → L.K) (d' : Fin M.blocks) (s s' : Fin (M.size d')) (w : W) :
    M.ucoord ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) d' s s' w =
      R.inner (R.prod (M.unit d m l) (M.unit d' s s')) (fun t => X (t, w)) / M.size d' := by
  have hrow : (fun t => ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) (t, w)) =
      R.prod (M.unit d l m) fun t => X (t, w) := by
    funext t
    rw [kron_one_right_mulVec, ← MoritaRel.leftMulR_mulVec laws]
    rfl
  simp only [ucoord]
  rw [hrow, MoritaRel.inner_prod_left laws, M.unit_star]

/-- **Left multiplication by a matrix unit moves the coordinates**: the coordinate of `e_(d,l,m) X` at `e_(d',s,s')`
is that of `X` at `e_(d,m,s')` when `(d', s) = (d, l)`, and zero otherwise. -/
theorem ucoord_leftMul {W : Type} [Fintype W] [DecidableEq W] (d : Fin M.blocks) (l m : Fin (M.size d))
    (X : R.Reg × W → L.K) (d' : Fin M.blocks) (s s' : Fin (M.size d')) :
    M.ucoord ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) d' s s' =
      if h : d = d' then (if (h ▸ l) = s then M.ucoord X d' (h ▸ m) s' else 0) else 0 := by
  by_cases h : d = d'
  · subst h
    by_cases hl : l = s
    · subst hl
      rw [dite_eq_left rfl, ite_eq_left rfl]
      funext w
      rw [M.ucoord_leftMul_eq, M.unit_mul, dite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [dite_eq_left rfl, ite_eq_right hl]
      funext w
      rw [M.ucoord_leftMul_eq, M.unit_mul, dite_eq_left rfl, ite_eq_right hl, MoritaRel.inner_zero_left, zero_div]
      rfl
  · rw [dite_eq_right h]
    funext w
    rw [M.ucoord_leftMul_eq, M.unit_mul, dite_eq_right h, MoritaRel.inner_zero_left, zero_div]
    rfl

/-- Left multiplication by the matrix unit `(l, m)` of block `d` moves the unit coordinate at row
`m` to row `l`. -/
theorem ucoord_leftMul_same {W : Type} [Fintype W] [DecidableEq W] (d : Fin M.blocks) (l m : Fin (M.size d))
    (X : R.Reg × W → L.K) (s' : Fin (M.size d)) :
    M.ucoord ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) d l s' =
      M.ucoord X d m s' := by
  rw [M.ucoord_leftMul, dite_eq_left rfl, ite_eq_left rfl]

/-- Left multiplication by the matrix unit `(l, m)` of block `d` has zero unit coordinate at every
row `s ≠ l` of `d`. -/
theorem ucoord_leftMul_ne_row {W : Type} [Fintype W] [DecidableEq W] (d : Fin M.blocks) (l m : Fin (M.size d))
    (X : R.Reg × W → L.K) {s : Fin (M.size d)} (h : l ≠ s) (s' : Fin (M.size d)) :
    M.ucoord ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) d s s' = 0 := by
  rw [M.ucoord_leftMul, dite_eq_left rfl, ite_eq_right h]

/-- Left multiplication by a matrix unit of block `d` has zero unit coordinates in every other
block. -/
theorem ucoord_leftMul_ne {W : Type} [Fintype W] [DecidableEq W] (d : Fin M.blocks) (l m : Fin (M.size d))
    (X : R.Reg × W → L.K) {d' : Fin M.blocks} (h : d ≠ d') (s s' : Fin (M.size d')) :
    M.ucoord ((leftMulR (R.regAlgebra laws) (M.unit d l m) ⊗ₖ (1 : Matrix W W L.K)) *ᵥ X) d' s s' = 0 := by
  rw [M.ucoord_leftMul, dite_eq_right h]

/-- The right action of a matrix unit on a line of a letter (Morita lines, through the passage of the letter). -/
theorem line_rightAct (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) (c' : Fin M.blocks)
    (k' k'' : Fin (M.size c')) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws a) (M.unit c' k' k'') *ᵥ M.line a i b c μ j k =
      if h : c' = c then (if (h ▸ k') = k then M.line a i b c μ j (h ▸ k'') else 0) else 0 := by
  rw [← MoritaRel.actRight_eq laws, M.line_right]

/-- The right action of the matrix unit `(k, k'')` of block `c` on a line ending at column `k` moves
it to column `k''`. -/
theorem line_rightAct_same (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k k'' : Fin (M.size c)) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws a) (M.unit c k k'') *ᵥ M.line a i b c μ j k =
      M.line a i b c μ j k'' := by
  rw [M.line_rightAct, dite_eq_left rfl, ite_eq_left rfl]

/-- The right action of the matrix unit `(k', k'')` of block `c` kills a line ending at column `k ≠
k'`. -/
theorem line_rightAct_ne_row (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) {k' : Fin (M.size c)} (h : k' ≠ k)
    (k'' : Fin (M.size c)) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws a) (M.unit c k' k'') *ᵥ M.line a i b c μ j k = 0 := by
  rw [M.line_rightAct, dite_eq_left rfl, ite_eq_right h]

/-- The right action of a matrix unit of a block `c' ≠ c` kills a line ending in block `c`. -/
theorem line_rightAct_ne (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) {c' : Fin M.blocks} (h : c' ≠ c)
    (k' k'' : Fin (M.size c')) :
    passRightAct (R.regAlgebra laws) (R.refPassage laws a) (M.unit c' k' k'') *ᵥ M.line a i b c μ j k = 0 := by
  rw [M.line_rightAct, dite_eq_right h]

/-- **A line of a letter in front of a vector**: `line a i b c μ j k ⊗_R X = ∑_l line a i b c μ j l ⊗ X_(c,k,l)`, the
coordinates of `X` at the matrix units of the row `k` of the block `c`. -/
theorem relTensor_line (a : Fin R.letters) (i : Fin (R.readerCount a)) (b c : Fin M.blocks)
    (μ : Fin (M.mult a i b c)) (j : Fin (M.size b)) (k : Fin (M.size c)) {W : Type} [Fintype W]
    (X : R.Reg × W → L.K) :
    relTensor R laws a (M.line a i b c μ j k) X =
      ∑ l, MoritaRel.stens (M.line a i b c μ j l) (M.ucoord X c k l) := by
  conv_lhs => rw [M.sum_ucoord X]
  simp only [MoritaRel.relTensor_sum_right, MoritaRel.relTensor_rtens]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single k]
    · simp only [M.line_rightAct_same]
    · intro l _ hl
      simp only [M.line_rightAct_ne_row a i b c μ j k hl, MoritaRel.stens_zero_left, Finset.sum_const_zero]
    · simp
  · intro d _ hd
    simp only [M.line_rightAct_ne a i b c μ j k hd, MoritaRel.stens_zero_left, Finset.sum_const_zero]
  · simp

end MoritaLines

end SymPlGH.Evaluation.Odd.Record
