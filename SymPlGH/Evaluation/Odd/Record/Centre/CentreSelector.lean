module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotImageCentral
public import SymPlGH.Evaluation.Odd.Record.HeadPositionSupports
public import SymPlGH.Evaluation.Odd.Codes.FrobMergeLaws
public import SymPlGH.Evaluation.Odd.Record.PositionMapCupSum

/-!
# The centre selector on a comparison reader (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code), Lemma 15.17, (A) (the old junction
in the order `p_a B^R_v B^L_u`).

For a place action `ρ` of a code `K` and right multiplications `B_a` with the reversed product law, an action pulls
through the reader `D = Σ_a B_a ⊗ (ρ_a)ᴴ` as a right multiplication by the cup column (`on_reader`, `pull_sub`); laws
of this form compose (`pull_prod`). So a family of slices given as a linear combination of products of reader slices,
`r_z = Σ_a f(a, z) p_a`, is read on the reader as one frame operator (`joint_selector`, `selector`):
`(Σ_z A_z ⊗ (r_z)ᴴ) D = (G ⊗ 1) D`. At slot images of a frame resolution the operator is a right multiplication by the
mixed copairing `g` (`slot_selector`), central and passing every carrier when the position map passes the code lines
(`slot_central`, `slot_pass`). `reverse`, `refine_on_block`, `same_on_met`, `carry` and `chart` move the identity to
the other order, to met blocks, through an isometry and onto a chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record.CentreSelector
variable {V Y Z : Type} [Fintype V] [Fintype Y] [Fintype Z]
  [DecidableEq V] [DecidableEq Y]

omit [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y] in
private theorem ksumL {I : Type} [Fintype I] (a : I → Matrix V V ℂ) (b : Matrix Y Y ℂ) :
    (∑ i, a i) ⊗ₖ b = ∑ i, a i ⊗ₖ b := by
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype V] [Fintype Y] [DecidableEq V] [DecidableEq Y] in
private theorem ksumR {I : Type} [Fintype I] (a : Matrix V V ℂ) (b : I → Matrix Y Y ℂ) :
    a ⊗ₖ (∑ i, b i) = ∑ i, a ⊗ₖ b i := by
  ext
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

variable (K : FrobCode) (ρ : Matrix Y (K.H × Y) ℂ) (B : K.H → Matrix V V ℂ)

/-- The slice of a place action at `a` times the `v`-combination of slices is the combination of
    slices with coefficients `K.rmul v k a`. -/
theorem restrict_mul (hρ : K.PlaceAction ρ) (v : Matrix K.H Unit ℂ) (a : K.H) :
    placeSlice ρ a * (∑ b, v b () • placeSlice ρ b) =
      ∑ k, K.rmul v k a • placeSlice ρ k := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, hρ.mul, Finset.smul_sum, smul_smul,
    K.rmul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [DecidableEq V] in
/-- Pulling a vector combination through a representation of the code. -/
theorem pull (hB : ∀ b k, B b * B k = ∑ a, K.m a (k,b) • B a)
    (v : Matrix K.H Unit ℂ) (k : K.H) :
    (∑ b, K.starVec v b () • B b) * B k = ∑ a, star (K.rmul v k a) • B a := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, hB, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := congrFun (congrFun (K.conjTranspose_rmul v) a) k
  rw [Matrix.conjTranspose_apply, K.rmul_apply (K.starVec v)] at e
  rw [e, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [DecidableEq V] in
/-- The centre selector on a reader. -/
theorem on_reader (hρ : K.PlaceAction ρ)
    (hB : ∀ b k, B b * B k = ∑ a, K.m a (k,b) • B a)
    (v : Matrix K.H Unit ℂ) (A : Matrix V V ℂ) :
    (A ⊗ₖ (∑ b, v b () • placeSlice ρ b)ᴴ) * (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) =
    ((A * (∑ b, K.starVec v b () • B b)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) := by
  rw [Matrix.mul_sum, Matrix.mul_sum]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.conjTranspose_mul,
    restrict_mul K ρ hρ, Matrix.mul_assoc, pull K B hB]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.mul_smul,
    ksumL, ksumR, Matrix.kronecker_smul, Matrix.smul_kronecker]
  exact Finset.sum_comm

omit [DecidableEq V] in
/-- The centre selector on a combination of readers. -/
theorem selector (hρ : K.PlaceAction ρ)
    (hB : ∀ b k, B b * B k = ∑ a, K.m a (k,b) • B a)
    (f : Z → Matrix K.H Unit ℂ) (A : Z → Matrix V V ℂ) (r : Z → Matrix Y Y ℂ)
    (hr : ∀ z, r z = ∑ b, f z b () • placeSlice ρ b) :
    (∑ z, A z ⊗ₖ (r z)ᴴ) * (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) =
    ((∑ z, A z * ∑ b, K.starVec (f z) b () • B b) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) := by
  rw [ksumL, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hr, on_reader K ρ B hρ hB]

open SymPlGH.Evaluation.Odd.Record

/-- The cup of a code mapped by `f`. -/
theorem mapped_cup {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {s t : σ} (f : Matrix (F.code s).H (F.code t).H ℂ) (z : (F.code t).H) (a : (F.code s).H) :
    copairMap (F := F) (sJ := s) (sZ := t) fᴴ z a =
      (F.code s).starVec (Matrix.of fun b (_ : Unit) => f b z) a () := by
  unfold copairMap FrobCode.starVec FrobCode.cup
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {C : F.Coords} {n : ℕ} (R : C.FrameResolution n)
  {s t : σ} (i : Fin (Fintype.card (C.X s))) (j : Fin (Fintype.card (C.X t)))

/-- The images at a slot reverse products. -/
theorem slot_anti (b k : (F.code s).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage s i b) * rightMulM R.toSlotFrame.mul (R.copyImage s i k) =
      ∑ a, (F.code s).m a (k,b) • rightMulM R.toSlotFrame.mul (R.copyImage s i a) := by
  let e := fun (x y : (F.code s).H) => if y = x then (1 : ℂ) else 0
  have em (x : (F.code s).H) : slotImg R s i (e x) = R.copyImage s i x := by
    simp [slotImg, e, ite_smul]
  have key := vecProd_slotImg R s i (e k) (e b)
  rw [em, em] at key
  simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  rw [← rightMulM_sum_smul_pos, rightMulM_mul _ R.toSlotFrame.mul_assoc]
  exact congrArg (rightMulM R.toSlotFrame.mul) key

/-- The slot image of a map between codes. -/
noncomputable abbrev g (f : Matrix (F.code s).H (F.code t).H ℂ) :=
  ∑ a, vecProd (C.compMul R.ι) (R.copyImage s i a)
    (fun u => ∑ z, copairMap (F := F) (sJ := s) (sZ := t) fᴴ z a * R.copyImage t j z u)

/-- The right multiplication by the slot image of `f`, expanded. -/
theorem expand_g (f : Matrix (F.code s).H (F.code t).H ℂ) :
    rightMulM R.toSlotFrame.mul (g R i j f) =
      ∑ z, rightMulM R.toSlotFrame.mul (R.copyImage t j z) *
        ∑ a, (F.code s).starVec (Matrix.of fun b (_ : Unit) => f b z) a () •
          rightMulM R.toSlotFrame.mul (R.copyImage s i a) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, rightMulM_mul _ R.toSlotFrame.mul_assoc]
  rw [Finset.sum_comm]
  have lin {I : Type} [Fintype I] (v : I → Fin n → ℂ) :
      rightMulM R.toSlotFrame.mul (∑ k, v k) = ∑ k, rightMulM R.toSlotFrame.mul (v k) := by
    simpa only [one_smul] using rightMulM_sum_smul_pos R.toSlotFrame.mul (fun _ : I => (1 : ℂ)) v
  unfold g
  rw [lin]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← rightMulM_sum_smul_pos]
  apply congrArg (rightMulM R.toSlotFrame.mul)
  ext u
  simp only [vecProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mapped_cup, show R.toSlotFrame.mul = C.compMul R.ι from rfl]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The slot selector on a place action. -/
theorem slot_selector (f : Matrix (F.code s).H (F.code t).H ℂ)
    (p : Matrix Y ((F.code s).H × Y) ℂ) (hp : (F.code s).PlaceAction p)
    (r : (F.code t).H → Matrix Y Y ℂ)
    (hr : ∀ z, r z = ∑ b, f b z • placeSlice p b) :
    actionReader R.toSlotFrame.mul (R.copyImage t j) (fun z => (r z)ᴴ) *
      actionReader R.toSlotFrame.mul (R.copyImage s i) (fun b => (placeSlice p b)ᴴ) =
    (rightMulM R.toSlotFrame.mul (g R i j f) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      actionReader R.toSlotFrame.mul (R.copyImage s i) (fun b => (placeSlice p b)ᴴ) := by
  rw [expand_g]
  exact selector (F.code s) p _ hp (slot_anti R i)
    (fun z => Matrix.of fun b (_ : Unit) => f b z) _ r hr

/-- The slot image of a natural map is central. -/
theorem slot_central (hP : ∀ l, (F.code l).P = 1)
    (f : Matrix (F.code s).H (F.code t).H ℂ)
    (hc : ∀ l, MatrixPassNatural (F.T s l) (F.T t l) fᴴ) :
    leftMulM R.toSlotFrame.mul (g R i j f) =
      rightMulM R.toSlotFrame.mul (g R i j f) :=
  positionMapSum_central_cup R hP fᴴ hc i j

/-- The slot image of a natural map passes the readers. -/
theorem slot_pass (hP : ∀ l, (F.code l).P = 1)
    (f : Matrix (F.code s).H (F.code t).H ℂ)
    (hc : ∀ l, MatrixPassNatural (F.T s l) (F.T t l) fᴴ)
    (U : F.Carrier Y) (hu : MatrixPassNatural (U.pass s) (U.pass t) fᴴ) :
    MatrixPassNatural (R.carrierPass U) (R.carrierPass U)
      (rightMulM R.toSlotFrame.mul (g R i j f)) := by
  rw [← slot_central R i j hP f hc]
  exact carrierPass_leftMulM_positionMapSum_cup R U fᴴ hu i j

omit [DecidableEq V] in
/-- For self-adjoint `A` and a self-adjoint idempotent `B` commuting with `G`, `A B = G B` implies
    `B A = B G`. -/
theorem reverse (A B G : Matrix V V ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hb : B * B = B) (ha : A * B = G * B) (hg : B * G = G * B) :
    B * A = B * G := by
  have t : B * A * B = A * B := by
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hb]
  have u := congrArg Matrix.conjTranspose t
  simp only [Matrix.conjTranspose_mul, hA, hB, ← Matrix.mul_assoc] at u
  exact u.symm.trans (t.trans (ha.trans hg.symm))

omit [DecidableEq V] [DecidableEq Y] in
/-- If `E = G D` and `U G = G' U`, then `U E Uᴴ = G' (U D Uᴴ)`. -/
theorem carry (U : Matrix Y V ℂ) (D E G : Matrix V V ℂ)
    (G' : Matrix Y Y ℂ) (hG : E = G * D) (hp : U * G = G' * U) :
    U * E * Uᴴ = G' * (U * D * Uᴴ) := by
  rw [hG, ← Matrix.mul_assoc, hp]
  simp only [Matrix.mul_assoc]

omit [DecidableEq V] [DecidableEq Y] in
/-- If `W` intertwines `X'` with `X` and `G'` with `G`, it intertwines `X' G'` with `X G`. -/
theorem chart (W : Matrix V Y ℂ) (X G : Matrix V V ℂ) (X' G' : Matrix Y Y ℂ)
    (hX : W * X' = X * W) (hG : W * G' = G * W) :
    W * (X' * G') = X * G * W := by
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hG, Matrix.mul_assoc]

/-- Pulling a combination through a sub-representation. -/
theorem pull_sub (hρ : K.PlaceAction ρ)
    (hB : ∀ b k, B b * B k = ∑ a, K.m a (k,b) • B a)
    (D : Matrix (V × Y) (V × Y) ℂ)
    (hs : (∑ a, B a ⊗ₖ (placeSlice ρ a)ᴴ) * D = D) (v : Matrix K.H Unit ℂ) :
    ((1 : Matrix V V ℂ) ⊗ₖ (∑ b, v b () • placeSlice ρ b)ᴴ) * D =
    ((∑ b, K.starVec v b () • B b) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have h := congrArg (fun N => N * D) (on_reader K ρ B hρ hB v 1)
  simpa only [Matrix.one_mul, Matrix.mul_assoc, hs] using h

/-- Pulling a product through a representation. -/
theorem pull_prod (D : Matrix (V × Y) (V × Y) ℂ)
    (a b : Matrix Y Y ℂ) (u v : Matrix V V ℂ)
    (ha : ((1 : Matrix V V ℂ) ⊗ₖ aᴴ) * D = (u ⊗ₖ (1 : Matrix Y Y ℂ)) * D)
    (hb : ((1 : Matrix V V ℂ) ⊗ₖ bᴴ) * D = (v ⊗ₖ (1 : Matrix Y Y ℂ)) * D) :
    ((1 : Matrix V V ℂ) ⊗ₖ (a * b)ᴴ) * D = ((u * v) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have he : ((1 : Matrix V V ℂ) ⊗ₖ bᴴ) * (u ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (u ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix V V ℂ) ⊗ₖ bᴴ) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc
    _ = ((1 : Matrix V V ℂ) ⊗ₖ bᴴ) * (((1 : Matrix V V ℂ) ⊗ₖ aᴴ) * D) := by
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    _ = _ := by
      rw [ha, ← Matrix.mul_assoc, he, Matrix.mul_assoc, hb,
        ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The joint selector of a family of blocks. -/
theorem joint_selector {I : Type} [Fintype I]
    (D : Matrix (V × Y) (V × Y) ℂ) (p : I → Matrix Y Y ℂ) (B : I → Matrix V V ℂ)
    (hb : ∀ a, ((1 : Matrix V V ℂ) ⊗ₖ (p a)ᴴ) * D =
      (B a ⊗ₖ (1 : Matrix Y Y ℂ)) * D)
    (A : Z → Matrix V V ℂ) (r : Z → Matrix Y Y ℂ) (f : I → Z → ℂ)
    (hr : ∀ z, r z = ∑ a, f a z • p a) :
    (∑ z, A z ⊗ₖ (r z)ᴴ) * D =
    ((∑ z, ∑ a, star (f a z) • (A z * B a)) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
  have he (z : Z) (a : I) :
      (A z ⊗ₖ (p a)ᴴ) * D = ((A z * B a) ⊗ₖ (1 : Matrix Y Y ℂ)) * D := by
    have h := congrArg (fun N => (A z ⊗ₖ (1 : Matrix Y Y ℂ)) * N) (hb a)
    simpa only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul] using h
  simp only [hr, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, ksumL, ksumR,
    Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.sum_mul, Matrix.smul_mul, he]
end SymPlGH.Evaluation.Odd.Record.CentreSelector
