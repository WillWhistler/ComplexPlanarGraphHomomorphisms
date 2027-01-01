module

public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix

/-!
# The special Frobenius normalization of a star algebra of matrices Section 44

Section 44 for a reference given as a star subalgebra `A` of
`Matrix n n ℂ` (the corner of the compressed regular algebra at a component).

* `regTrace₀ A`: the regular trace `τ(x) = ∑_k Tr(f_kᴴ x f_k)`, the trace of left multiplication on
  `A` read in a Hilbert–Schmidt Parseval frame `f` of `A`; it is tracial (`regTrace₀_comm`), real on
  adjoints (`regTrace₀_conjTranspose`) and faithful (`eq_zero_of_regTrace₀`).
* `saBasis`: a self-adjoint basis of `A`, orthonormal for `τ(x y)`, expanding every element:
  a real orthonormal basis of the self-adjoint part, read through a real isometric embedding into a
  Euclidean space.
* `sum_sq_saBasis`: `∑ b_i² = 1`, because the trace of left multiplication by `x` read in the frame
  `f` and in the basis `b` agree: `τ(x ∑ b_i²) = τ(x)` for every `x`, and `τ` is faithful.
* `matrixRefFrobenius A : Chains.RefFrobenius A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] (A : StarSubalgebra ℂ (Matrix n n ℂ))

/-- The subspace underlying the algebra. -/
abbrev algSpace : Submodule ℂ (Matrix n n ℂ) := Subalgebra.toSubmodule A.toSubalgebra

/-- A Hilbert–Schmidt Parseval frame of the algebra, chosen once. -/
structure HSFrame where
  κ : Type
  [fin : Fintype κ]
  f : κ → Matrix n n ℂ
  frame : IsGradeFrame (algSpace A) f

attribute [instance] HSFrame.fin

/-- The chosen frame. -/
def hsFrame : HSFrame A :=
  let h := exists_gradeFrame (algSpace A)
  let κ := Classical.choose h
  let h₁ := Classical.choose_spec h
  let fκ := Classical.choose h₁
  let h₂ := Classical.choose_spec h₁
  @HSFrame.mk n _ _ A κ fκ (Classical.choose h₂) (Classical.choose_spec h₂)

/-- The regular trace on matrices: `∑_k Tr(f_kᴴ x f_k)`. -/
def regTrace₀ : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun x := ∑ k, (((hsFrame A).f k)ᴴ * (x * (hsFrame A).f k)).trace
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.add_mul, Matrix.mul_add, trace_add]
  map_smul' c x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, RingHom.id_apply]

/-- The regular trace of `x` is the sum over a Hilbert-Schmidt frame of `A` of the traces `tr (fₖᴴ
    x fₖ)`. -/
theorem regTrace₀_apply (x : Matrix n n ℂ) :
    regTrace₀ A x = ∑ k, (((hsFrame A).f k)ᴴ * (x * (hsFrame A).f k)).trace := rfl

/-- Each element of the Hilbert-Schmidt frame lies in `A`. -/
theorem frame_mem (k : (hsFrame A).κ) : (hsFrame A).f k ∈ A := (hsFrame A).frame.1 k

/-- Every element of `A` expands in the Hilbert-Schmidt frame with coefficients `tr (fₖᴴ y)`. -/
theorem frame_expand {y : Matrix n n ℂ} (hy : y ∈ A) :
    y = ∑ k, (((hsFrame A).f k)ᴴ * y).trace • (hsFrame A).f k := (hsFrame A).frame.2 y hy

/-- The matrix of left multiplication by `x` in the frame: `M_x(k, l) = Tr(f_kᴴ x f_l)`. -/
def frameMat (x : Matrix n n ℂ) : Matrix (hsFrame A).κ (hsFrame A).κ ℂ :=
  Matrix.of fun k l => (((hsFrame A).f k)ᴴ * (x * (hsFrame A).f l)).trace

/-- For `y` in `A`, the regular trace of `x * y` is the trace of the product of their frame
    matrices. -/
theorem regTrace₀_mul {x y : Matrix n n ℂ} (hy : y ∈ A) :
    regTrace₀ A (x * y) = (frameMat A x * frameMat A y).trace := by
  set F := hsFrame A
  rw [regTrace₀_apply, trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := frame_expand A (A.mul_mem hy (frame_mem A k))
  rw [diag_apply, Matrix.mul_apply, Matrix.mul_assoc, e, Matrix.mul_sum, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, frameMat, frameMat, of_apply,
    of_apply, mul_comm]

/-- **The regular trace is tracial** on the algebra. -/
theorem regTrace₀_comm {x y : Matrix n n ℂ} (hx : x ∈ A) (hy : y ∈ A) :
    regTrace₀ A (x * y) = regTrace₀ A (y * x) := by
  rw [regTrace₀_mul A hy, regTrace₀_mul A hx, trace_mul_comm]

/-- The regular trace of an adjoint is the conjugate. -/
theorem regTrace₀_conjTranspose (x : Matrix n n ℂ) : regTrace₀ A xᴴ = star (regTrace₀ A x) := by
  rw [regTrace₀_apply, regTrace₀_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-! ### A real isometric embedding -/

/-- The real coordinates of `x f_k`, for all `k`. -/
def realCoords : Matrix n n ℂ →ₗ[ℝ] EuclideanSpace ℝ ((hsFrame A).κ × (n × n) × Bool) where
  toFun x := WithLp.toLp 2 fun p =>
    if p.2.2 then ((x * (hsFrame A).f p.1) p.2.1.1 p.2.1.2).re
    else ((x * (hsFrame A).f p.1) p.2.1.1 p.2.1.2).im
  map_add' x y := by
    ext p
    simp only [PiLp.add_apply, Matrix.add_mul, Matrix.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> rfl
  map_smul' r x := by
    ext p
    simp only [PiLp.smul_apply, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    split_ifs <;> rfl

/-- The real coordinates of `x` are the real and imaginary parts of the entries of `x` times each
    frame element. -/
theorem realCoords_apply (x : Matrix n n ℂ) (p : (hsFrame A).κ × (n × n) × Bool) :
    (realCoords A x).ofLp p = if p.2.2 then ((x * (hsFrame A).f p.1) p.2.1.1 p.2.1.2).re
      else ((x * (hsFrame A).f p.1) p.2.1.1 p.2.1.2).im := rfl

/-- **The real inner product of the coordinates is the real part of the trace form.** -/
theorem inner_realCoords (x y : Matrix n n ℂ) :
    ⟪realCoords A x, realCoords A y⟫_ℝ = (regTrace₀ A (xᴴ * y)).re := by
  have hτ : regTrace₀ A (xᴴ * y) = ∑ k, ∑ i, ∑ j,
      star ((x * (hsFrame A).f k) i j) * (y * (hsFrame A).f k) i j := by
    rw [regTrace₀_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((hsFrame A).f k)ᴴ * (xᴴ * y * (hsFrame A).f k) =
        (x * (hsFrame A).f k)ᴴ * (y * (hsFrame A).f k) := by
      rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e, trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul']
  rw [hτ, PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Complex.re_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [realCoords_apply, ite_true, Bool.false_eq_true, ite_false,
    RCLike.inner_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp
  ring

/-- The real coordinates determine the matrix: `x = x · 1` and `1` expands in the frame. -/
theorem realCoords_injective : Function.Injective (realCoords A) := by
  intro x y h
  have hz : ∀ k, (x - y) * (hsFrame A).f k = 0 := by
    intro k
    ext i j
    have h1 := congrArg (fun v => v.ofLp (k, (i, j), true)) h
    have h2 := congrArg (fun v => v.ofLp (k, (i, j), false)) h
    simp only [realCoords_apply, ite_true, Bool.false_eq_true, ite_false] at h1 h2
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.zero_apply]
    exact sub_eq_zero.mpr (Complex.ext h1 h2)
  have one := frame_expand A A.one_mem
  have : x - y = 0 := by
    rw [← Matrix.mul_one (x - y), one, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [Matrix.mul_smul, hz k, smul_zero]
  exact sub_eq_zero.mp this

/-- **Faithfulness**: `τ(xᴴ x) = 0` only at `x = 0`. -/
theorem eq_zero_of_regTrace₀ {x : Matrix n n ℂ} (h : regTrace₀ A (xᴴ * x) = 0) : x = 0 := by
  have hi : ⟪realCoords A x, realCoords A x⟫_ℝ = 0 := by rw [inner_realCoords, h, Complex.zero_re]
  have h0 : realCoords A x = 0 := inner_self_eq_zero.mp hi
  exact realCoords_injective A (h0.trans (map_zero _).symm)

/-- The trace form is real on products of self-adjoint elements of the algebra. -/
theorem regTrace₀_sa_real {x y : Matrix n n ℂ} (hx : x ∈ A) (hy : y ∈ A) (sx : xᴴ = x)
    (sy : yᴴ = y) : ((regTrace₀ A (x * y)).re : ℂ) = regTrace₀ A (x * y) := by
  have h : star (regTrace₀ A (x * y)) = regTrace₀ A (x * y) := by
    rw [← regTrace₀_conjTranspose, conjTranspose_mul, sx, sy, regTrace₀_comm A hy hx]
  exact Complex.conj_eq_iff_re.mp h

/-- The self-adjoint part of the algebra, a real subspace. -/
def saPart : Submodule ℝ (Matrix n n ℂ) where
  carrier := {x | x ∈ A ∧ xᴴ = x}
  add_mem' {x y} hx hy := ⟨A.add_mem hx.1 hy.1, by rw [conjTranspose_add, hx.2, hy.2]⟩
  zero_mem' := ⟨A.zero_mem, conjTranspose_zero⟩
  smul_mem' r x hx := ⟨by
      rw [show r • x = (r : ℂ) • x from (Complex.coe_smul r x).symm]
      exact A.smul_mem hx.1 _,
    by rw [conjTranspose_smul, hx.2, star_trivial]⟩

/-- The image of the self-adjoint part in the real coordinates. -/
def saImage : Submodule ℝ (EuclideanSpace ℝ ((hsFrame A).κ × (n × n) × Bool)) :=
  (saPart A).map (realCoords A)

/-- A real orthonormal basis of the image of the self-adjoint part. -/
def saONB : OrthonormalBasis (Fin (Module.finrank ℝ (saImage A))) ℝ (saImage A) :=
  stdOrthonormalBasis ℝ (saImage A)

/-- Each vector of the orthonormal basis of the self-adjoint image comes from a self-adjoint
    element of `A`. -/
theorem exists_saPreimage (i : Fin (Module.finrank ℝ (saImage A))) :
    ∃ x ∈ saPart A, realCoords A x = (saONB A i : EuclideanSpace ℝ _) :=
  Submodule.mem_map.mp (saONB A i).2

/-- **The self-adjoint basis** of the algebra, orthonormal for `τ(x y)`. -/
def saBasis (i : Fin (Module.finrank ℝ (saImage A))) : Matrix n n ℂ :=
  Classical.choose (exists_saPreimage A i)

/-- Each self-adjoint basis element lies in `A`. -/
theorem saBasis_mem (i : Fin (Module.finrank ℝ (saImage A))) : saBasis A i ∈ A :=
  (Classical.choose_spec (exists_saPreimage A i)).1.1

/-- Each self-adjoint basis element is self-adjoint. -/
theorem saBasis_sa (i : Fin (Module.finrank ℝ (saImage A))) : (saBasis A i)ᴴ = saBasis A i :=
  (Classical.choose_spec (exists_saPreimage A i)).1.2

/-- The real coordinates of a self-adjoint basis element are the corresponding orthonormal basis
    vector. -/
theorem realCoords_saBasis (i : Fin (Module.finrank ℝ (saImage A))) :
    realCoords A (saBasis A i) = (saONB A i : EuclideanSpace ℝ _) :=
  (Classical.choose_spec (exists_saPreimage A i)).2

/-- The self-adjoint basis is orthonormal for the regular trace. -/
theorem saBasis_orthonormal (i j : Fin (Module.finrank ℝ (saImage A))) :
    regTrace₀ A (saBasis A i * saBasis A j) = if i = j then 1 else 0 := by
  rw [← regTrace₀_sa_real A (saBasis_mem A i) (saBasis_mem A j) (saBasis_sa A i) (saBasis_sa A j)]
  have h := inner_realCoords A (saBasis A i) (saBasis A j)
  rw [saBasis_sa, realCoords_saBasis, realCoords_saBasis, ← Submodule.coe_inner,
    (saONB A).inner_eq_ite] at h
  rw [← h]
  split_ifs <;> simp

/-- Expansion of a self-adjoint element. -/
theorem saBasis_expand_sa {h : Matrix n n ℂ} (hh : h ∈ saPart A) :
    ∑ i, regTrace₀ A (saBasis A i * h) • saBasis A i = h := by
  have hm : realCoords A h ∈ saImage A := Submodule.mem_map_of_mem hh
  have e := (saONB A).sum_repr' ⟨realCoords A h, hm⟩
  have e' := congrArg Subtype.val e
  simp only [Submodule.coe_sum, Submodule.coe_smul] at e'
  apply realCoords_injective A
  rw [← e', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have coeff : ⟪saONB A i, (⟨realCoords A h, hm⟩ : saImage A)⟫_ℝ = (regTrace₀ A (saBasis A i * h)).re := by
    rw [Submodule.coe_inner, ← realCoords_saBasis, inner_realCoords, saBasis_sa]
  rw [coeff]
  conv_lhs => rw [← regTrace₀_sa_real A (saBasis_mem A i) hh.1 (saBasis_sa A i) hh.2]
  rw [Complex.coe_smul, map_smul, realCoords_saBasis]

/-- **Expansion in the self-adjoint basis**: `a = ∑ τ(b_i a) b_i` on the algebra. -/
theorem saBasis_expand {a : Matrix n n ℂ} (ha : a ∈ A) :
    ∑ i, regTrace₀ A (saBasis A i * a) • saBasis A i = a := by
  have haH : aᴴ ∈ A := by
    have := star_mem ha
    rwa [star_eq_conjTranspose] at this
  have starI : star (Complex.I / 2) = -(Complex.I / 2) := by
    rw [Complex.star_def, map_div₀, Complex.conj_I, Complex.conj_ofNat, neg_div]
  set h : Matrix n n ℂ := (2⁻¹ : ℂ) • (a + aᴴ)
  set k : Matrix n n ℂ := (Complex.I / 2) • (aᴴ - a)
  have hh : h ∈ saPart A := ⟨A.smul_mem (A.add_mem ha haH) _, by
    simp only [h, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
    rw [add_comm]; congr 1; simp⟩
  have hk : k ∈ saPart A := ⟨A.smul_mem (A.sub_mem haH ha) _, by
    simp only [k, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [starI, neg_smul, ← smul_neg, neg_sub]⟩
  have split : a = h + Complex.I • k := by
    simp only [h, k, smul_smul, smul_add, smul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have lin (i : Fin (Module.finrank ℝ (saImage A))) :
      regTrace₀ A (saBasis A i * a) = regTrace₀ A (saBasis A i * h) +
        Complex.I * regTrace₀ A (saBasis A i * k) := by
    conv_lhs => rw [split]
    rw [Matrix.mul_add, map_add]
    congr 1
    rw [Matrix.mul_smul, map_smul, smul_eq_mul]
  calc ∑ i, regTrace₀ A (saBasis A i * a) • saBasis A i
      = ∑ i, regTrace₀ A (saBasis A i * h) • saBasis A i +
          Complex.I • ∑ i, regTrace₀ A (saBasis A i * k) • saBasis A i := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lin, add_smul, smul_smul]
    _ = a := by rw [saBasis_expand_sa A hh, saBasis_expand_sa A hk, ← split]

/-- **The trace of left multiplication read in the basis**: `∑ τ(b_i x b_i) = τ(x)`. -/
theorem sum_regTrace₀_saBasis {x : Matrix n n ℂ} (hx : x ∈ A) :
    ∑ i, regTrace₀ A (saBasis A i * (x * saBasis A i)) = regTrace₀ A x := by
  have lhs : ∀ i, regTrace₀ A (saBasis A i * (x * saBasis A i)) =
      ∑ k, (((hsFrame A).f k)ᴴ * saBasis A i).trace *
        regTrace₀ A (saBasis A i * (x * (hsFrame A).f k)) := by
    intro i
    have e := frame_expand A (saBasis_mem A i)
    nth_rewrite 2 [e]
    simp only [Matrix.mul_sum, Matrix.mul_smul, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => lhs i, Finset.sum_comm, regTrace₀_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← saBasis_expand A (A.mul_mem hx (frame_mem A k))]
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, mul_comm]

/-- **The special normalization** `∑ b_i² = 1`. -/
theorem sum_sq_saBasis : ∑ i, saBasis A i * saBasis A i = 1 := by
  set S := ∑ i, saBasis A i * saBasis A i
  have hS : S ∈ A := A.sum_mem fun i _ => A.mul_mem (saBasis_mem A i) (saBasis_mem A i)
  have key : ∀ x ∈ A, regTrace₀ A (x * (S - 1)) = 0 := by
    intro x hx
    have e : regTrace₀ A (x * S) = regTrace₀ A x := by
      rw [← sum_regTrace₀_saBasis A hx, Matrix.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have t : regTrace₀ A (x * (saBasis A i * saBasis A i)) =
          regTrace₀ A (saBasis A i * (x * saBasis A i)) := by
        rw [← Matrix.mul_assoc, regTrace₀_comm A (A.mul_mem hx (saBasis_mem A i)) (saBasis_mem A i)]
      exact t
    rw [Matrix.mul_sub, Matrix.mul_one, map_sub, e, sub_self]
  have hd : S - 1 ∈ A := A.sub_mem hS A.one_mem
  have sd : (S - 1)ᴴ = S - 1 := by
    simp only [S, conjTranspose_sub, conjTranspose_one, conjTranspose_sum, conjTranspose_mul,
      saBasis_sa]
  have := eq_zero_of_regTrace₀ A (by rw [sd]; exact key _ hd)
  exact sub_eq_zero.mp this

/-! ### The normalization on the algebra -/

/-- **The special Frobenius normalization of a star algebra of matrices** Section 44. -/
def matrixRefFrobenius : Chains.RefFrobenius A where
  k := Module.finrank ℝ (saImage A)
  b i := ⟨saBasis A i, saBasis_mem A i⟩
  τ := (regTrace₀ A).comp (A.toSubalgebra.val.toLinearMap)
  trace_comm x y := regTrace₀_comm A x.2 y.2
  trace_star x := by
    show regTrace₀ A (star (x : Matrix n n ℂ)) = star (regTrace₀ A x)
    rw [star_eq_conjTranspose, regTrace₀_conjTranspose]
  sa i := Subtype.ext (by
    show star (saBasis A i) = saBasis A i
    rw [star_eq_conjTranspose, saBasis_sa])
  orthonormal i j := saBasis_orthonormal A i j
  expand a := Subtype.ext (by
    show ((∑ i, regTrace₀ A (saBasis A i * a) • (⟨saBasis A i, saBasis_mem A i⟩ : A) : A) :
      Matrix n n ℂ) = a
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    exact saBasis_expand A a.2)
  sum_sq := Subtype.ext (by
    show ((∑ i, (⟨saBasis A i, saBasis_mem A i⟩ : A) * ⟨saBasis A i, saBasis_mem A i⟩ : A) :
      Matrix n n ℂ) = 1
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
    exact sum_sq_saBasis A)

end SymPlGH.Evaluation.Odd.Fine
