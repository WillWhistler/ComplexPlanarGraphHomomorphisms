module

public import SymPlGH.Paper.Section15CentreLoopsClosed
public import SymPlGH.Paper.Section15LoopsMulAssoc
public import SymPlGH.Paper.Section15LoopsGradeZeroGram
public import SymPlGH.Evaluation.Ordinary.ProbeOddRange
public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15StepsLiftsLaws

@[expose] public section

/-!
# Section 15.12, Lemmas 15.63, 15.64 and 15.67: the product of the centre

The range of the projection `Z = Q Λ` of the centre is closed under the product `m` of the doubled wire: the part of
grade zero is (`m (Q ⊗ Q) m^* = s⁻¹ Q`, Lemma 15.63), and so are the loops (Step 4 (ii)). Read through an isometry `ι`
onto the range of `Z`, the compression `m₀ = ι^* m (ι ⊗ ι)` is an associative product with the two-sided unit
`ι^* 𝟙`; its Gram is a positive multiple `c` of the identity, so `c^{-1/2} m₀` and `c^{1/2} ι^* 𝟙` form a special
dagger Frobenius algebra. The product is unchanged when preceded by the passage of the centre through itself. The
product and the unit of the doubled wire are maps of `𝔉₁`.

* `range_of_gram`: a map whose Gram is a multiple of a projection has its range in the range of the projection;
* `gradeZero_mul_closed`, `centre_mul_closed`: the closure under the product;
* `centreMul₀`, `centreUnit₀`, `centreMul₀_intertwine`, `centreMul₀_assoc`, `centreMul₀_left_unit`,
  `centreMul₀_right_unit`: the compressed product and its unit;
* `centre_cross_comm`, `centreMul₀_self`: the product is unchanged by the self-passage;
* `centreMul₀_gram`, `centre_laws`: the normalised product and unit form a special dagger Frobenius algebra;
* `loopMulJ_fineMap`, `loopOnes_fineMap`, `compress_loopMulJ`: the product and the unit as maps of `𝔉₁`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A map whose Gram is a multiple of a projection has its range in the range of the projection.** -/
theorem range_of_gram {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] {Mx : Matrix A B ℂ} {P : Matrix A A ℂ}
    {s : ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (h : Mx * Mxᴴ = s • P) : P * Mx = Mx := by
  set Bm := (1 - P) * Mx with hB
  have hg : Bm * Bmᴴ = 0 := by
    rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mx, h, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hP, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, smul_zero,
      Matrix.mul_zero]
  have hB0 : Bmᴴ = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_conjTranspose]
    exact hg
  have : Bm = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose Bm, hB0, Matrix.conjTranspose_zero]
  rw [hB, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
  exact this.symm

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

theorem loop_kron_mulVec_tv {A B : Type} [Fintype B] (P P' : Matrix A B ℂ) (x y : B → ℂ) :
    (P ⊗ₖ P') *ᵥ tv x y = tv (P *ᵥ x) (P' *ᵥ y) := by
  funext ⟨a, a'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, tv]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The part of grade zero of the doubled wire is closed under the product** (Lemma 15.63). -/
theorem gradeZero_mul_closed (b : Bool) {x y : stringWire d (loopWord b) → ℂ}
    (hx : gradeZeroProj d (loopWord b) *ᵥ x = x) (hy : gradeZeroProj d (loopWord b) *ᵥ y = y) :
    gradeZeroProj d (loopWord b) *ᵥ (loopMul d b *ᵥ tv x y) = loopMul d b *ᵥ tv x y := by
  have hQ := gradeZeroProj_isOrth d (loopWord b)
  have hg : (loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b))) *
      (loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)))ᴴ =
      (((fineCount d b * fineCount d (!b) : ℕ) : ℂ))⁻¹ • gradeZeroProj d (loopWord b) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, hQ.hermitian, Matrix.mul_assoc,
      ← Matrix.mul_assoc (gradeZeroProj d _ ⊗ₖ gradeZeroProj d _), ← Matrix.mul_kronecker_mul, hQ.idempotent,
      ← Matrix.mul_assoc, loopMul_gram]
  have hr := range_of_gram hQ.hermitian hQ.idempotent hg
  have e : tv x y = (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b)) *ᵥ tv x y := by
    rw [loop_kron_mulVec_tv, hx, hy]
  have e2 : loopMul d b *ᵥ tv x y =
      (loopMul d b * (gradeZeroProj d (loopWord b) ⊗ₖ gradeZeroProj d (loopWord b))) *ᵥ tv x y := by
    rw [← Matrix.mulVec_mulVec, ← e]
  rw [e2, Matrix.mulVec_mulVec, hr]

theorem centre_fixed (b : Bool) {x : stringWire d (loopWord b) → ℂ} (hx : centreProj d b *ᵥ x = x) :
    gradeZeroProj d (loopWord b) *ᵥ x = x ∧ loopProj d b *ᵥ x = x := by
  have hQ := gradeZeroProj_isOrth d (loopWord b)
  have hL := (loopProj_spec d b).2.2.2.1
  have hc := loopProj_comm d b
  constructor
  · rw [← hx, centreProj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQ.idempotent]
  · rw [← hx, centreProj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hL.idempotent]

theorem centre_fixed_of (b : Bool) {x : stringWire d (loopWord b) → ℂ} (hq : gradeZeroProj d (loopWord b) *ᵥ x = x)
    (hl : loopProj d b *ᵥ x = x) : centreProj d b *ᵥ x = x := by
  rw [centreProj, ← Matrix.mulVec_mulVec, hl, hq]

/-- **The centre is closed under the product** (Lemmas 15.63, 15.64). -/
theorem centre_mul_closed (b : Bool) {x y : stringWire d (loopWord b) → ℂ} (hx : centreProj d b *ᵥ x = x)
    (hy : centreProj d b *ᵥ y = y) : centreProj d b *ᵥ (loopMul d b *ᵥ tv x y) = loopMul d b *ᵥ tv x y := by
  obtain ⟨hxq, hxl⟩ := centre_fixed d b hx
  obtain ⟨hyq, hyl⟩ := centre_fixed d b hy
  exact centre_fixed_of d b (gradeZero_mul_closed d b hxq hyq) (loopProj_mul_closed d b (loopMul_assoc d b) hxl hyl)

/-! ### Products from their values on tensors -/

section Tensors

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem tv_single (a c : Y) : tv (Pi.single a (1 : ℂ)) (Pi.single c 1) = Pi.single (a, c) 1 := by
  funext ⟨x, y⟩
  simp only [tv, Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem loop_matrix_ext_mulVec {Z : Type} {M N : Matrix Z Y ℂ} (h : ∀ j, M *ᵥ Pi.single j 1 = N *ᵥ Pi.single j 1) :
    M = N := by
  ext i j
  have e := congrFun (h j) i
  simpa [Matrix.mulVec_single_one] using e

/-- **Associativity of a product from its values on tensors.** -/
theorem assoc_of_tv (m : Matrix Y (Y × Y) ℂ)
    (h : ∀ u v w : Y → ℂ, m *ᵥ tv (m *ᵥ tv u v) w = m *ᵥ tv u (m *ᵥ tv v w)) :
    m * multiplyFirstPair m = m * ((1 : Matrix Y Y ℂ) ⊗ₖ m) := by
  refine loop_matrix_ext_mulVec fun ⟨a, b, c⟩ => ?_
  have e : (Pi.single (a, (b, c)) (1 : ℂ) : Y × (Y × Y) → ℂ) =
      fun p => (Pi.single a (1 : ℂ) : Y → ℂ) p.1 * ((Pi.single b (1 : ℂ) : Y → ℂ) p.2.1 *
        (Pi.single c (1 : ℂ) : Y → ℂ) p.2.2) := by
    funext ⟨x, y, z⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, firstPair_mulVec, oneKron_mulVec, h]

theorem insertLeftUnit_mulVec (η : Matrix Y Unit ℂ) (v : Y → ℂ) :
    insertLeftUnit η *ᵥ v = tv (fun y => η y ()) v := by
  funext ⟨x, y⟩
  simp only [insertLeftUnit, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, tv, id]
  rw [Finset.sum_eq_single y (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ y) h)]
  simp

theorem insertRightUnit_mulVec (η : Matrix Y Unit ℂ) (v : Y → ℂ) :
    insertRightUnit η *ᵥ v = tv v (fun y => η y ()) := by
  funext ⟨x, y⟩
  simp only [insertRightUnit, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, tv, id]
  rw [Finset.sum_eq_single x (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ x) h)]
  simp [mul_comm]

end Tensors

/-! ### The compressed product -/

section Compressed

variable (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo] (ι : Matrix (stringWire d (loopWord b)) Xo ℂ)

/-- **The product of the centre, read through an isometry `ι` onto its range**: `m₀ = ι^* m (ι ⊗ ι)`. -/
def centreMul₀ : Matrix Xo (Xo × Xo) ℂ := ιᴴ * loopMul d b * (ι ⊗ₖ ι)

/-- **The unit of the centre**, `ι^* 𝟙`. -/
def centreUnit₀ : Matrix Xo Unit ℂ := ιᴴ * loopOnes d b

variable {d b ι}

theorem centre_mul_iso (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) : centreProj d b * ι = ι := by
  rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]

/-- **The centre is closed under the product**, on the isometry: `m (ι ⊗ ι) = ι m₀`. -/
theorem centreMul₀_intertwine (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    loopMul d b * (ι ⊗ₖ ι) = ι * centreMul₀ d b ι := by
  have hZι := centre_mul_iso hι hp
  refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
  have hfix : ∀ j : Xo, centreProj d b *ᵥ (ι *ᵥ Pi.single j 1) = ι *ᵥ Pi.single j 1 := fun j => by
    rw [Matrix.mulVec_mulVec, hZι]
  have e1 : (ι ⊗ₖ ι) *ᵥ Pi.single (a, c) 1 = tv (ι *ᵥ Pi.single a 1) (ι *ᵥ Pi.single c 1) := by
    rw [← tv_single, loop_kron_mulVec_tv]
  rw [← Matrix.mulVec_mulVec, e1, centreMul₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, centre_mul_closed d b (hfix a) (hfix c)]

theorem centreMul₀_tv (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) (u v : Xo → ℂ) :
    ι *ᵥ (centreMul₀ d b ι *ᵥ tv u v) = loopMul d b *ᵥ tv (ι *ᵥ u) (ι *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← centreMul₀_intertwine hι hp, ← Matrix.mulVec_mulVec, loop_kron_mulVec_tv]

/-- **The product of the centre is associative.** -/
theorem centreMul₀_assoc (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    centreMul₀ d b ι * multiplyFirstPair (centreMul₀ d b ι) =
      centreMul₀ d b ι * ((1 : Matrix Xo Xo ℂ) ⊗ₖ centreMul₀ d b ι) := by
  refine assoc_of_tv _ fun u v w => ?_
  have inj : ∀ x y : Xo → ℂ, ι *ᵥ x = ι *ᵥ y → x = y := fun x y h => by
    have := congrArg (fun z => ιᴴ *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, hι, Matrix.one_mulVec] using this
  apply inj
  rw [centreMul₀_tv hι hp, centreMul₀_tv hι hp, centreMul₀_tv hι hp, centreMul₀_tv hι hp,
    assoc_vec (loopMul_assoc d b)]

/-- **The passage of the doubled wire through itself keeps `Z ⊗ Z`** (Lemma 15.44(ii), proof): `Z` is a realisable
projection below the part of grade zero. -/
theorem centre_cross_comm :
    loopCross d b * (centreProj d b ⊗ₖ centreProj d b) = (centreProj d b ⊗ₖ centreProj d b) * loopCross d b := by
  set Pz := GradeZeroString.ofActual d (loopWord b) (gradeZeroProj_actual d (loopWord b))
  obtain ⟨hh, hi, hP, hmem, -⟩ := centreProj_spec d b
  have hP' : Pz.P * centreProj d b = centreProj d b := hP
  have heP : centreProj d b * Pz.P = centreProj d b := by
    have h := congrArg Matrix.conjTranspose hP
    rwa [Matrix.conjTranspose_mul, hh, (gradeZeroProj_isOrth d (loopWord b)).hermitian] at h
  exact symm_ranges (loopCross d b) (loopCross d b) Pz.P (centreProj d b) Pz.P (centreProj d b)
    (stringCross_symm _ _ Pz Pz) (stringCross_symm _ _ Pz Pz) (stringCross_intertwine _ _ Pz Pz)
    (stringCross_intertwine _ _ Pz Pz) (stringCross_wireProj _ _ Pz Pz hmem hi)
    (stringCross_wireProj _ _ Pz Pz hmem hi) hP' heP hP' heP

/-- **The product of the centre is unchanged when preceded by the passage of the centre through itself**: on
`Z ⊗ Z` the passage keeps `Z ⊗ Z`, and an element of the part of grade zero times a loop is unchanged by it. -/
theorem centreMul₀_self (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    centreMul₀ d b ι * ((ιᴴ ⊗ₖ ιᴴ) * loopCross d b * (ι ⊗ₖ ι)) = centreMul₀ d b ι := by
  have hZι := centre_mul_iso hι hp
  have hk : (ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ) = centreProj d b ⊗ₖ centreProj d b := by
    rw [← Matrix.mul_kronecker_mul, hp]
  have hkι : (centreProj d b ⊗ₖ centreProj d b) * (ι ⊗ₖ ι) = ι ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, hZι]
  have hfix : ∀ j : Xo, centreProj d b *ᵥ (ι *ᵥ Pi.single j 1) = ι *ᵥ Pi.single j 1 := fun j => by
    rw [Matrix.mulVec_mulVec, hZι]
  have hloop : loopMul d b * loopCross d b * (ι ⊗ₖ ι) = loopMul d b * (ι ⊗ₖ ι) := by
    refine loop_matrix_ext_mulVec fun ⟨a, c⟩ => ?_
    have e1 : (ι ⊗ₖ ι) *ᵥ Pi.single (a, c) 1 = tv (ι *ᵥ Pi.single a 1) (ι *ᵥ Pi.single c 1) := by
      rw [← tv_single, loop_kron_mulVec_tv]
    simp only [← Matrix.mulVec_mulVec, e1]
    obtain ⟨hq, -⟩ := centre_fixed d b (hfix a)
    obtain ⟨-, hl⟩ := centre_fixed d b (hfix c)
    exact ((isLoop_iff_loopProj d b _).mpr hl _ hq).symm
  unfold centreMul₀
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ι ⊗ₖ ι) (ιᴴ ⊗ₖ ιᴴ), hk, ← Matrix.mul_assoc (centreProj d b ⊗ₖ centreProj d b), ← centre_cross_comm,
    Matrix.mul_assoc (loopCross d b), hkι, ← Matrix.mul_assoc (loopMul d b), hloop]

theorem centreUnit₀_vec (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    ι *ᵥ (fun x => centreUnit₀ d b ι x ()) = fun _ => 1 := by
  have h1 := (centreProj_spec d b).2.2.2.2
  funext w
  have e : (ι * centreUnit₀ d b ι) w () = 1 := by
    rw [centreUnit₀, ← Matrix.mul_assoc, hp]
    have := congrFun h1 w
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using e

theorem loopMul_ones_left (x : stringWire d (loopWord b) → ℂ) : loopMul d b *ᵥ tv (fun _ => 1) x = x := by
  funext z
  rw [mulVec_tv_apply]
  simp only [one_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, loopMul_left_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem loopMul_ones_right (x : stringWire d (loopWord b) → ℂ) : loopMul d b *ᵥ tv x (fun _ => 1) = x := by
  funext z
  rw [mulVec_tv_apply]
  simp only [mul_one, ← Finset.sum_mul, loopMul_right_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem centreMul₀_left_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    centreMul₀ d b ι * insertLeftUnit (centreUnit₀ d b ι) = 1 := by
  refine loop_matrix_ext_mulVec fun j => ?_
  have inj : ∀ x y : Xo → ℂ, ι *ᵥ x = ι *ᵥ y → x = y := fun x y h => by
    have := congrArg (fun z => ιᴴ *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, hι, Matrix.one_mulVec] using this
  apply inj
  rw [← Matrix.mulVec_mulVec, insertLeftUnit_mulVec, centreMul₀_tv hι hp, centreUnit₀_vec hι hp, loopMul_ones_left,
    Matrix.one_mulVec]

theorem centreMul₀_right_unit (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    centreMul₀ d b ι * insertRightUnit (centreUnit₀ d b ι) = 1 := by
  refine loop_matrix_ext_mulVec fun j => ?_
  have inj : ∀ x y : Xo → ℂ, ι *ᵥ x = ι *ᵥ y → x = y := fun x y h => by
    have := congrArg (fun z => ιᴴ *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, hι, Matrix.one_mulVec] using this
  apply inj
  rw [← Matrix.mulVec_mulVec, insertRightUnit_mulVec, centreMul₀_tv hι hp, centreUnit₀_vec hι hp,
    loopMul_ones_right, Matrix.one_mulVec]

end Compressed

section Special

variable (b : Bool) {r : ℕ} (ι : Matrix (stringWire d (loopWord b)) (Fin r) ℂ)

theorem insertLeftUnit_smul {Y : Type} [Fintype Y] [DecidableEq Y] (s : ℂ) (η : Matrix Y Unit ℂ) :
    insertLeftUnit (s • η) = s • insertLeftUnit η := by
  ext p i
  simp [insertLeftUnit, kroneckerMap_apply, mul_assoc]

theorem insertRightUnit_smul {Y : Type} [Fintype Y] [DecidableEq Y] (s : ℂ) (η : Matrix Y Unit ℂ) :
    insertRightUnit (s • η) = s • insertRightUnit η := by
  ext p i
  simp [insertRightUnit, kroneckerMap_apply, mul_left_comm]

theorem multiplyFirstPair_smul {Y : Type} [Fintype Y] [DecidableEq Y] (s : ℂ) (m : Matrix Y (Y × Y) ℂ) :
    multiplyFirstPair (s • m) = s • multiplyFirstPair m := by
  ext p i
  simp [multiplyFirstPair, kroneckerMap_apply, mul_assoc]

variable {d b ι}

/-- **The Gram of the product of the centre is a positive multiple of the identity**, by finite type: it is a
positive map of finite type, invertible since the product has a right inverse. -/
theorem centreMul₀_gram (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) :
    ∃ c : ℝ, 0 < c ∧ centreMul₀ d b ι * (centreMul₀ d b ι)ᴴ = (c : ℂ) • 1 := by
  set m0 := centreMul₀ d b ι with hm0
  set Tm := m0 * m0ᴴ with hTm
  have hR := centreMul₀_right_unit hι hp
  set R := insertRightUnit (centreUnit₀ d b ι)
  have psd : Tm.PosSemidef := by
    have : Tm = (m0ᴴ)ᴴ * m0ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have hZ := (centreProj_spec d b)
  have hZb : BankMap (BankWire.string d (loopWord b)) (BankWire.string d (loopWord b)) (centreProj d b) :=
    BankMap.of_mem hZ.2.2.2.1
  set H := centreProj d b * loopMul d b * (centreProj d b ⊗ₖ centreProj d b) * (loopMul d b)ᴴ * centreProj d b
    with hH
  have hHb : BankMap (BankWire.string d (loopWord b)) (BankWire.string d (loopWord b)) H := by
    have h := ((((hZb.comp (bankMap_loopMul d b).adj).comp (hZb.tens hZb)).comp (bankMap_loopMul d b)).comp hZb)
    refine h.congr ?_
    simp only [hH, Matrix.mul_assoc]
  have hfin : SymPlGH.Evaluation.Frames.FinitePowerRays H := finitePowerRays_of_bankMap d hHb
  have hZι : centreProj d b * ι = ι := centre_mul_iso hι hp
  have hιZ : ιᴴ * centreProj d b = ιᴴ := by
    have := congrArg Matrix.conjTranspose hZι
    rwa [Matrix.conjTranspose_mul, hZ.1] at this
  have hZZ : centreProj d b * centreProj d b = centreProj d b := hZ.2.1
  have hcomm : H * (ι * ιᴴ) = ι * ιᴴ * H := by
    rw [hp]
    simp only [hH, Matrix.mul_assoc, hZZ]
    rw [← Matrix.mul_assoc (centreProj d b) (centreProj d b), hZZ]
  have hT : Tm = ιᴴ * H * ι := by
    rw [hTm, hm0, centreMul₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
    simp only [hH, Matrix.mul_assoc]
    rw [hZι, ← Matrix.mul_assoc ιᴴ (centreProj d b), hιZ, ← hp, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  have hfinT : SymPlGH.Evaluation.Frames.FinitePowerRays Tm := by
    rw [hT]
    exact SymPlGH.Evaluation.Ordinary.finitePowerRays_compress hfin ι hι hcomm
  have hRm : m0 * R = 1 := hR
  rcases SymPlGH.Evaluation.Frames.powers_rule psd hfinT with h0 | ⟨c, hc, P, hP, hcP⟩
  · -- `m0ᴴ = 0`, so `1 = Rᴴ m0ᴴ = 0`
    have hm : m0ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [Matrix.conjTranspose_conjTranspose]
      exact h0
    have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
      have := congrArg Matrix.conjTranspose hRm
      rw [Matrix.conjTranspose_mul, hm, Matrix.mul_zero, Matrix.conjTranspose_one] at this
      exact this.symm
    refine ⟨1, one_pos, ?_⟩
    rw [h0, h1, smul_zero]
  · refine ⟨c, hc, ?_⟩
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    -- `m0ᴴ (1 - P) = 0`
    have hg : ((m0ᴴ * (1 - P))ᴴ * (m0ᴴ * (1 - P))) = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc m0, ← hTm, hcP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.hermitian,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hP.idempotent, sub_self, smul_zero, Matrix.mul_zero]
    have h0 : m0ᴴ * (1 - P) = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hg
    have hP1 : P = 1 := by
      have e : (1 : Matrix (Fin r) (Fin r) ℂ) - P = Rᴴ * (m0ᴴ * (1 - P)) := by
        rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hRm, Matrix.conjTranspose_one, Matrix.one_mul]
      rw [h0, Matrix.mul_zero, sub_eq_zero] at e
      exact e.symm
    rw [hcP, hP1]

/-- **The normalised product of the centre has the laws of a special dagger Frobenius algebra**: for the positive
number `c` of its Gram, `c^{-1/2} m₀` with the unit `c^{1/2} ι^* 𝟙`. -/
theorem centre_laws (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = centreProj d b) {c : ℝ} (hc : 0 < c)
    (hg : centreMul₀ d b ι * (centreMul₀ d b ι)ᴴ = (c : ℂ) • 1) :
    SpecialDaggerFrobeniusMatrix ((((Real.sqrt c : ℝ) : ℂ))⁻¹ • centreMul₀ d b ι)
      (((Real.sqrt c : ℝ) : ℂ) • centreUnit₀ d b ι) 1 := by
  set s : ℂ := ((Real.sqrt c : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  have hss : s⁻¹ * star s⁻¹ * (c : ℂ) = 1 := by
    rw [hs, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc.le, inv_mul_cancel₀ (by exact_mod_cast hc.ne')]
  refine specialDaggerFrobenius_of_assoc_unit_special _ _ ?_ ?_ ?_ ?_
  · rw [insertLeftUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      centreMul₀_left_unit hι hp]
  · rw [insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      centreMul₀_right_unit hι hp]
  · rw [multiplyFirstPair_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, centreMul₀_assoc hι hp]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg, smul_smul, smul_smul, hss, one_smul]

end Special

/-! ### The product of the doubled wire as a map of `𝔉₁` -/

section Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

variable (d) in
/-- `1 ⊗ τ ⊗ 1` on `𝖢 𝖢`. -/
def loopMulG1 (b : Bool) :
    Matrix (stringWire d ([(b, false), (b, false)] ++ [(!b, false), (!b, false)]))
      (stringWire d (loopWord b ++ loopWord b)) ℂ :=
  ((1 : Matrix (stringWire d [(b, false)]) (stringWire d [(b, false)]) ℂ) ⊗ₖ
    ((strPass d (!b) b ⊗ₖ (1 : Matrix (stringWire d [(!b, false)]) (stringWire d [(!b, false)]) ℂ)).submatrix
      (stringAppendEquiv d [(b, false), (!b, false)] [(!b, false)])
      (stringAppendEquiv d [(!b, false), (b, false)] [(!b, false)]))).submatrix
    (stringAppendEquiv d [(b, false)] ([(b, false), (!b, false)] ++ [(!b, false)]))
    (stringAppendEquiv d [(b, false)] ([(!b, false), (b, false)] ++ [(!b, false)]))

variable (d) in
/-- `μ ⊗ μ` on `F_b F_b F_{!b} F_{!b}`. -/
def loopMulG2 (b : Bool) :
    Matrix (stringWire d (loopWord b))
      (stringWire d ([(b, false), (b, false)] ++ [(!b, false), (!b, false)])) ℂ :=
  (strMul d b ⊗ₖ strMul d (!b)).submatrix (stringAppendEquiv d [(b, false)] [(!b, false)])
    (stringAppendEquiv d [(b, false), (b, false)] [(!b, false), (!b, false)])

theorem loopMulG_fineMap (b : Bool) :
    FineMap M d sort pc FP (loopWord b ++ loopWord b) (loopWord b) (loopMulG2 d b * loopMulG1 d b) :=
  FineMap.comp (FineMap.juxt (FineMap.id [(b, false)]) (FineMap.juxt (FineMap.pass (!b) b) (FineMap.id [(!b, false)])))
    (FineMap.juxt (FineMap.mul b) (FineMap.mul (!b)))

theorem strMul_pt (b : Bool) (u v w : fineWire d b) :
    strMul d b (u, ()) (v, (w, ())) = if u = v ∧ u = w then 1 else 0 := rfl

theorem strPass_pt (i j : Bool) (u : fineWire d j) (v : fineWire d i) (w : fineWire d i) (t : fineWire d j) :
    strPass d i j (u, (v, ())) (w, (t, ())) = finePass d i j (u, v) (w, t) := rfl

theorem loopMulG_eq (b : Bool) : loopMulG2 d b * loopMulG1 d b = loopMulJ d b := by
  ext z x
  have hr : loopMulJ d b z x = if z.1 = x.1 ∧ z.2.1 = x.2.2.2.1 then
      finePass d (!b) b (z.1, z.2.1) (x.2.1, x.2.2.1) else 0 := by
    simp only [loopMulJ, Matrix.submatrix_apply, id, loopMul_apply, loopPair_apply]
    rfl
  rw [hr]
  show ∑ mid : fineWire d b × (fineWire d b × (fineWire d (!b) × (fineWire d (!b) × Unit))),
      (strMul d b (z.1, ()) (mid.1, (mid.2.1, ())) * strMul d (!b) (z.2.1, ()) (mid.2.2.1, (mid.2.2.2.1, ()))) *
      ((1 : Matrix (fineWire d b × Unit) (fineWire d b × Unit) ℂ) (mid.1, ()) (x.1, ()) *
        (strPass d (!b) b (mid.2.1, (mid.2.2.1, ())) (x.2.1, (x.2.2.1, ())) *
          (1 : Matrix (fineWire d (!b) × Unit) (fineWire d (!b) × Unit) ℂ) (mid.2.2.2.1, ()) (x.2.2.2.1, ()))) = _
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  simp only [Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton]
  simp only [ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  trans ∑ x1 : fineWire d b, ∑ x2 : fineWire d b, ∑ x3 : fineWire d (!b), if x1 = x.1 then
    (if z.1 = x1 ∧ z.1 = x2 then (1 : ℂ) else 0) * (if z.2.1 = x3 ∧ z.2.1 = x.2.2.2.1 then (1 : ℂ) else 0) *
      finePass d (!b) b (x2, x3) (x.2.1, x.2.2.1) else 0
  · rfl
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  by_cases h1 : z.1 = x.1
  · by_cases h2 : z.2.1 = x.2.2.2.1
    · simp only [h1, h2, true_and, and_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp [h2]
  · simp [h1]

/-- The compression of the product of the doubled wire, read on the juxtaposed string, is `m₀`. -/
theorem compress_loopMulJ {b : Bool} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (ι : Matrix (stringWire d (loopWord b)) Xo ℂ) :
    ιᴴ * loopMulJ d b * (ι ⊗ₖ ι).submatrix (stringAppendEquiv d (loopWord b) (loopWord b)) id = centreMul₀ d b ι := by
  rw [loopMulJ, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← Matrix.mul_assoc]
  rfl

/-- The product of the doubled wire, read on the juxtaposed string, is a map of `𝔉₁`. -/
theorem loopMulJ_fineMap (b : Bool) :
    FineMap M d sort pc FP (loopWord b ++ loopWord b) (loopWord b) (loopMulJ d b) := by
  rw [← loopMulG_eq]
  exact loopMulG_fineMap b

/-- The unit `𝟙` of the doubled wire is a map of `𝔉₁`: the juxtaposition of the units of the two sides. -/
theorem loopOnes_fineMap (b : Bool) : FineMap M d sort pc FP [] (loopWord b) (loopOnes d b) := by
  have h := FineMap.juxt (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) (FineMap.unit b) (FineMap.unit (!b))
  have e : (strUnit d b ⊗ₖ strUnit d (!b)).submatrix (stringAppendEquiv d [(b, false)] [(!b, false)])
      (stringAppendEquiv d [] []) = loopOnes d b := by
    ext z u
    simp [strUnit]
    rfl
  rw [e] at h
  exact h

end Fine

end SymPlGH.Paper.Section15Steps
