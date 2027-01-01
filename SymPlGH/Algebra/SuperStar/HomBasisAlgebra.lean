module

public import SymPlGH.Algebra.SuperStar.Chart
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.Super.CommutantExpectation
public import SymPlGH.Algebra.Super.Blocks

/-!
# The finite `*`-superalgebra of a graded `*`-subalgebra of matrices (Lemma 15.17)

Lemmas 15.17 and 15.21 (a
special dagger Frobenius algebra with standard trace).

A graded unital `*`-subalgebra `A ⊆ End(ℂ^n)` (`GradedStarSub`) with a homogeneous basis `v`, orthonormal for the
trace form `Tr(xᴴ y)` (`HomBasis`), is a finite `*`-superalgebra in the coordinates of `v`
(`FinSuperStarAlgebra.ofHomBasis`). The coordinate map `x ↦ ∑ x_i v_i` (`homMat`) is a linear isometry onto `A`
with inverse `X ↦ (Tr(v_iᴴ X))_i` (`homVec`) on `A`; it carries the product, the unit, the star and the parity
`diag((-1)^{|v_i|})` to the matrix product, the identity, the adjoint and the conjugation by the grading
operator, and the trace to the matrix trace.

* `ofHomBasis_gradedSimple`: the algebra is graded-simple when `A` is. A vector `t` that commutes with the even
  coordinates and supercommutes with the odd ones gives a matrix `T = ∑ t_i v_i` in the graded commutant of `A`
  (`mem_gradedCommutant_of_conds`), hence a scalar.
* `ofHomBasis_τ`, `ofHomBasis_τ_u`: the trace is the matrix trace; the trace of the unit is `n`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2}

/-! ### A matrix condition for the graded commutant -/

/-- **An element commuting with the even elements and supercommuting with the odd ones lies in the graded
commutant.** For a set `S` of matrices containing the even and odd parts of its elements, a matrix `T` with
`Y T = T Y` for even `Y ∈ S` and `Y T = (Γ T Γ) Y` for odd `Y ∈ S` supercommutes with every element of `S`. -/
theorem mem_gradedCommutant_of_conds {S : Set (Matrix n n ℂ)}
    (hS : ∀ Y ∈ S, evenPart par Y ∈ S ∧ oddPart par Y ∈ S) {T : Matrix n n ℂ}
    (hE : ∀ Y ∈ S, gradingOp par * Y * gradingOp par = Y → Y * T = T * Y)
    (hO : ∀ Y ∈ S, gradingOp par * Y * gradingOp par = -Y →
      Y * T = (gradingOp par * T * gradingOp par) * Y) :
    T ∈ gradedCommutant par S := by
  intro Y hY
  set Γ := gradingOp par with hΓ
  have ΓΓ : Γ * Γ = 1 := gradingOp_mul_self
  set T' := Γ * T * Γ with hT'
  have conjMul : ∀ X Z : Matrix n n ℂ, Γ * (X * Z) * Γ = (Γ * X * Γ) * (Γ * Z * Γ) := by
    intro X Z
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Γ Γ, ΓΓ, Matrix.one_mul]
  have conjConj : ∀ X : Matrix n n ℂ, Γ * (Γ * X * Γ) * Γ = X := by
    intro X
    simp only [← Matrix.mul_assoc, ΓΓ, Matrix.one_mul]
    rw [Matrix.mul_assoc, ΓΓ, Matrix.mul_one]
  set Y₀ := evenPart par Y with hY₀
  set Y₁ := oddPart par Y with hY₁
  have hY₀S := (hS Y hY).1
  have hY₁S := (hS Y hY).2
  have c0 : Γ * Y₀ * Γ = Y₀ := by
    have := (isHom_evenPart (par := par) Y).conj
    rwa [sgn_zero, one_smul] at this
  have c1 : Γ * Y₁ * Γ = -Y₁ := by
    have := (isHom_oddPart (par := par) Y).conj
    rwa [sgn_one, neg_one_smul] at this
  have e1 : Y₀ * T = T * Y₀ := hE Y₀ hY₀S c0
  have e2 : Y₀ * T' = T' * Y₀ := by
    have h := congrArg (fun X => Γ * X * Γ) e1
    rwa [conjMul, conjMul, c0] at h
  have o1 : Y₁ * T = T' * Y₁ := hO Y₁ hY₁S c1
  have o2 : Y₁ * T' = T * Y₁ := by
    have h := congrArg (fun X => Γ * X * Γ) o1
    rw [conjMul, conjMul, c1, conjConj, Matrix.neg_mul, Matrix.mul_neg] at h
    exact neg_injective h
  have hYsum : Y = Y₀ + Y₁ := (evenPart_add_oddPart Y).symm
  have hev : evenPart par T = (1 / 2 : ℂ) • (T + T') := rfl
  have hod : oddPart par T = (1 / 2 : ℂ) • (T - T') := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hev, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [hYsum, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      ← e1, ← e2, ← o1, ← o2]
    abel
  · rw [hod, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.sub_mul, Matrix.mul_sub, e1, e2]
  · rw [hod, Matrix.smul_mul, Matrix.mul_smul, ← smul_neg]
    congr 1
    rw [Matrix.sub_mul, Matrix.mul_sub, ← o1, ← o2, neg_sub]

/-! ### Coordinates in a homogeneous orthonormal basis -/

section Coordinates

variable {A : GradedStarSub par} (b : HomBasis A)

/-- The matrix with coordinates `x` in the basis `v`. -/
def homMat (x : Fin b.k → ℂ) : Matrix n n ℂ := ∑ i, x i • b.v i

/-- The coordinates of a matrix in the basis `v`. -/
def homVec (X : Matrix n n ℂ) : Fin b.k → ℂ := fun i => ((b.v i)ᴴ * X).trace

/-- Taking coordinates of the matrix with given coordinates recovers them. -/
theorem homVec_homMat (x : Fin b.k → ℂ) : homVec b (homMat b x) = x := by
  funext l
  simp only [homVec, homMat, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, b.orth, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The matrix of a coordinate vector lies in the algebra. -/
theorem homMat_mem (x : Fin b.k → ℂ) : homMat b x ∈ A.carrier :=
  A.carrier.sum_mem fun i _ => A.carrier.smul_mem (b.mem i) (x i)

/-- Reading an element of the subalgebra in the homogeneous basis and reassembling it gives the
    element back. -/
theorem homMat_homVec {X : Matrix n n ℂ} (hX : X ∈ A.carrier) : homMat b (homVec b X) = X := by
  have hs : X ∈ Submodule.span ℂ (Set.range b.v) := by rw [b.span]; exact hX
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  change homMat b (homVec b (homMat b c)) = homMat b c
  rw [homVec_homMat]

/-- The map from coordinates to matrices is injective. -/
theorem homMat_injective : Function.Injective (homMat b) := fun x y h => by
  rw [← homVec_homMat b x, h, homVec_homMat]

/-- The map from coordinates to matrices is additive. -/
theorem homMat_add (x y : Fin b.k → ℂ) : homMat b (x + y) = homMat b x + homMat b y := by
  simp only [homMat, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The map from coordinates to matrices is linear over `ℂ`. -/
theorem homMat_smul (c : ℂ) (x : Fin b.k → ℂ) : homMat b (c • x) = c • homMat b x := by
  simp only [homMat, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- Taking coordinates in the homogeneous basis commutes with scalar multiplication. -/
theorem homVec_smul (c : ℂ) (X : Matrix n n ℂ) : homVec b (c • X) = c • homVec b X := by
  funext i
  simp only [homVec, Matrix.mul_smul, trace_smul, Pi.smul_apply]

/-- The coordinates are orthonormal: `Tr(Xᴴ Y)` is the inner product of the coordinates. -/
theorem trace_homMat (x y : Fin b.k → ℂ) :
    ((homMat b x)ᴴ * homMat b y).trace = FinSuperStarAlgebra.inner x y := by
  have h : ((homMat b x)ᴴ * homMat b y).trace = ∑ i, star (x i) * homVec b (homMat b y) i := by
    simp only [homMat, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul, trace_sum,
      trace_smul, smul_eq_mul, homVec]
  rw [h, homVec_homMat]
  rfl

/-- The conjugation by the grading operator in coordinates. -/
theorem gradingOp_conj_homMat (x : Fin b.k → ℂ) :
    gradingOp par * homMat b x * gradingOp par =
      homMat b (diagonal (fun i => sgn (b.pv i)) *ᵥ x) := by
  simp only [homMat, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, (b.hom _).conj,
    smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, mul_comm]

/-- The product in coordinates: `(m)_{l, (i, j)} = Tr(v_lᴴ v_i v_j)`. -/
def homMul : Matrix (Fin b.k) (Fin b.k × Fin b.k) ℂ :=
  Matrix.of fun l ij => ((b.v l)ᴴ * (b.v ij.1 * b.v ij.2)).trace

/-- The star in coordinates: `(st)_{l, i} = Tr(v_lᴴ v_iᴴ)`. -/
def homSt : Matrix (Fin b.k) (Fin b.k) ℂ :=
  Matrix.of fun l i => ((b.v l)ᴴ * (b.v i)ᴴ).trace

/-- The structure tensor applied to a pure tensor gives the coordinates of the product. -/
theorem homMul_mulVec (x y : Fin b.k → ℂ) :
    homMul b *ᵥ vecTensor x y = homVec b (homMat b x * homMat b y) := by
  funext l
  simp only [homMul, mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, of_apply, homVec, homMat]
  rw [Finset.sum_mul_sum, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The star matrix applied to the conjugate of coordinates gives the coordinates of the conjugate
    transpose. -/
theorem homSt_mulVec (x : Fin b.k → ℂ) : homSt b *ᵥ star x = homVec b (homMat b x)ᴴ := by
  funext l
  simp only [homSt, mulVec, dotProduct, of_apply, Pi.star_apply, homVec, homMat, conjTranspose_sum,
    conjTranspose_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The coordinates of a product of basis-combination matrices recover that product. -/
theorem homMat_homVec_mul (x y : Fin b.k → ℂ) :
    homMat b (homVec b (homMat b x * homMat b y)) = homMat b x * homMat b y :=
  homMat_homVec b (A.carrier.mul_mem (homMat_mem b x) (homMat_mem b y))

/-- The coordinates of the conjugate transpose of a basis-combination matrix recover it. -/
theorem homMat_homVec_star (x : Fin b.k → ℂ) : homMat b (homVec b (homMat b x)ᴴ) = (homMat b x)ᴴ :=
  homMat_homVec b (A.star_mem _ (homMat_mem b x))

/-- The coordinates of the identity recover the identity. -/
theorem homMat_homVec_one : homMat b (homVec b 1) = 1 := homMat_homVec b A.carrier.one_mem

/-- The coordinates of the grading conjugate of an algebra element are the parity-signed
    coordinates. -/
theorem homVec_gradingOp_conj {X : Matrix n n ℂ} (hX : X ∈ A.carrier) :
    homVec b (gradingOp par * X * gradingOp par) = diagonal (fun i => sgn (b.pv i)) *ᵥ homVec b X := by
  conv_lhs => rw [← homMat_homVec b hX, gradingOp_conj_homMat, homVec_homMat]

end Coordinates

/-! ### The finite `*`-superalgebra -/

variable {A : GradedStarSub par}

/-- **The finite `*`-superalgebra of a graded `*`-subalgebra** in a homogeneous trace-orthonormal basis. -/
abbrev FinSuperStarAlgebra.ofHomBasis (b : HomBasis A) : FinSuperStarAlgebra where
  N := b.k
  γ := diagonal fun i => sgn (b.pv i)
  m := homMul b
  u := homVec b 1
  st := homSt b
  γ_invol := by
    rw [diagonal_mul_diagonal]
    simp only [sgn_mul_self]
    exact diagonal_one
  γ_herm := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact star_sgn (b.pv i)
  assoc x y z := by
    rw [homMul_mulVec, homMul_mulVec, homMul_mulVec, homMul_mulVec, homMat_homVec_mul, homMat_homVec_mul,
      Matrix.mul_assoc]
  unit_left x := by
    rw [homMul_mulVec, homMat_homVec_one, Matrix.one_mul, homVec_homMat]
  unit_right x := by
    rw [homMul_mulVec, homMat_homVec_one, Matrix.mul_one, homVec_homMat]
  even x y := by
    rw [homMul_mulVec, homMul_mulVec, ← homVec_gradingOp_conj b
      (A.carrier.mul_mem (homMat_mem b x) (homMat_mem b y)), ← gradingOp_conj_homMat,
      ← gradingOp_conj_homMat]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gradingOp par) (gradingOp par), gradingOp_mul_self, Matrix.one_mul]
  star_mul x y := by
    rw [homMul_mulVec, homSt_mulVec, homMat_homVec_mul, homSt_mulVec, homSt_mulVec, homMul_mulVec,
      homMat_homVec_star, homMat_homVec_star, conjTranspose_mul]
  star_star x := by
    rw [homSt_mulVec, homSt_mulVec, homMat_homVec_star, conjTranspose_conjTranspose, homVec_homMat]
  star_even x := by
    rw [homSt_mulVec, ← homVec_gradingOp_conj b (A.star_mem _ (homMat_mem b x)), homSt_mulVec,
      ← gradingOp_conj_homMat, conjTranspose_mul, conjTranspose_mul, gradingOp_herm, Matrix.mul_assoc]
  trace x y := by
    rw [homMul_mulVec, homMul_mulVec]
    change FinSuperStarAlgebra.inner (homVec b 1) _ = FinSuperStarAlgebra.inner (homVec b 1) _
    rw [← trace_homMat, ← trace_homMat, homMat_homVec_one, homMat_homVec_mul, homMat_homVec_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.one_mul, trace_mul_comm]
  form x y := by
    rw [homSt_mulVec, homMul_mulVec]
    change FinSuperStarAlgebra.inner (homVec b 1) _ = _
    rw [← trace_homMat, homMat_homVec_one, homMat_homVec_star,
      homMat_homVec b (A.carrier.mul_mem (A.star_mem _ (homMat_mem b x)) (homMat_mem b y)), conjTranspose_one,
      Matrix.one_mul, trace_homMat]
    rfl

namespace FinSuperStarAlgebra

variable (b : HomBasis A)

/-- The multiplication of the algebra built from a homogeneous basis is matrix multiplication in
    coordinates. -/
theorem ofHomBasis_mul (x y : Fin b.k → ℂ) :
    (ofHomBasis b).mul x y = homVec b (homMat b x * homMat b y) :=
  homMul_mulVec b x y

/-- The grading of the algebra built from a homogeneous basis is conjugation by the grading
    operator in coordinates. -/
theorem ofHomBasis_γ_mulVec (x : Fin b.k → ℂ) :
    (ofHomBasis b).γ *ᵥ x = homVec b (gradingOp par * homMat b x * gradingOp par) := by
  rw [gradingOp_conj_homMat, homVec_homMat]

/-- `homMat` carries the product to the matrix product. -/
theorem homMat_ofHomBasis_mul (x y : Fin b.k → ℂ) :
    homMat b ((ofHomBasis b).mul x y) = homMat b x * homMat b y := by
  rw [ofHomBasis_mul, homMat_homVec_mul]

/-- `homMat` carries the unit to the identity. -/
theorem homMat_ofHomBasis_u : homMat b (ofHomBasis b).u = 1 := homMat_homVec_one b

/-- `homMat` carries the parity to the conjugation by the grading operator. -/
theorem homMat_ofHomBasis_γ (x : Fin b.k → ℂ) :
    homMat b ((ofHomBasis b).γ *ᵥ x) = gradingOp par * homMat b x * gradingOp par := by
  rw [ofHomBasis_γ_mulVec, homMat_homVec b (A.graded_mem _ (homMat_mem b x))]

/-- **The algebra of a graded-simple graded `*`-subalgebra is graded-simple.** -/
theorem ofHomBasis_gradedSimple (hA : SymPlGH.Algebra.Super.GradedSimple A) : (ofHomBasis b).GradedSimple := by
  rw [gradedSimple_iff_supercentreScalar]
  intro t he ho
  set T := homMat b t with hT
  have hTmem : T ∈ A.carrier := homMat_mem b t
  have hE : ∀ Y ∈ (A.carrier : Set (Matrix n n ℂ)), gradingOp par * Y * gradingOp par = Y →
      Y * T = T * Y := by
    intro Y hY hev
    have hγ : (ofHomBasis b).γ *ᵥ homVec b Y = homVec b Y := by
      rw [ofHomBasis_γ_mulVec, homMat_homVec b hY, hev]
    have h := congrArg (homMat b) (he (homVec b Y) hγ)
    rw [homMat_ofHomBasis_mul, homMat_ofHomBasis_mul, homMat_homVec b hY] at h
    exact h
  have hO : ∀ Y ∈ (A.carrier : Set (Matrix n n ℂ)), gradingOp par * Y * gradingOp par = -Y →
      Y * T = (gradingOp par * T * gradingOp par) * Y := by
    intro Y hY hodd
    have hγ : (ofHomBasis b).γ *ᵥ homVec b Y = -homVec b Y := by
      rw [ofHomBasis_γ_mulVec, homMat_homVec b hY, hodd]
      funext i
      simp only [homVec, Matrix.mul_neg, trace_neg, Pi.neg_apply]
    have h := congrArg (homMat b) (ho (homVec b Y) hγ)
    rw [homMat_ofHomBasis_mul, homMat_ofHomBasis_mul, homMat_homVec b hY, homMat_ofHomBasis_γ] at h
    exact h
  have hC : T ∈ gradedCommutant par (A.carrier : Set (Matrix n n ℂ)) :=
    mem_gradedCommutant_of_conds (fun Y hY => ⟨evenPart_mem hY, oddPart_mem hY⟩) hE hO
  obtain ⟨c, hc⟩ := hA T hTmem hC
  refine ⟨c, ?_⟩
  rw [← homVec_homMat b t, ← hT, hc, homVec_smul]

/-! ### The trace multiplied by `t²` -/

/-- **The finite `*`-superalgebra of a graded `*`-subalgebra with its trace multiplied by `t²`** (`t` real,
nonzero): the coordinates `x` stand for the matrix `t⁻¹ ∑ x_i v_i` (`scaledMat`); it is `(ofHomBasis b).rescale t`
with the coordinates of `A` read off directly. -/
abbrev ofHomBasisScaled (t : ℝ) (ht : t ≠ 0) : FinSuperStarAlgebra where
  N := b.k
  γ := diagonal fun i => sgn (b.pv i)
  m := ((t : ℂ)⁻¹) • homMul b
  u := (t : ℂ) • homVec b 1
  st := homSt b
  γ_invol := ((ofHomBasis b).rescale t ht).γ_invol
  γ_herm := ((ofHomBasis b).rescale t ht).γ_herm
  assoc := ((ofHomBasis b).rescale t ht).assoc
  unit_left := ((ofHomBasis b).rescale t ht).unit_left
  unit_right := ((ofHomBasis b).rescale t ht).unit_right
  even := ((ofHomBasis b).rescale t ht).even
  star_mul := ((ofHomBasis b).rescale t ht).star_mul
  star_star := ((ofHomBasis b).rescale t ht).star_star
  star_even := ((ofHomBasis b).rescale t ht).star_even
  trace := ((ofHomBasis b).rescale t ht).trace
  form := ((ofHomBasis b).rescale t ht).form

/-- The matrix `t⁻¹ ∑ x_i v_i` of the coordinates `x` of the scaled algebra. -/
def scaledMat (t : ℝ) (x : Fin b.k → ℂ) : Matrix n n ℂ := ((t : ℂ)⁻¹) • homMat b x

variable {b} {t : ℝ} (ht : t ≠ 0)
include ht

/-- The rescaled finite star superalgebra of a graded-simple matrix superalgebra is graded simple. -/
theorem ofHomBasisScaled_gradedSimple (hA : SymPlGH.Algebra.Super.GradedSimple A) :
    (ofHomBasisScaled b t ht).GradedSimple :=
  gradedSimple_rescale t ht (ofHomBasis_gradedSimple b hA)

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
