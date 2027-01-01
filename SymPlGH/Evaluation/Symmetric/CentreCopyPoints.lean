module

public import SymPlGH.Evaluation.Symmetric.PointsOfProjection
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor
public import SymPlGH.Algebra.SuperStar.FrobeniusReading
public import SymPlGH.Algebra.SuperStar.EvenLoop
public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard

/-!
# The centre points of a special dagger Frobenius algebra on orthonormal points

See Lemmas 17.19 and 15.17.

In a `ℂ`-linear monoidal category with a dagger, let `u_l : 1 → V` be orthonormal points, `P = Σ_l u_l^* u_l`
(`pointsProj`), and `m : V ⊗ V → V`, `e : 1 → V` a product and a unit on the span of the points whose coordinates on
the points are scalars, `M_n(a, b) = ⟨u_n, m (u_a ⊗ u_b)⟩` and `e_n = ⟨u_n, e⟩`. The points with coordinates `x`
(`coordPt`) and the tensor points with coordinates `w` (`coordPt₂`) carry `m` to `M` (`coordPt₂_comp_mul`) and `m^*` to
`Mᴴ` (`coordPt_comp_adjoint_mul`). When `m` is unital, associative, special and Frobenius on the points, `M` and the
coordinates of `e` are a special dagger Frobenius matrix algebra with identity support
(`specialDaggerFrobeniusMatrix_coord`). If the unit has squared norm the number of points, the counit is a trace
(`frob_trace_of_unitNorm`) and the coordinates form a finite `*`-superalgebra (`coordAlgebra`). For its blocks
(`EvenBlocks`) all of one dimension `D`, the points `z_l = D^(-1/2) Σ_n z_l(n) u_n` with the coordinates of the block
units are orthonormal, resolve the morphism with the coordinates of the separability operator, the projection onto the
centre (`EvenBlocks.sep_mulVec`), are copied by `m^*` followed by that projection on both legs up to `D^(-1/2)`
(`EvenBlocks.sep_sep_mH_z`), and are read `D^(1/2)` by `e^*` (`exists_centrePoints`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition OpenedPoints
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-! ## Points with coordinates -/

/-- A tensor point of a sum of points is the sum of the tensor points. -/
theorem OpenedPoints.tensorPt_sum_left {K₁ K₂ : Q} {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ Q ⟶ K₁))
    (q : 𝟙_ Q ⟶ K₂) : tensorPt (∑ i ∈ s, f i) q = ∑ i ∈ s, tensorPt (f i) q := by
  simp only [tensorPt, sum_tensor, Preadditive.comp_sum]

/-- A tensor point with a sum of points is the sum of the tensor points. -/
theorem OpenedPoints.tensorPt_sum_right {K₁ K₂ : Q} {ι : Type*} (s : Finset ι) (p : 𝟙_ Q ⟶ K₁)
    (f : ι → (𝟙_ Q ⟶ K₂)) : tensorPt p (∑ i ∈ s, f i) = ∑ i ∈ s, tensorPt p (f i) := by
  simp only [tensorPt, tensor_sum, Preadditive.comp_sum]

/-- The tensor of vectors is additive over finite sums in its right factor. -/
theorem vecTensor_sum_right' {m n : Type} {ι : Type*} (x : m → ℂ) (s : Finset ι) (f : ι → n → ℂ) :
    vecTensor x (∑ i ∈ s, f i) = ∑ i ∈ s, vecTensor x (f i) := by
  funext ij
  simp only [vecTensor, Finset.sum_apply, Finset.mul_sum]

/-- Matrices agreeing on the coordinate vectors are equal. -/
theorem matrix_ext_single {ι κ : Type*} [Fintype κ] [DecidableEq κ] {X Y : Matrix ι κ ℂ}
    (h : ∀ q, X *ᵥ Pi.single q 1 = Y *ᵥ Pi.single q 1) : X = Y := by
  ext i q
  have := congrFun (h q) i
  rw [mulVec_single_one, mulVec_single_one] at this
  exact this

section Coordinates

variable {V : Q} {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ V))

/-- **The point with coordinates `x`** in the points `u`: `Σ_n x_n u_n`. -/
def coordPt : (Fin k → ℂ) →ₗ[ℂ] (𝟙_ Q ⟶ V) := Fintype.linearCombination ℂ u

/-- **The point of the tensor square with coordinates `w`** in the tensor points: `Σ_(a, b) w_(a, b) u_a ⊗ u_b`. -/
def coordPt₂ : (Fin k × Fin k → ℂ) →ₗ[ℂ] (𝟙_ Q ⟶ V ⊗ V) :=
  Fintype.linearCombination ℂ fun p : Fin k × Fin k => tensorPt (u p.1) (u p.2)

/-- The point with coordinates `x` is the combination of the basis points. -/
theorem coordPt_apply (x : Fin k → ℂ) : coordPt u x = ∑ n, x n • u n := rfl

/-- The two-point with coordinates `w` is the combination of the tensors of basis points. -/
theorem coordPt₂_apply (w : Fin k × Fin k → ℂ) : coordPt₂ u w = ∑ p, w p • tensorPt (u p.1) (u p.2) := rfl

/-- The point of a basis vector is the basis point. -/
theorem coordPt_single (n : Fin k) : coordPt u (Pi.single n 1) = u n := by
  rw [coordPt, Fintype.linearCombination_apply_single, one_smul]

/-- The tensor point of two points with coordinates has the tensor of the coordinates. -/
theorem tensorPt_coordPt (x y : Fin k → ℂ) :
    tensorPt (coordPt u x) (coordPt u y) = coordPt₂ u (vecTensor x y) := by
  rw [coordPt_apply, coordPt_apply, coordPt₂_apply, tensorPt_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensorPt_smul_left, tensorPt_sum_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensorPt_smul_right, smul_smul]
  rfl

end Coordinates

/-! ## Orthonormal points -/

section Orthonormal

variable (d : MonoidalDagger Q) {V : Q} {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ V))

/-- **The projection onto the span of the points**: `P = Σ_l u_l^* u_l`. -/
def pointsProj : V ⟶ V := ∑ l, d.adjoint (u l) ≫ u l

/-- The points projection is self-adjoint. -/
theorem pointsProj_adjoint : d.adjoint (pointsProj d u) = pointsProj d u := by
  rw [pointsProj, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [d.adjoint_comp, d.adjoint_adjoint]

/-- The tensor square of the projection is the sum of the projections onto the tensor points. -/
theorem pointsProj_tensor : pointsProj d u ⊗ₘ pointsProj d u =
    ∑ p : Fin k × Fin k, d.adjoint (tensorPt (u p.1) (u p.2)) ≫ tensorPt (u p.1) (u p.2) := by
  rw [pointsProj, sum_tensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tensor_sum]
  exact Finset.sum_congr rfl fun b _ => (adjoint_tensorPt_comp _ _ _ _).symm

/-- **A point in the span whose pairings with the points are scalars is the point with these coordinates.** -/
theorem eq_coordPt (w : 𝟙_ Q ⟶ V) (x : Fin k → ℂ) (hw : w ≫ pointsProj d u = w)
    (hx : ∀ n, w ≫ d.adjoint (u n) = x n • 𝟙 _) : w = coordPt u x := by
  conv_lhs => rw [← hw]
  rw [pointsProj, Preadditive.comp_sum, coordPt_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Category.assoc, hx, Linear.smul_comp, Category.id_comp]

/-- **A point of the tensor square in the span of the tensor points whose pairings with them are scalars is the point
with these coordinates.** -/
theorem eq_coordPt₂ (w : 𝟙_ Q ⟶ V ⊗ V) (x : Fin k × Fin k → ℂ)
    (hw : w ≫ (pointsProj d u ⊗ₘ pointsProj d u) = w)
    (hx : ∀ p : Fin k × Fin k, w ≫ d.adjoint (tensorPt (u p.1) (u p.2)) = x p • 𝟙 _) : w = coordPt₂ u x := by
  conv_lhs => rw [← hw]
  rw [pointsProj_tensor, Preadditive.comp_sum, coordPt₂_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Category.assoc, hx, Linear.smul_comp, Category.id_comp]

variable {d u} (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
include horth

/-- Pairing a point with a basis point reads its coordinate. -/
theorem coordPt_comp_adjoint (x : Fin k → ℂ) (n : Fin k) : coordPt u x ≫ d.adjoint (u n) = x n • 𝟙 _ := by
  rw [coordPt_apply, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, horth n]
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [ite_eq_right (Ne.symm hl), smul_zero])
    (fun h => absurd (Finset.mem_univ n) h), ite_eq_left rfl]

/-- The points projection fixes the basis points. -/
theorem point_comp_pointsProj (n : Fin k) : u n ≫ pointsProj d u = u n := by
  rw [pointsProj, Preadditive.comp_sum]
  simp_rw [← Category.assoc, horth]
  rw [Finset.sum_eq_single n (fun l _ hl => by rw [ite_eq_right hl, Limits.zero_comp])
    (fun h => absurd (Finset.mem_univ n) h), ite_eq_left rfl, Category.id_comp]

/-- The points projection fixes every point. -/
theorem coordPt_comp_pointsProj (x : Fin k → ℂ) : coordPt u x ≫ pointsProj d u = coordPt u x := by
  rw [coordPt_apply, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, point_comp_pointsProj horth]

/-- The points projection is idempotent. -/
theorem pointsProj_idem : pointsProj d u ≫ pointsProj d u = pointsProj d u := by
  show (∑ l, d.adjoint (u l) ≫ u l) ≫ pointsProj d u = pointsProj d u
  rw [Preadditive.sum_comp]
  simp_rw [Category.assoc, point_comp_pointsProj horth]
  rfl

/-- **The pairing of two points with coordinates is the pairing of the coordinates.** -/
theorem coordPt_comp_adjoint_coordPt (x y : Fin k → ℂ) :
    coordPt u x ≫ d.adjoint (coordPt u y) = (star y ⬝ᵥ x) • 𝟙 _ := by
  rw [coordPt_apply u y, adjoint_sum_smul, Preadditive.comp_sum]
  simp_rw [Linear.comp_smul, coordPt_comp_adjoint horth, smul_smul]
  rw [← Finset.sum_smul]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1

/-- When the unit is nonzero, points are determined by their coordinates. -/
theorem coordPt_injective (h1 : 𝟙 (𝟙_ Q) ≠ 0) : Function.Injective (coordPt u) := fun x y h => by
  funext n
  apply smul_one_unit_inj h1
  rw [← coordPt_comp_adjoint horth x n, ← coordPt_comp_adjoint horth y n, h]

/-- Tensors of basis points are orthonormal. -/
theorem tensorPt_comp_adjoint_point (a b c e : Fin k) :
    tensorPt (u c) (u e) ≫ d.adjoint (tensorPt (u a) (u b)) = if a = c ∧ b = e then 𝟙 _ else 0 := by
  rw [tensorPt_comp_adjoint, horth, horth]
  by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe]

/-- Pairing a two-point with a tensor of basis points reads its coordinate. -/
theorem coordPt₂_comp_adjoint (w : Fin k × Fin k → ℂ) (a b : Fin k) :
    coordPt₂ u w ≫ d.adjoint (tensorPt (u a) (u b)) = w (a, b) • 𝟙 _ := by
  rw [coordPt₂_apply, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, tensorPt_comp_adjoint_point horth]
  rw [Finset.sum_eq_single (a, b) (fun p _ hp => by
      rw [ite_eq_right (fun h => hp (Prod.ext h.1.symm h.2.symm)), smul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left ⟨rfl, rfl⟩]

/-- When the unit is nonzero, two-points are determined by their coordinates. -/
theorem coordPt₂_injective (h1 : 𝟙 (𝟙_ Q) ≠ 0) : Function.Injective (coordPt₂ u) := fun w w' h => by
  funext p
  obtain ⟨a, b⟩ := p
  apply smul_one_unit_inj h1
  rw [← coordPt₂_comp_adjoint horth w a b, ← coordPt₂_comp_adjoint horth w' a b, h]

end Orthonormal

/-! ## The matrix of a product in the points -/

section Algebra

variable {d : MonoidalDagger Q} {V : Q} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)} {m : V ⊗ V ⟶ V}
  {M : Matrix (Fin k) (Fin k × Fin k) ℂ}

variable (hmP : m ≫ pointsProj d u = m)
  (hM : ∀ n a b, tensorPt (u a) (u b) ≫ m ≫ d.adjoint (u n) = M n (a, b) • 𝟙 _)
include hmP hM

/-- The product of the basis points `u a` and `u b` is the point with coordinates `M n (a, b)`. -/
theorem tensorPt_comp_mul (a b : Fin k) : tensorPt (u a) (u b) ≫ m = coordPt u (fun n => M n (a, b)) :=
  eq_coordPt d u _ _ (by rw [Category.assoc, hmP]) (fun n => by rw [Category.assoc, hM])

/-- **The product of a point of the tensor square with coordinates `w` has the coordinates `M w`.** -/
theorem coordPt₂_comp_mul (w : Fin k × Fin k → ℂ) : coordPt₂ u w ≫ m = coordPt u (M *ᵥ w) := by
  have h : ∀ p : Fin k × Fin k, tensorPt (u p.1) (u p.2) ≫ m = coordPt u (fun n => M n p) :=
    fun p => tensorPt_comp_mul hmP hM p.1 p.2
  calc coordPt₂ u w ≫ m = ∑ p, coordPt u (w p • fun n => M n p) := by
        rw [coordPt₂_apply, Preadditive.sum_comp]
        simp_rw [Linear.smul_comp, h, map_smul]
    _ = coordPt u (∑ p, w p • fun n => M n p) := (map_sum _ _ _).symm
    _ = coordPt u (M *ᵥ w) := by
        congr 1
        funext n
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- The point with coordinates `M *ᵥ (x ⊗ y)` is the product under `m` of the points with
    coordinates `x` and `y`. -/
theorem coordPt_mulVec (x y : Fin k → ℂ) :
    coordPt u (M *ᵥ vecTensor x y) = tensorPt (coordPt u x) (coordPt u y) ≫ m := by
  rw [tensorPt_coordPt, coordPt₂_comp_mul hmP hM]

/-- Multiplying the first pair of a two-point in coordinates. -/
theorem coordPt₂_multiplyFirstPair (x : Fin k → ℂ) (w : Fin k × Fin k → ℂ) :
    coordPt₂ u (multiplyFirstPair M *ᵥ vecTensor x w) =
      tensorPt (coordPt u x) (coordPt₂ u w) ≫ (α_ V V V).inv ≫ (m ▷ V) := by
  have pure : ∀ y z : Fin k → ℂ,
      coordPt₂ u (multiplyFirstPair M *ᵥ vecTensor x (vecTensor y z)) =
        tensorPt (coordPt u x) (coordPt₂ u (vecTensor y z)) ≫ (α_ V V V).inv ≫ (m ▷ V) := fun y z => by
    rw [multiplyFirstPair_mulVec, ← tensorPt_coordPt, ← tensorPt_coordPt, coordPt_mulVec hmP hM,
      tensorPt_assoc_inv_assoc, tensorPt_whiskerRight]
  conv_lhs => rw [vec_eq_sum w]
  conv_rhs => rw [vec_eq_sum w]
  rw [vecTensor_sum_right', mulVec_sum, map_sum, map_sum, tensorPt_sum_right, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [vecTensor_smul_right, mulVec_smul, map_smul, map_smul, tensorPt_smul_right, Linear.smul_comp, pure]

omit hmP in
/-- A basis point followed by the comultiplication in coordinates. -/
theorem pt_comp_adjoint_mul (hPm : (pointsProj d u ⊗ₘ pointsProj d u) ≫ m = m) (n : Fin k) :
    u n ≫ d.adjoint m = coordPt₂ u (fun p => star (M n p)) := by
  have hw : (u n ≫ d.adjoint m) ≫ (pointsProj d u ⊗ₘ pointsProj d u) = u n ≫ d.adjoint m := by
    rw [Category.assoc]
    congr 1
    conv_rhs => rw [← hPm]
    rw [d.adjoint_comp, SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor, pointsProj_adjoint]
  refine eq_coordPt₂ d u _ _ hw fun p => ?_
  calc (u n ≫ d.adjoint m) ≫ d.adjoint (tensorPt (u p.1) (u p.2)) =
      d.adjoint (tensorPt (u p.1) (u p.2) ≫ m ≫ d.adjoint (u n)) := by
        rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    _ = d.adjoint (M n p • 𝟙 _) := by rw [hM]
    _ = star (M n p) • 𝟙 _ := by rw [adjoint_smul_one, starRingEnd_apply]

omit hmP in
/-- **The adjoint product of a point with coordinates `y` has the coordinates `Mᴴ y`.** -/
theorem coordPt_comp_adjoint_mul (hPm : (pointsProj d u ⊗ₘ pointsProj d u) ≫ m = m) (y : Fin k → ℂ) :
    coordPt u y ≫ d.adjoint m = coordPt₂ u (Mᴴ *ᵥ y) := by
  calc coordPt u y ≫ d.adjoint m = ∑ n, coordPt₂ u (y n • fun p => star (M n p)) := by
        rw [coordPt_apply, Preadditive.sum_comp]
        simp_rw [Linear.smul_comp, pt_comp_adjoint_mul hM hPm, map_smul]
    _ = coordPt₂ u (∑ n, y n • fun p => star (M n p)) := (map_sum _ _ _).symm
    _ = _ := by
        congr 1
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, conjTranspose_apply]
        exact Finset.sum_congr rfl fun n _ => mul_comm _ _

omit hmP hM in
/-- The unit times a point is the point. -/
theorem tensorPt_unit_coordPt (e : 𝟙_ Q ⟶ V) (hunit : ∀ b, tensorPt e (u b) ≫ m = u b) (y : Fin k → ℂ) :
    tensorPt e (coordPt u y) ≫ m = coordPt u y := by
  rw [coordPt_apply, tensorPt_sum_right, Preadditive.sum_comp]
  simp_rw [tensorPt_smul_right, Linear.smul_comp, hunit]

omit hmP hM in
/-- A point times the unit is the point. -/
theorem tensorPt_coordPt_unit (e : 𝟙_ Q ⟶ V) (hunit : ∀ a, tensorPt (u a) e ≫ m = u a) (y : Fin k → ℂ) :
    tensorPt (coordPt u y) e ≫ m = coordPt u y := by
  rw [coordPt_apply, tensorPt_sum_left, Preadditive.sum_comp]
  simp_rw [tensorPt_smul_left, Linear.smul_comp, hunit]

omit hmP hM in
/-- The special law on points in coordinates. -/
theorem coordPt_comp_special (hspec : ∀ n, u n ≫ d.adjoint m ≫ m = u n) (y : Fin k → ℂ) :
    coordPt u y ≫ d.adjoint m ≫ m = coordPt u y := by
  rw [coordPt_apply, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, hspec]

omit hmP hM in
/-- **A unital, associative, special and Frobenius product with scalar coordinates on orthonormal points has a
special dagger Frobenius matrix of coordinates** with identity support. -/
theorem specialDaggerFrobeniusMatrix_coord (h1 : 𝟙 (𝟙_ Q) ≠ 0)
    (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0)
    (hmP : m ≫ pointsProj d u = m) (hPm : (pointsProj d u ⊗ₘ pointsProj d u) ≫ m = m)
    (hM : ∀ n a b, tensorPt (u a) (u b) ≫ m ≫ d.adjoint (u n) = M n (a, b) • 𝟙 _)
    {e : 𝟙_ Q ⟶ V} {ev : Fin k → ℂ} (heP : e ≫ pointsProj d u = e) (hev : ∀ n, e ≫ d.adjoint (u n) = ev n • 𝟙 _)
    (hunit : ∀ b, tensorPt e (u b) ≫ m = u b) (hunitR : ∀ a, tensorPt (u a) e ≫ m = u a)
    (hassoc : ∀ a b c, tensorPt (tensorPt (u a) (u b) ≫ m) (u c) ≫ m =
      tensorPt (u a) (tensorPt (u b) (u c) ≫ m) ≫ m)
    (hspec : ∀ n, u n ≫ d.adjoint m ≫ m = u n)
    (hfrob : ∀ a b, tensorPt (u a) (u b) ≫ (V ◁ d.adjoint m) ≫ (α_ V V V).inv ≫ (m ▷ V) =
      tensorPt (u a) (u b) ≫ m ≫ d.adjoint m) :
    SpecialDaggerFrobeniusMatrix M (colOf ev) 1 := by
  have he : e = coordPt u ev := eq_coordPt d u e ev heP hev
  have hunitv : ∀ y, M *ᵥ vecTensor ev y = y := fun y => by
    apply coordPt_injective horth h1
    rw [coordPt_mulVec hmP hM, ← he, tensorPt_unit_coordPt e hunit]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ext_iff_mulVec.2 fun y => ?_
    rw [← mulVec_mulVec, insertLeftUnit_mulVec, hunitv, one_mulVec]
  · refine ext_iff_mulVec.2 fun y => ?_
    rw [← mulVec_mulVec, insertRightUnit_mulVec, one_mulVec]
    apply coordPt_injective horth h1
    rw [coordPt_mulVec hmP hM, ← he, tensorPt_coordPt_unit e hunitR]
  · refine matrix_ext_single fun q => ?_
    obtain ⟨a, b, c⟩ := q
    rw [← vecTensor_single_one a (b, c), ← vecTensor_single_one b c, ← mulVec_mulVec, ← mulVec_mulVec,
      multiplyFirstPair_mulVec, kron_mulVec_vecTensor, one_mulVec]
    apply coordPt_injective horth h1
    simp only [coordPt_mulVec hmP hM, coordPt_single]
    exact hassoc a b c
  · refine ext_iff_mulVec.2 fun y => ?_
    rw [← mulVec_mulVec, one_mulVec]
    apply coordPt_injective horth h1
    rw [← coordPt₂_comp_mul hmP hM, ← coordPt_comp_adjoint_mul hM hPm, Category.assoc,
      coordPt_comp_special hspec]
  · refine matrix_ext_single fun q => ?_
    obtain ⟨c, c'⟩ := q
    rw [← vecTensor_single_one c c', ← mulVec_mulVec, ← mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one,
      kron_mulVec_vecTensor, one_mulVec]
    apply coordPt₂_injective horth h1
    rw [← coordPt_comp_adjoint_mul hM hPm, coordPt_mulVec hmP hM, coordPt₂_multiplyFirstPair hmP hM,
      ← coordPt_comp_adjoint_mul hM hPm]
    simp only [coordPt_single]
    rw [← tensorPt_whiskerLeft_assoc, hfrob c c', Category.assoc]

end Algebra

/-! ## The centre points of the coordinate algebra -/

section Centre

open FinSuperStarAlgebra

/-- **The finite `*`-superalgebra of the coordinates** of a special dagger Frobenius product whose unit has squared norm
the number of points: the counit is then an ordinary trace (Lemma 15.17, `frob_trace_of_unitNorm`). -/
def coordAlgebra {k : ℕ} {M : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    (laws : SpecialDaggerFrobeniusMatrix M (colOf ev) 1) (hn : star ev ⬝ᵥ ev = k) : FinSuperStarAlgebra :=
  ofFrobenius M ev 1 laws (Matrix.one_mul 1) conjTranspose_one
    (by rw [one_kronecker_one, Matrix.mul_one, Matrix.one_mul]) (one_mulVec ev) (frob_trace_of_unitNorm laws hn)

/-- The coordinate algebra of a special dagger Frobenius algebra is special. -/
theorem coordAlgebra_special {k : ℕ} {M : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    (laws : SpecialDaggerFrobeniusMatrix M (colOf ev) 1) (hn : star ev ⬝ᵥ ev = k) :
    (coordAlgebra laws hn).m * (coordAlgebra laws hn).mᴴ = 1 :=
  laws.special

variable {d : MonoidalDagger Q} {V : Q}

/-- **A tensor of two maps acting on coordinates acts on the coordinates of the tensor square by the Kronecker
product.** -/
theorem coordPt₂_comp_tensorHom {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)} {f g : V ⟶ V} {F G : Matrix (Fin k) (Fin k) ℂ}
    (hf : ∀ x, coordPt u x ≫ f = coordPt u (F *ᵥ x)) (hg : ∀ x, coordPt u x ≫ g = coordPt u (G *ᵥ x))
    (w : Fin k × Fin k → ℂ) : coordPt₂ u w ≫ (f ⊗ₘ g) = coordPt₂ u ((F ⊗ₖ G) *ᵥ w) := by
  rw [coordPt₂_apply, Preadditive.sum_comp]
  conv_rhs => rw [vec_eq_sum w, mulVec_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Linear.smul_comp, tensorPt_tensorHom, mulVec_smul, map_smul, kron_mulVec_vecTensor, ← tensorPt_coordPt,
    ← hf, ← hg, coordPt_single, coordPt_single]

/-- **The point of a block unit**, normalized by the common block dimension `D`: `D^(-1/2) Σ_n z(n) u_n`. -/
def centrePt {k : ℕ} (u : Fin k → (𝟙_ Q ⟶ V)) (z : Fin k → ℂ) (D : ℕ) : 𝟙_ Q ⟶ V :=
  coordPt u ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • z)

/-- `(√D)⁻¹ (√D)⁻¹ D = 1`. -/
theorem sqrt_inv_mul_self {D : ℕ} (hD : D ≠ 0) :
    (((Real.sqrt D : ℝ) : ℂ)⁻¹) * (((Real.sqrt D : ℝ) : ℂ)⁻¹) * (D : ℂ) = 1 := by
  have hs : ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg D)]
    norm_cast
  have h0 : ((Real.sqrt D : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  rw [← hs]
  field_simp
/-- **The centre points of a special dagger Frobenius algebra on orthonormal points** (Lemma 17.19): for a special
finite `*`-superalgebra `A` whose product and unit are the coordinates of `m` and `e` on orthonormal points, and blocks
of `A` all of dimension `D`, the normalized block points are orthonormal, resolve the morphism with the coordinates of
the separability operator (the projection onto the centre), are copied by `m^*` followed by that projection on both
legs up to `D^(-1/2)`, and are read `D^(1/2)` by `e^*`. -/
theorem exists_centrePoints (A : FinSuperStarAlgebra) (hsp : A.m * A.mᴴ = 1) {u : Fin A.N → (𝟙_ Q ⟶ V)}
    (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) {m : V ⊗ V ⟶ V}
    (hPm : (pointsProj d u ⊗ₘ pointsProj d u) ≫ m = m)
    (hM : ∀ n a b, tensorPt (u a) (u b) ≫ m ≫ d.adjoint (u n) = A.m n (a, b) • 𝟙 _)
    {e : 𝟙_ Q ⟶ V} (heP : e ≫ pointsProj d u = e) (hev : ∀ n, e ≫ d.adjoint (u n) = A.u n • 𝟙 _)
    (Z : A.EvenBlocks) {D : ℕ} (hk : ∀ l, Z.k l = D) :
    (∀ i j, centrePt u (Z.z j) D ≫ d.adjoint (centrePt u (Z.z i) D) = if i = j then 𝟙 _ else 0) ∧
    (∀ x, coordPt u x ≫ ∑ l, d.adjoint (centrePt u (Z.z l) D) ≫ centrePt u (Z.z l) D =
      coordPt u (A.sep *ᵥ x)) ∧
    (∀ l, centrePt u (Z.z l) D ≫ d.adjoint m ≫
      ((∑ i, d.adjoint (centrePt u (Z.z i) D) ≫ centrePt u (Z.z i) D) ⊗ₘ
        (∑ i, d.adjoint (centrePt u (Z.z i) D) ≫ centrePt u (Z.z i) D)) =
      (((Real.sqrt D : ℝ) : ℂ)⁻¹) • tensorPt (centrePt u (Z.z l) D) (centrePt u (Z.z l) D)) ∧
    (∀ l, centrePt u (Z.z l) D ≫ d.adjoint e = ((Real.sqrt D : ℝ) : ℂ) • 𝟙 _) := by
  have hcstar : star (((Real.sqrt D : ℝ) : ℂ)⁻¹) = ((Real.sqrt D : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hD : ∀ l : Fin Z.r, D ≠ 0 := fun l => by
    have := Z.k_pos hsp l
    rw [hk] at this
    exact Nat.pos_iff_ne_zero.mp this
  have he : e = coordPt u A.u := eq_coordPt d u e A.u heP hev
  -- the pairing of the coordinates of the blocks
  have hpair : ∀ (i : Fin Z.r) (x : Fin A.N → ℂ),
      star ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • Z.z i) ⬝ᵥ x = (((Real.sqrt D : ℝ) : ℂ)⁻¹) * inner (Z.z i) x :=
    fun i x => by
      rw [star_smul, smul_dotProduct, hcstar, smul_eq_mul]
      rfl
  have hinner : ∀ i j : Fin Z.r, inner (Z.z i) (Z.z j) = if i = j then (D : ℂ) else 0 := fun i j => by
    rw [Z.inner_z, Z.τ_z hsp, hk]
  have hsum : ∀ x, coordPt u x ≫ ∑ l, d.adjoint (centrePt u (Z.z l) D) ≫ centrePt u (Z.z l) D =
      coordPt u (A.sep *ᵥ x) := fun x => by
    rw [Preadditive.comp_sum]
    have e1 : ∀ l, coordPt u x ≫ d.adjoint (centrePt u (Z.z l) D) ≫ centrePt u (Z.z l) D =
        coordPt u (((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (((Real.sqrt D : ℝ) : ℂ)⁻¹) * inner (Z.z l) x) • Z.z l) :=
      fun l => by
        rw [← Category.assoc, centrePt, coordPt_comp_adjoint_coordPt horth, hpair, Linear.smul_comp,
          Category.id_comp, ← map_smul, smul_smul]
        ring_nf
    simp_rw [e1, ← map_sum]
    congr 1
    rw [Z.sep_mulVec hsp x]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hk l]
    congr 1
    have h := sqrt_inv_mul_self (hD l)
    have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD l
    field_simp
    linear_combination (inner (Z.z l) x) * h
  refine ⟨fun i j => ?_, hsum, fun l => ?_, fun l => ?_⟩
  · -- orthonormal
    rw [centrePt, centrePt, coordPt_comp_adjoint_coordPt horth, hpair, inner_smul_right', hinner]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, sqrt_inv_mul_self (hD i), one_smul]
    · rw [ite_eq_right hij, ite_eq_right hij, MulZeroClass.mul_zero, MulZeroClass.mul_zero, zero_smul]
  · -- copied by the adjoint product followed by the centre projection
    have hcopy : (A.sep ⊗ₖ A.sep) *ᵥ (A.mᴴ *ᵥ Z.z l) = ((D : ℂ))⁻¹ • vecTensor (Z.z l) (Z.z l) := by
      have h := Z.sep_sep_mH_z hsp l
      rw [hk] at h
      exact h
    rw [← Category.assoc, centrePt, coordPt_comp_adjoint_mul hM hPm, coordPt₂_comp_tensorHom hsum hsum,
      mulVec_smul, mulVec_smul, hcopy, tensorPt_coordPt, vecTensor_smul_left, vecTensor_smul_right, smul_smul,
      smul_smul, map_smul, map_smul, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [eq_inv_of_mul_eq_one_left (sqrt_inv_mul_self (hD l))]
  · -- read `D^(1/2)` by the adjoint unit
    rw [he, centrePt, coordPt_comp_adjoint_coordPt horth, dotProduct_smul]
    have hτ : star A.u ⬝ᵥ Z.z l = (D : ℂ) := by
      rw [← hk l, ← Z.τ_z hsp l]
      rfl
    rw [hτ, smul_eq_mul]
    congr 1
    have h := sqrt_inv_mul_self (hD l)
    have h0 : ((Real.sqrt D : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
      exact_mod_cast Nat.pos_of_ne_zero (hD l)
    field_simp at h ⊢
    linear_combination h


end Centre

/-! ## The neutral part of a graded special dagger Frobenius algebra -/

section Neutral

variable (d : MonoidalDagger Q) {V : Q} (μ : V ⊗ V ⟶ V)

omit [Linear ℂ Q] [MonoidalLinear ℂ Q] in
/-- **The neutral grade absorbs the first factor into the output**: for projectors grading a product with a neutral
index `t₀`, orthogonal and resolving the identity, `(P_(t₀) ⊗ 1) μ P_(t₀) = (P_(t₀) ⊗ P_(t₀)) μ`. -/
theorem neutral_absorb_of_graded {D : ℕ} (Pg : Fin D → (V ⟶ V)) (mulIdx : Fin D → Fin D → Fin D) (t₀ : Fin D)
    (hgr : ∀ a b, (Pg a ⊗ₘ Pg b) ≫ μ ≫ Pg (mulIdx a b) = (Pg a ⊗ₘ Pg b) ≫ μ)
    (hone : ∀ b, mulIdx t₀ b = b) (horth : ∀ a b, a ≠ b → Pg a ≫ Pg b = 0) (htot : ∑ t, Pg t = 𝟙 V) :
    (Pg t₀ ▷ V) ≫ μ ≫ Pg t₀ = (Pg t₀ ⊗ₘ Pg t₀) ≫ μ := by
  have hg : ∀ t, (Pg t₀ ⊗ₘ Pg t) ≫ μ ≫ Pg t = (Pg t₀ ⊗ₘ Pg t) ≫ μ := fun t => by
    have h := hgr t₀ t
    rwa [hone] at h
  have hsplit : Pg t₀ ▷ V = ∑ t, Pg t₀ ⊗ₘ Pg t := by rw [← tensorHom_id, ← htot, tensor_sum]
  rw [hsplit, Preadditive.sum_comp, Finset.sum_eq_single t₀ (fun t _ ht => ?_)
    (fun h => absurd (Finset.mem_univ t₀) h)]
  · exact hg t₀
  · rw [← Category.assoc, ← hg t, Category.assoc, Category.assoc, horth t t₀ ht, Limits.comp_zero,
      Limits.comp_zero]

variable {d μ} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)}

/-- **The Frobenius law of the compressed neutral product**: with `(P ⊗ 1) μ P = (P ⊗ P) μ` and `P` an idempotent,
`(1 ⊗ μ^* (P ⊗ P)) α^(-1) ((P ⊗ P) μ ⊗ 1) = (P ⊗ 1) μ μ^* (P ⊗ P)` for a Frobenius `μ`. -/
theorem compressed_frobenius {P : V ⟶ V} (hPP : P ≫ P = P)
    (hfrob : (V ◁ d.adjoint μ) ≫ (α_ V V V).inv ≫ (μ ▷ V) = μ ≫ d.adjoint μ)
    (hgr : (P ▷ V) ≫ μ ≫ P = (P ⊗ₘ P) ≫ μ) :
    (V ◁ (d.adjoint μ ≫ (P ⊗ₘ P))) ≫ (α_ V V V).inv ≫ (((P ⊗ₘ P) ≫ μ) ▷ V) =
      (P ▷ V) ≫ μ ≫ d.adjoint μ ≫ (P ⊗ₘ P) := by
  have hA : (V ◁ (P ⊗ₘ P)) ≫ (α_ V V V).inv = (α_ V V V).inv ≫ ((V ◁ P) ⊗ₘ P) := by
    simpa only [id_tensorHom] using associator_inv_naturality (𝟙 V) P P
  have hB : ((V ◁ P) ⊗ₘ P) ≫ (((P ⊗ₘ P) ≫ μ) ▷ V) = ((P ⊗ₘ P) ≫ μ) ⊗ₘ P := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, whiskerLeft_comp_tensorHom_assoc, hPP]
  have hC : ((P ▷ V) ≫ μ ≫ P) ⊗ₘ P = ((P ▷ V) ▷ V) ≫ (μ ▷ V) ≫ (P ⊗ₘ P) := by
    rw [← tensorHom_id (P ▷ V), ← tensorHom_id μ, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.id_comp]
  have hD : (V ◁ d.adjoint μ) ≫ (α_ V V V).inv ≫ ((P ▷ V) ▷ V) =
      (P ▷ V) ≫ (V ◁ d.adjoint μ) ≫ (α_ V V V).inv := by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left]
  calc (V ◁ (d.adjoint μ ≫ (P ⊗ₘ P))) ≫ (α_ V V V).inv ≫ (((P ⊗ₘ P) ≫ μ) ▷ V)
      = (V ◁ d.adjoint μ) ≫ ((V ◁ (P ⊗ₘ P)) ≫ (α_ V V V).inv) ≫ (((P ⊗ₘ P) ≫ μ) ▷ V) := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (V ◁ d.adjoint μ) ≫ (α_ V V V).inv ≫ (((P ▷ V) ≫ μ ≫ P) ⊗ₘ P) := by
        rw [hA, Category.assoc, hB, ← hgr]
    _ = (P ▷ V) ≫ ((V ◁ d.adjoint μ) ≫ (α_ V V V).inv ≫ (μ ▷ V)) ≫ (P ⊗ₘ P) := by
        rw [hC, reassoc_of% hD]
        simp only [Category.assoc]
    _ = (P ▷ V) ≫ μ ≫ d.adjoint μ ≫ (P ⊗ₘ P) := by
        rw [hfrob]
        simp only [Category.assoc]

end Neutral

/-! ## The neutral algebra on its points -/

section NeutralPoints

variable {d : MonoidalDagger Q} {V : Q} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)} {μ : V ⊗ V ⟶ V} {η : 𝟙_ Q ⟶ V}
  {P : V ⟶ V}

/-- The right unitor deletes a unit factor. -/
theorem tensorPt_rightUnitor' {K : Q} (q : 𝟙_ Q ⟶ K) : tensorPt q (𝟙 (𝟙_ Q)) ≫ (ρ_ K).hom = q := by
  rw [tensorPt, tensorHom_id, Category.assoc, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- **An associative product is associative on points.** -/
theorem tensorPt_mul_assoc (hassoc : (μ ▷ V) ≫ μ = (α_ V V V).hom ≫ (V ◁ μ) ≫ μ) (a b c : 𝟙_ Q ⟶ V) :
    tensorPt (tensorPt a b ≫ μ) c ≫ μ = tensorPt a (tensorPt b c ≫ μ) ≫ μ := by
  rw [← tensorPt_whiskerRight_assoc, hassoc, tensorPt_assoc_assoc, tensorPt_whiskerLeft_assoc]

/-- **A left unit is a left unit on points.** -/
theorem tensorPt_unit_mul (hunit : (η ▷ V) ≫ μ = (λ_ V).hom) (x : 𝟙_ Q ⟶ V) : tensorPt η x ≫ μ = x := by
  rw [← Category.id_comp η, ← tensorPt_whiskerRight_assoc, hunit, tensorPt_leftUnitor]

/-- **A right unit is a right unit on points.** -/
theorem tensorPt_mul_unit (hunit : (V ◁ η) ≫ μ = (ρ_ V).hom) (x : 𝟙_ Q ⟶ V) : tensorPt x η ≫ μ = x := by
  rw [← Category.id_comp η, ← tensorPt_whiskerLeft_assoc, hunit, tensorPt_rightUnitor']

/-- **The neutral algebra on orthonormal points** (Lemma 17.19, `m_N = s μ (P ⊗ P)` and `η_N = η / s`): let `μ` and
`η` be an associative, unital and Frobenius product and unit, `P` the projection onto the span of orthonormal points,
with `(P ⊗ 1) μ P = (P ⊗ P) μ`, `η P = η` and `|s|² ((P ⊗ P) μ)^* (P ⊗ P) μ = P`. If `M₀` and `e₀` are the coordinates
of `μ` and `η` on the points, then `s M₀` and `s⁻¹ e₀` are a special dagger Frobenius matrix algebra with identity
support: the coordinates of `m = s (P ⊗ P) μ` and `e = s⁻¹ η`. -/
theorem neutral_specialDaggerFrobeniusMatrix (h1 : 𝟙 (𝟙_ Q) ≠ 0)
    (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) (hP : pointsProj d u = P)
    (hassoc : (μ ▷ V) ≫ μ = (α_ V V V).hom ≫ (V ◁ μ) ≫ μ)
    (hunitL : (η ▷ V) ≫ μ = (λ_ V).hom) (hunitR : (V ◁ η) ≫ μ = (ρ_ V).hom)
    (hfrob : (V ◁ d.adjoint μ) ≫ (α_ V V V).inv ≫ (μ ▷ V) = μ ≫ d.adjoint μ)
    (hgr : (P ▷ V) ≫ μ ≫ P = (P ⊗ₘ P) ≫ μ) (hηP : η ≫ P = η)
    {s : ℂ} (hs : s ≠ 0) (hco : (s * star s) • (d.adjoint ((P ⊗ₘ P) ≫ μ) ≫ ((P ⊗ₘ P) ≫ μ)) = P)
    {M₀ : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hM₀ : ∀ n a b, tensorPt (u a) (u b) ≫ μ ≫ d.adjoint (u n) = M₀ n (a, b) • 𝟙 _)
    {e₀ : Fin k → ℂ} (he₀ : ∀ n, η ≫ d.adjoint (u n) = e₀ n • 𝟙 _) :
    SpecialDaggerFrobeniusMatrix (s • M₀) (colOf (s⁻¹ • e₀)) 1 := by
  have hPP : P ≫ P = P := hP ▸ pointsProj_idem horth
  have huP : ∀ n, u n ≫ P = u n := fun n => hP ▸ point_comp_pointsProj horth n
  have hPadj : d.adjoint P = P := hP ▸ pointsProj_adjoint d u
  have hgr0 : (P ⊗ₘ P) ≫ μ ≫ P = (P ⊗ₘ P) ≫ μ :=
    calc (P ⊗ₘ P) ≫ μ ≫ P = ((P ⊗ₘ P) ≫ μ) ≫ P := (Category.assoc _ _ _).symm
      _ = ((P ▷ V) ≫ μ ≫ P) ≫ P := by rw [hgr]
      _ = (P ▷ V) ≫ μ ≫ P := by simp only [Category.assoc, hPP]
      _ = (P ⊗ₘ P) ≫ μ := hgr
  have hm : ∀ x y : 𝟙_ Q ⟶ V, x ≫ P = x → y ≫ P = y →
      tensorPt x y ≫ (s • ((P ⊗ₘ P) ≫ μ)) = s • (tensorPt x y ≫ μ) := fun x y hx hy => by
    rw [Linear.comp_smul, tensorPt_tensorHom_assoc, hx, hy]
  have hxP : ∀ x y : 𝟙_ Q ⟶ V, x ≫ P = x → y ≫ P = y → (tensorPt x y ≫ μ) ≫ P = tensorPt x y ≫ μ :=
    fun x y hx hy =>
      calc (tensorPt x y ≫ μ) ≫ P = tensorPt (x ≫ P) (y ≫ P) ≫ μ ≫ P := by rw [hx, hy, Category.assoc]
        _ = tensorPt x y ≫ (P ⊗ₘ P) ≫ μ ≫ P := by rw [tensorPt_tensorHom_assoc]
        _ = tensorPt x y ≫ (P ⊗ₘ P) ≫ μ := by rw [hgr0]
        _ = tensorPt x y ≫ μ := by rw [tensorPt_tensorHom_assoc, hx, hy]
  have hmm : d.adjoint (s • ((P ⊗ₘ P) ≫ μ)) ≫ (s • ((P ⊗ₘ P) ≫ μ)) = P := by
    rw [map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, starRingEnd_apply, mul_comm]
    exact hco
  have hXadj : d.adjoint ((P ⊗ₘ P) ≫ μ) = d.adjoint μ ≫ (P ⊗ₘ P) := by
    rw [d.adjoint_comp, SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor, hPadj]
  refine specialDaggerFrobeniusMatrix_coord (m := s • ((P ⊗ₘ P) ≫ μ)) (e := s⁻¹ • η) h1 horth ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [hP, Linear.smul_comp, Category.assoc, hgr0]
  · rw [hP, Linear.comp_smul, tensorHom_comp_tensorHom_assoc, hPP]
  · intro n a b
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, tensorPt_tensorHom_assoc, huP, huP, hM₀, smul_smul,
      Matrix.smul_apply, smul_eq_mul]
  · rw [hP, Linear.smul_comp, hηP]
  · intro n
    rw [Linear.smul_comp, he₀, smul_smul, Pi.smul_apply, smul_eq_mul]
  · intro b
    rw [tensorPt_smul_left, Linear.smul_comp, hm η (u b) hηP (huP b), smul_smul, inv_mul_cancel₀ hs, one_smul,
      tensorPt_unit_mul hunitL]
  · intro a
    rw [tensorPt_smul_right, Linear.smul_comp, hm (u a) η (huP a) hηP, smul_smul, inv_mul_cancel₀ hs, one_smul,
      tensorPt_mul_unit hunitR]
  · intro a b c
    rw [hm (u a) (u b) (huP a) (huP b), hm (u b) (u c) (huP b) (huP c), tensorPt_smul_left, tensorPt_smul_right,
      Linear.smul_comp, Linear.smul_comp, hm _ (u c) (hxP (u a) (u b) (huP a) (huP b)) (huP c),
      hm (u a) _ (huP a) (hxP (u b) (u c) (huP b) (huP c)), tensorPt_mul_assoc hassoc]
  · intro n
    rw [hmm, huP]
  · intro a b
    simp only [map_smulₛₗ, hXadj, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [mul_comm (starRingEnd ℂ s) s]
    congr 1
    rw [compressed_frobenius hPP hfrob hgr, tensorPt_whiskerRight_assoc, huP]
    simp only [Category.assoc]
    rw [tensorPt_tensorHom_assoc, huP, huP]

end NeutralPoints

end SymPlGH.Evaluation.Symmetric
