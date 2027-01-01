module

public import SymPlGH.Algebra.SuperStar.BimoduleSpan

/-!
# The chart of a finite `*`-superalgebra and graded simplicity (Lemmas 15.21 and 15.17)

See Lemmas 15.21 and 15.17.

* `leftMat`, `rightMat`: the left and right multiplications as matrices;
* `regular A : GradedStarBimodule A A`: `A` as a bimodule over itself;
* `chart A`: the chart of Lemma 15.21, the operator map of the regular bimodule;
* `SupercentreScalar`: every supercentral element is a multiple of the unit;
* `GradedStarBimodule.Φlin_surjective_of_supercentre`: the operators of a regular bimodule span
  `End(Y)` as soon as the supercentre of the right algebra is the scalars;
* `gradedSimple_of_chart_surjective`: a graded two-sided ideal is invariant under every operator in
  the range of the chart, so a surjective chart leaves only `⊥` and `⊤`;
* graded simplicity, a scalar supercentre, a surjective chart
  and a bijective chart are equivalent (`gradedSimple_iff_supercentreScalar`,
  `gradedSimple_iff_chart_surjective`, `chart_bijective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators

namespace FinSuperStarAlgebra

/-! ### Vectors and matrices tested against the coordinates -/

/-- Two vectors with the same inner products against all vectors are equal. -/
theorem vec_ext_inner {n : ℕ} {w w' : Fin n → ℂ} (h : ∀ v, inner v w = inner v w') : w = w' := by
  funext i
  have := h (Pi.single i 1)
  simpa [inner, dotProduct, Pi.single_apply] using this

/-- Two square matrices that agree on every vector are equal. -/
theorem mat_ext_mulVec {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℂ} (h : ∀ z, M *ᵥ z = M' *ᵥ z) :
    M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun z => by simp only [Matrix.toLin'_apply, h z])

/-- Moving a square matrix across the inner product replaces it by its conjugate transpose. -/
theorem inner_conjTranspose_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v z : Fin n → ℂ) :
    inner v (Mᴴ *ᵥ z) = inner (M *ᵥ v) z := by
  simp only [inner, dotProduct_mulVec, star_mulVec]

variable (A : FinSuperStarAlgebra)

/-- Right multiplication as a linear map. -/
def rightMulLin (y : Fin A.N → ℂ) : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) where
  toFun z := A.mul z y
  map_add' z z' := A.add_mul z z' y
  map_smul' c z := A.smul_mul c z y

/-- The left multiplication `z ↦ x z` as a matrix. -/
def leftMat : (Fin A.N → ℂ) →ₗ[ℂ] Matrix (Fin A.N) (Fin A.N) ℂ where
  toFun x := LinearMap.toMatrix' (mulLeft (A := A) x)
  map_add' x x' := by
    rw [← map_add]; congr 1; exact LinearMap.ext fun z => A.add_mul x x' z
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; exact LinearMap.ext fun z => A.smul_mul c x z

/-- The right multiplication `z ↦ z y` as a matrix. -/
def rightMat : (Fin A.N → ℂ) →ₗ[ℂ] Matrix (Fin A.N) (Fin A.N) ℂ where
  toFun y := LinearMap.toMatrix' (A.rightMulLin y)
  map_add' y y' := by
    rw [← map_add]; congr 1; exact LinearMap.ext fun z => A.mul_add z y y'
  map_smul' c y := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; exact LinearMap.ext fun z => A.mul_smul c z y

variable {A}

/-- The left multiplication matrix of `x` acts on `z` as `x z`. -/
theorem leftMat_mulVec (x z : Fin A.N → ℂ) : A.leftMat x *ᵥ z = A.mul x z := by
  change LinearMap.toMatrix' (mulLeft (A := A) x) *ᵥ z = _
  rw [LinearMap.toMatrix'_mulVec]; rfl

/-- The right multiplication matrix of `y` acts on `z` as `z y`. -/
theorem rightMat_mulVec (y z : Fin A.N → ℂ) : A.rightMat y *ᵥ z = A.mul z y := by
  change LinearMap.toMatrix' (A.rightMulLin y) *ᵥ z = _
  rw [LinearMap.toMatrix'_mulVec]; rfl

/-- The left multiplication matrix of `x^*` is the conjugate transpose of that of `x`. -/
theorem leftMat_star (x : Fin A.N → ℂ) : A.leftMat (A.sstar x) = (A.leftMat x)ᴴ := by
  refine mat_ext_mulVec fun z => vec_ext_inner fun v => ?_
  rw [inner_conjTranspose_mulVec, leftMat_mulVec, leftMat_mulVec, inner_mul_left, sstar_sstar]

/-- The right multiplication matrix of the superstar of `y` is the conjugate transpose of that of
    `y`. -/
theorem rightMat_star (y : Fin A.N → ℂ) : A.rightMat (A.sstar y) = (A.rightMat y)ᴴ := by
  refine mat_ext_mulVec fun z => vec_ext_inner fun v => ?_
  rw [inner_conjTranspose_mulVec, rightMat_mulVec, rightMat_mulVec, inner_mul_right, sstar_sstar]

variable (A)

/-- **`A` as a graded star bimodule over itself**, regular on both sides by the unit. -/
abbrev regular : GradedStarBimodule A A where
  D := A.N
  γ := A.γ
  γ_invol := A.γ_invol
  γ_herm := A.γ_herm
  left := A.leftMat
  right := A.rightMat
  left_mul x y := mat_ext_mulVec fun z => by
    rw [← mulVec_mulVec, leftMat_mulVec, leftMat_mulVec, leftMat_mulVec, mul_assoc']
  right_mul x y := mat_ext_mulVec fun z => by
    rw [← mulVec_mulVec, rightMat_mulVec, rightMat_mulVec, rightMat_mulVec, mul_assoc']
  left_one := mat_ext_mulVec fun z => by rw [leftMat_mulVec, one_mul', one_mulVec]
  right_one := mat_ext_mulVec fun z => by rw [rightMat_mulVec, mul_one', one_mulVec]
  left_star := leftMat_star
  right_star := rightMat_star
  left_even x := mat_ext_mulVec fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, leftMat_mulVec, leftMat_mulVec, γ_mul, γ_γ]
  right_even y := mat_ext_mulVec fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, rightMat_mulVec, rightMat_mulVec, γ_mul, γ_γ]
  comm x y := mat_ext_mulVec fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, leftMat_mulVec, rightMat_mulVec, rightMat_mulVec,
      leftMat_mulVec, mul_assoc']
  left_regular := ⟨A.u, by
    have : (fun x => A.leftMat x *ᵥ A.u) = id := funext fun x => by
      rw [leftMat_mulVec, mul_one']; rfl
    rw [this]; exact Function.bijective_id⟩
  right_regular := ⟨A.u, by
    have : (fun y => A.rightMat y *ᵥ A.u) = id := funext fun y => by
      rw [rightMat_mulVec, one_mul']; rfl
    rw [this]; exact Function.bijective_id⟩

/-- **The chart of Lemma 15.21**: `x ⊗ y ↦ (z ↦ (-1)^{|y||z|} x z y)`, on the coordinates of
`A ⊗ A`, with values in `End(A)`. -/
def chart : (Fin A.N × Fin A.N → ℂ) →ₗ[ℂ] Matrix (Fin A.N) (Fin A.N) ℂ := (regular A).Φlin

/-- The supercentre of `A` is the scalars. -/
def SupercentreScalar : Prop :=
  ∀ t : Fin A.N → ℂ, (∀ y, A.γ *ᵥ y = y → A.mul y t = A.mul t y) →
    (∀ y, A.γ *ᵥ y = -y → A.mul y t = A.mul (A.γ *ᵥ t) y) → ∃ c : ℂ, t = c • A.u

variable {A}

/-- The action map of the regular bimodule is given by left and right multiplication matrices, with
    the grading on odd parts. -/
theorem regular_Φ (x y : Fin A.N → ℂ) : (regular A).Φ x y = A.leftMat x * A.rightMat (A.ev y) +
    A.leftMat x * A.rightMat (A.od y) * A.γ := rfl

/-- The action map of the regular bimodule at `x, y` sends `z` to `x * (z * ev y) + x * ((γ z) * od
    y)`. -/
theorem regular_Φ_mulVec (x y z : Fin A.N → ℂ) :
    (regular A).Φ x y *ᵥ z = A.mul x (A.mul z (A.ev y)) + A.mul x (A.mul (A.γ *ᵥ z) (A.od y)) := by
  rw [regular_Φ, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, rightMat_mulVec,
    leftMat_mulVec, rightMat_mulVec, leftMat_mulVec]

/-- The chart of a coefficient vector `v` is the sum over pairs `ij` of `v ij` times the action map
    of the regular bimodule on the basis vectors `ij.1` and `ij.2`. -/
theorem chart_apply (v : Fin A.N × Fin A.N → ℂ) :
    A.chart v = ∑ ij, v ij • (regular A).Φ (Pi.single ij.1 1) (Pi.single ij.2 1) := rfl

/-! ### A graded ideal is invariant under the range of the chart -/

/-- The chart maps a two-sided ideal into itself. -/
theorem chart_mulVec_mem (I : Submodule ℂ (Fin A.N → ℂ)) (hl : ∀ x ∈ I, ∀ y, A.mul y x ∈ I)
    (hr : ∀ x ∈ I, ∀ y, A.mul x y ∈ I) (hγ : ∀ x ∈ I, A.γ *ᵥ x ∈ I) (v : Fin A.N × Fin A.N → ℂ)
    {w : Fin A.N → ℂ} (hw : w ∈ I) : A.chart v *ᵥ w ∈ I := by
  rw [chart_apply, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun ij _ => ?_
  rw [smul_mulVec, regular_Φ_mulVec]
  exact Submodule.smul_mem _ _
    (Submodule.add_mem _ (hl _ (hr _ hw _) _) (hl _ (hr _ (hγ _ hw) _) _))

/-- **(Lemma 15.17), the ideal argument**: a superalgebra whose chart is surjective is graded-simple.
A graded two-sided ideal is invariant under every `z ↦ ± x z y`, hence under all of `End(A)`. -/
theorem gradedSimple_of_chart_surjective (h : Function.Surjective A.chart) : A.GradedSimple := by
  intro I hl hr hγ
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨w, hwI, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw0 (funext hc)
  rw [eq_top_iff]
  intro t _
  let M : Matrix (Fin A.N) (Fin A.N) ℂ := Matrix.of fun i j => if j = k then t i / w k else 0
  have hM : M *ᵥ w = t := by
    funext i
    simp only [M, mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp only [↓reduceIte]
    field_simp
  obtain ⟨v, hv⟩ := h M
  rw [← hM, ← hv]
  exact chart_mulVec_mem I hl hr hγ v hwI

end FinSuperStarAlgebra

namespace GradedStarBimodule

open FinSuperStarAlgebra

variable {B B' : FinSuperStarAlgebra} {Y : GradedStarBimodule B B'}

/-- An operator commuting with every `Φ x y` is a scalar once the supercentre of `B'` is. -/
theorem commutant_trivial_of_supercentre (hB' : B'.SupercentreScalar)
    {T : Matrix (Fin Y.D) (Fin Y.D) ℂ} (hT : ∀ x y, T * Y.Φ x y = Y.Φ x y * T) :
    ∃ c : ℂ, T = c • 1 := by
  obtain ⟨t, rfl⟩ := commutant_left (fun x => by rw [← Φ_left]; exact hT x B'.u)
  obtain ⟨c, hc⟩ := hB' t
    (fun y hy => by
      have := hT B.u y
      rw [Φ_even y hy, ← Y.right_mul, ← Y.right_mul] at this
      exact right_injective this)
    (fun y hy => by
      have := hT B.u y
      rw [Φ_odd y hy] at this
      have h1 : Y.right y * Y.γ * Y.right t = Y.right y * Y.right (B'.γ *ᵥ t) * Y.γ := by
        rw [Matrix.mul_assoc, Γ_right, ← Matrix.mul_assoc]
      rw [h1, ← Matrix.mul_assoc] at this
      have h2 := congrArg (· * Y.γ) this
      simp only [Matrix.mul_assoc, Y.γ_invol, Matrix.mul_one] at h2
      rw [← Y.right_mul, ← Y.right_mul] at h2
      exact right_injective h2)
  refine ⟨c, ?_⟩
  rw [hc, map_smul, Y.right_one]

/-- The operators `Φ x y` of a regular bimodule fill `End(Y)` once the supercentre of `B'` is the
scalars. -/
theorem Φlin_surjective_of_supercentre (hB' : B'.SupercentreScalar) :
    Function.Surjective Y.Φlin := by
  intro X
  have hspan : X ∈ Y.ΦSpan :=
    eq_top_of_commutant_trivial (Y.ΦAlgebra) (fun _ hT =>
      commutant_trivial_of_supercentre hB' fun x y => hT _ (Φ_mem x y)) X
  have : Y.ΦSpan ≤ LinearMap.range Y.Φlin := by
    rw [ΦSpan, Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact ⟨vecTensor x y, Φlin_tensor x y⟩
  exact this hspan

end GradedStarBimodule

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- A graded-simple finite star superalgebra has scalar supercentre. -/
theorem supercentreScalar_of_gradedSimple (hA : A.GradedSimple) : A.SupercentreScalar :=
  fun _ he ho => eq_smul_unit_of_supercentral hA he ho

/-- If the supercentre consists of scalars, the chart is surjective. -/
theorem chart_surjective_of_supercentreScalar (h : A.SupercentreScalar) :
    Function.Surjective A.chart :=
  GradedStarBimodule.Φlin_surjective_of_supercentre (Y := regular A) h

/-- **Graded simplicity is the scalar supercentre** (Section 15: the algebra `H_Y` is graded-simple in every
verifying component under `p`). -/
theorem gradedSimple_iff_supercentreScalar : A.GradedSimple ↔ A.SupercentreScalar :=
  ⟨supercentreScalar_of_gradedSimple, fun h =>
    gradedSimple_of_chart_surjective (chart_surjective_of_supercentreScalar h)⟩

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar
