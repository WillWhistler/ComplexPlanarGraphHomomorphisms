module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreRays

/-!
# The graded blocks of the super coordinate algebra have one dimension

See Lemmas 17.19 and 17.16.

Let a finite `*`-superalgebra `A` have its coordinates numbered by even and odd points (`eqv`), with the parity the
sign of the points. The separability operator lands in the even centre, which has no odd coordinates, and it is
self-adjoint, so it is supported on the even coordinates: with the inclusion `E` of the even coordinates
(`evenCoordIncl`), `sep = E S E^*` for `S = E^* sep E` (`evenCoordIncl_sep_evenCoordIncl`). Hence the centre Gram
operator of `A` is `E G E^*`, where `G = S M_e (S ⊗ S) M_e^* S` is the Gram operator in coordinates of the even
part `M_e = E^* m (E ⊗ E)` of the product (`centreG_eq_evenCoordIncl`), and its power rays are those of `G`
(`finitePowerRays_isometry`).

On a reading of the palette with orthonormal even points `U_i` and odd points `W_j`, when the centre projection is
supported on the points, kills the odd points and acts on the even points by the separability operator of `A`, and
the read product has coordinates `Mp` on the even points with `s Mp = M_e`, the Gram operator `G` has finitely many
power rays by the finite type of the enlarged record palette (`gramCoord_finitePowerRays`). So the centre Gram operator
of `A` has finitely many power rays (`superCentreG_finitePowerRays`) and every graded block of `A` has one dimension
(`exists_superBlockDim`, `exists_superBlockDim_of_one_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix Kronecker

universe u v

/-! ## The even coordinates of the super coordinate algebra -/

section Algebra

variable {A : FinSuperStarAlgebra} {m m' : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)

/-- **The inclusion of the even coordinates.** -/
def evenCoordIncl : Matrix (Fin A.N) (Fin m) ℂ := Matrix.of fun i a => if i = eqv (.inl a) then 1 else 0

/-- The adjoint even coordinate inclusion reads the even coordinates. -/
theorem evenCoordIncl_adj_mulVec (y : Fin A.N → ℂ) (a : Fin m) : ((evenCoordIncl eqv)ᴴ *ᵥ y) a = y (eqv (.inl a)) := by
  simp [evenCoordIncl, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- The even coordinate inclusion places a vector at the even coordinates. -/
theorem evenCoordIncl_mulVec_inl (x : Fin m → ℂ) (a : Fin m) : (evenCoordIncl eqv *ᵥ x) (eqv (.inl a)) = x a := by
  simp [evenCoordIncl, Matrix.mulVec, dotProduct]

/-- The even coordinate inclusion vanishes at the odd coordinates. -/
theorem evenCoordIncl_mulVec_inr (x : Fin m → ℂ) (j : Fin m') : (evenCoordIncl eqv *ᵥ x) (eqv (.inr j)) = 0 := by
  simp [evenCoordIncl, Matrix.mulVec, dotProduct]

/-- The inclusion of a coordinate vector of the even points. -/
theorem evenCoordIncl_mulVec_eq_sum (x : Fin m → ℂ) :
    evenCoordIncl eqv *ᵥ x = ∑ a, x a • (Pi.single (eqv (.inl a)) 1 : Fin A.N → ℂ) := by
  funext i
  obtain ⟨k, rfl⟩ := eqv.surjective i
  rcases k with b | j
  · rw [evenCoordIncl_mulVec_inl]
    simp [Finset.sum_apply, Pi.single_apply]
  · rw [evenCoordIncl_mulVec_inr]
    simp [Finset.sum_apply]

/-- A product with the adjoint of the inclusion reads the even rows. -/
theorem evenCoordIncl_adj_mul_apply {ι : Type} (X : Matrix (Fin A.N) ι ℂ) (n : Fin m) (c : ι) :
    ((evenCoordIncl eqv)ᴴ * X) n c = X (eqv (.inl n)) c := by
  simp [evenCoordIncl, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A product with the tensor square of the inclusion reads the even pairs of columns. -/
theorem mul_evenCoordIncl_kron_apply {ι : Type} [Fintype ι] (X : Matrix ι (Fin A.N × Fin A.N) ℂ) (i : ι) (a b : Fin m) :
    (X * (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv)) i (a, b) = X i (eqv (.inl a), eqv (.inl b)) := by
  simp [evenCoordIncl, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- **The inclusion of the even coordinates is an isometry.** -/
theorem evenCoordIncl_iso : (evenCoordIncl eqv)ᴴ * evenCoordIncl eqv = 1 :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by
    funext a
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, evenCoordIncl_adj_mulVec, evenCoordIncl_mulVec_inl,
      Matrix.one_mulVec])

/-- **The projection onto the even coordinates fixes the vectors without odd coordinates.** -/
theorem evenCoordIncl_proj_mulVec {y : Fin A.N → ℂ} (hy : ∀ j, y (eqv (.inr j)) = 0) :
    (evenCoordIncl eqv * (evenCoordIncl eqv)ᴴ) *ᵥ y = y := by
  funext i
  obtain ⟨k, rfl⟩ := eqv.surjective i
  rw [← Matrix.mulVec_mulVec]
  rcases k with a | j
  · rw [evenCoordIncl_mulVec_inl, evenCoordIncl_adj_mulVec]
  · rw [evenCoordIncl_mulVec_inr, hy j]

variable (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
include hγ

/-- **An even vector has no odd coordinates.** -/
theorem odd_coord_eq_zero_of_even {y : Fin A.N → ℂ} (hy : A.γ *ᵥ y = y) (j : Fin m') : y (eqv (.inr j)) = 0 := by
  have h := hγ y (.inr j)
  rw [hy] at h
  have h2 : sgn (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) (Sum.inr j : Fin m ⊕ Fin m')) = -1 := by
    show (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
    split_ifs with h1
    · exact absurd h1 (by decide)
    · rfl
  rw [h2] at h
  linear_combination h / 2

/-- **The separability operator is supported on the even coordinates**: `E E^* sep = sep`. -/
theorem evenCoordIncl_proj_sep : evenCoordIncl eqv * (evenCoordIncl eqv)ᴴ * A.sep = A.sep :=
  mat_ext_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec]
    exact evenCoordIncl_proj_mulVec eqv (odd_coord_eq_zero_of_even eqv hγ (sep_evenCentral x).1)

/-- **The separability operator is supported on the even coordinates on both sides**: `sep = E S E^*` with
`S = E^* sep E`. -/
theorem evenCoordIncl_sep_evenCoordIncl :
    evenCoordIncl eqv * ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) * (evenCoordIncl eqv)ᴴ = A.sep := by
  have hl := evenCoordIncl_proj_sep eqv hγ
  have hr : A.sep * (evenCoordIncl eqv * (evenCoordIncl eqv)ᴴ) = A.sep := by
    have h := congrArg Matrix.conjTranspose hl
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      sep_conjTranspose] at h
    exact h
  calc evenCoordIncl eqv * ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) * (evenCoordIncl eqv)ᴴ
      = (evenCoordIncl eqv * (evenCoordIncl eqv)ᴴ * A.sep) * (evenCoordIncl eqv * (evenCoordIncl eqv)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = A.sep := by rw [hl, hr]

/-- **The centre Gram operator is the Gram operator of the even coordinates** (Lemma 17.19): `G_A = E G E^*` with
`G = S M_e (S ⊗ S) M_e^* S`, `S = E^* sep E` and `M_e = E^* m (E ⊗ E)`. -/
theorem centreG_eq_evenCoordIncl :
    A.centreG = evenCoordIncl eqv * gramCoord ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv)
      ((evenCoordIncl eqv)ᴴ * A.m * (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv)) * (evenCoordIncl eqv)ᴴ := by
  have hs := evenCoordIncl_sep_evenCoordIncl eqv hγ
  have hk : A.sep ⊗ₖ A.sep = (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv) *
      (((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) ⊗ₖ ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv)) *
        (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hs]
  have e : A.centreG =
      (evenCoordIncl eqv * ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) * (evenCoordIncl eqv)ᴴ) * A.m *
      ((evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv) *
        (((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) ⊗ₖ ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv)) *
          (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv)ᴴ) * A.mᴴ *
      (evenCoordIncl eqv * ((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) * (evenCoordIncl eqv)ᴴ) := by
    rw [← hk, hs]
    rfl
  rw [e, gramCoord, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

end Algebra

/-- **The power rays of a matrix seen through an isometry** are those of the matrix. -/
theorem finitePowerRays_isometry {N k : ℕ} {E : Matrix (Fin N) (Fin k) ℂ} (hE : Eᴴ * E = 1)
    {G : Matrix (Fin k) (Fin k) ℂ} (h : Frames.FinitePowerRays G) : Frames.FinitePowerRays (E * G * Eᴴ) := by
  have hpow : ∀ j : ℕ, (E * G * Eᴴ) ^ (j + 1) = E * G ^ (j + 1) * Eᴴ := fun j => by
    induction j with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      calc E * G ^ (j + 1) * Eᴴ * (E * G * Eᴴ) = E * G ^ (j + 1) * (Eᴴ * E) * G * Eᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Matrix.mul_one, pow_succ G (j + 1)]; simp only [Matrix.mul_assoc]
  let Lin : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun X => E * X * Eᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  unfold Frames.FinitePowerRays at h ⊢
  have h' : (projectiveRay ℂ '' Set.range fun j : ℕ => G ^ (j + 1)).Finite := by
    rw [← Set.range_comp]
    exact h
  have h2 := finite_projectiveRay_image ℂ Lin _ h'
  have himage : Lin '' (Set.range fun j : ℕ => G ^ (j + 1)) = Set.range fun j : ℕ => (E * G * Eᴴ) ^ (j + 1) := by
    rw [← Set.range_comp]
    congr 1
    funext j
    exact (hpow j).symm
  rw [himage, ← Set.range_comp] at h2
  exact h2

/-! ## The power rays at a reading of the palette -/

section Reading

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R U)
  (hsupS : (∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (Wo j) ≫ Wo j) ≫ R.G (statePZ P words) =
    R.G (statePZ P words))
  (hodd : ∀ j, Wo j ≫ R.G (statePZ P words) = 0)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hPZ : ∀ i, U i ≫ R.G (statePZ P words) =
    coordPt U (fun n => 1 * (A.sep *ᵥ Pi.single (eqv (.inl i)) 1) (eqv (.inl n))))
  {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp) {s : ℂ}
  (hAmp : ∀ n a b, s • Mp n (a, b) = A.m (eqv (.inl n)) (eqv (.inl a), eqv (.inl b)))

include hsupS hodd in
/-- **The centre projection is supported on the even points** when it kills the odd points. -/
theorem statePZ_evenSupport : pointsProj d U ≫ R.G (statePZ P words) = R.G (statePZ P words) := by
  have h : (∑ j, d.adjoint (Wo j) ≫ Wo j) ≫ R.G (statePZ P words) = 0 := by
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hodd j, Limits.comp_zero]
  calc pointsProj d U ≫ R.G (statePZ P words)
      = (∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (Wo j) ≫ Wo j) ≫ R.G (statePZ P words) := by
        rw [Preadditive.add_comp, h, add_zero]
        rfl
    _ = R.G (statePZ P words) := hsupS

include hPZ in
/-- **The centre projection on points with coordinates** acts by the even block `E^* sep E` of the separability
operator. -/
theorem statePZ_evenCoord (x : Fin m → ℂ) :
    coordPt U x ≫ R.G (statePZ P words) = coordPt U (((evenCoordIncl eqv)ᴴ * A.sep * evenCoordIncl eqv) *ᵥ x) := by
  rw [coordPt_apply, Preadditive.sum_comp]
  simp only [Linear.smul_comp, hPZ, ← map_smul, ← map_sum]
  congr 1
  funext n
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, evenCoordIncl_adj_mulVec, evenCoordIncl_mulVec_eq_sum,
    Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Matrix.mulVec_smul]

include hAmp in
/-- **The even part of the product of `A`** is `s` times the coordinates of the read product on the even points. -/
theorem evenMul_eq : (evenCoordIncl eqv)ᴴ * A.m * (evenCoordIncl eqv ⊗ₖ evenCoordIncl eqv) = s • Mp := by
  ext n ⟨a, b⟩
  rw [Matrix.mul_assoc, evenCoordIncl_adj_mul_apply, mul_evenCoordIncl_kron_apply, Matrix.smul_apply, hAmp]

include horth hsupS hodd hγ hPZ hmul hAmp in
/-- **The centre Gram operator of the super coordinate algebra has finitely many power rays** (Lemma 17.19): it is
`|s|²` times the Gram operator in coordinates of the even points seen through the
inclusion of the even coordinates. -/
theorem superCentreG_finitePowerRays (hs : s ≠ 0) (φ : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ) (hφ : φ (𝟙 _) = 1) :
    Frames.FinitePowerRays A.centreG := by
  rw [centreG_eq_evenCoordIncl eqv hγ, evenMul_eq eqv hAmp, gramCoord_smul]
  refine finitePowerRays_isometry (evenCoordIncl_iso eqv)
    (finitePowerRays_smul ?_ (mul_ne_zero hs (star_ne_zero.mpr hs)))
  exact gramCoord_finitePowerRays horth hmul (statePZ_evenSupport hsupS hodd) (statePZ_evenCoord eqv hPZ) φ hφ

include horth hsupS hodd hγ hPZ hmul hAmp in
/-- **The graded blocks of the super coordinate algebra have one dimension** (Lemma 17.19: all `D_i` are one number
`D`; Lemma 17.27). -/
theorem exists_superBlockDim (hsp : A.m * A.mᴴ = 1) (hs : s ≠ 0) (φ : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ)
    (hφ : φ (𝟙 _) = 1) (Zb : A.EvenBlocks) : ∃ K : ℕ, ∀ l, Zb.k l = K := by
  by_cases h : Zb.r = 0
  · exact ⟨0, fun l => absurd l.2 (by omega)⟩
  · exact ⟨Zb.k ⟨0, Nat.pos_of_ne_zero h⟩, fun l => Zb.k_eq_of_powers hsp
      (superCentreG_finitePowerRays horth hsupS hodd eqv hγ hPZ hmul hAmp hs φ hφ) l _⟩

include horth hsupS hodd hγ hPZ hmul hAmp in
/-- **The graded blocks of the super coordinate algebra have one dimension** when the identity of the unit is
nonzero. -/
theorem exists_superBlockDim_of_one_ne_zero (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsp : A.m * A.mᴴ = 1) (hs : s ≠ 0)
    (Zb : A.EvenBlocks) : ∃ K : ℕ, ∀ l, Zb.k l = K := by
  obtain ⟨φ, hφ⟩ := exists_unitFunctional h1
  exact exists_superBlockDim horth hsupS hodd eqv hγ hPZ hmul hAmp hsp hs φ hφ Zb

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
