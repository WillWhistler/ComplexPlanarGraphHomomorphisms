module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordX
public import SymPlGH.Evaluation.Frames.Projections

/-!
# The blocks of the coordinate algebra have one dimension

See Lemma 17.19. For a reading of the palette with field lines on states with orthonormal points of
the strand having the
properties of `StateCentreDiagram`, the centre projection acts on points with coordinates by the separability operator
of the coordinate algebra (`statePZ_coord`), and the Gram diagram `P_Z m^* (P_Z ⊗ P_Z) m P_Z` acts by `(s s̄)⁻¹` times
the centre Gram operator `G` of the coordinate algebra (`gram_coord`). The powers of the Gram diagram are diagrams of
the enlarged record palette, whose readings lie on finitely many rays (`gramIter_rays_finite`); read through a linear
functional of the closed values, `G` has finitely many power rays (`centreG_finitePowerRays`), and the blocks of the
coordinate algebra have one dimension (`exists_blockDim`, `exists_blockDim_of_one_ne_zero`), which can be taken
nonzero (`exists_blockDim_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open OpenedPoints (tensorPt)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The Gram diagram of the centre projection**: `P_Z m^* (P_Z ⊗ P_Z) m P_Z`. -/
def gramDiag : Diagram (RecordGenX L.period words) αA αA :=
  .comp (.gen .proj) (.comp (.adjoint (.gen .mulA)) (.comp (.tensor (.gen .proj) (.gen .proj))
    (.comp (.gen .mulA) (.gen .proj))))

/-- The `(n + 1)`-fold composite of the Gram diagram. -/
def gramIter : ℕ → Diagram (RecordGenX L.period words) αA αA
  | 0 => gramDiag
  | n + 1 => .comp (gramIter n) gramDiag

/-- The coordinate vector of a point is real. -/
theorem star_single_one {k : ℕ} (n : Fin k) :
    star (Pi.single n (1 : ℂ) : Fin k → ℂ) = (Pi.single n 1 : Fin k → ℂ) := by
  funext m
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

/-- The conjugate pairing of a vector with a column of a matrix is a coordinate of the adjoint. -/
theorem star_dotProduct_mulVec_single {k : ℕ} (Mp : Matrix (Fin k) (Fin k × Fin k) ℂ) (y : Fin k → ℂ)
    (p : Fin k × Fin k) : star (star y ⬝ᵥ (Mp *ᵥ Pi.single p 1)) = (Mpᴴ *ᵥ y) p := by
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, MulZeroClass.mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star]
  exact Finset.sum_congr rfl fun n _ => mul_comm _ _

section Coordinates

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (hscale : pzScale P * c ^ 20 = sN * star sN)

include hscale in
/-- **The separability operator of the coordinate algebra** is the normalized `M c M^*` of the read product. -/
theorem coordAlgebra_sep_eq :
    (coordAlgebra laws hn).sep =
      (pzScale P * c ^ 20) • (Mp * OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin k) (Fin k)) * Mpᴴ) := by
  rw [← FinSuperStarAlgebra.m_swap_mH_eq_sep (A := coordAlgebra laws hn) rfl, hscale]
  exact smul_mul_swap_mul_adj sN Mp

include horth hpin hc hmul hunit hcross hC hscale in
/-- **The centre projection acts on points with coordinates by the separability operator.** -/
theorem statePZ_coord (x : Fin k → ℂ) :
    coordPt u x ≫ R.G (statePZ P words) = coordPt u ((coordAlgebra laws hn).sep *ᵥ x) := by
  rw [coordAlgebra_sep_eq laws hn hscale, coordPt_apply, Preadditive.sum_comp]
  simp only [Linear.smul_comp, statePZ_point_of horth hpin hc hmul hunit hcross hC, smul_smul, ← map_smul,
    ← map_sum]
  congr 1
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun m _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring

variable {S : Matrix (Fin k) (Fin k) ℂ}
  (hsupp : pointsProj d u ≫ R.G (statePZ P words) = R.G (statePZ P words))
  (hS : ∀ x, coordPt u x ≫ R.G (statePZ P words) = coordPt u (S *ᵥ x))

include hsupp hS in
/-- **A point with scalar pairings followed by the centre projection** is the point with the coordinates moved by the
action `S` of the centre projection. -/
theorem point_comp_statePZ (w : 𝟙_ Q ⟶ R.w αA) (x : Fin k → ℂ) (hw : ∀ n, w ≫ d.adjoint (u n) = x n • 𝟙 _) :
    w ≫ R.G (statePZ P words) = coordPt u (S *ᵥ x) := by
  rw [← hsupp, ← Category.assoc, comp_pointsProj_eq u w x hw, hS]

include hsupp hS hmul in
/-- **The read product followed by the centre projection on a tensor point with coordinates.** -/
theorem tensorPoint_mul_statePZ (x y : Fin k → ℂ) :
    R.tensorPoint (coordPt u x) (coordPt u y) ≫ R.G (stateMulA P words) ≫ R.G (statePZ P words) =
      coordPt u (S *ᵥ (Mp *ᵥ vecTensor x y)) := by
  rw [← Category.assoc]
  refine point_comp_statePZ hsupp hS _ _ fun n => ?_
  rw [Category.assoc, ← coordPt_single u n, coordPt_mul_coord hmul, star_single_one, single_dotProduct, one_mul]

/-- **A tensor of two maps on a tensor point** through the tensor comparison. -/
theorem tensorPoint_comp_tensorHom (p p' : 𝟙_ Q ⟶ R.w αA) (f g : R.w αA ⟶ R.w αA) :
    R.tensorPoint p p' ≫ (R.e αA αA).hom ≫ (f ⊗ₘ g) ≫ (R.e αA αA).inv = R.tensorPoint (p ≫ f) (p' ≫ g) := by
  unfold GeneratedReading.tensorPoint
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [OpenedPoints.tensorPt_tensorHom_assoc]

include hsupp hS hmul in
/-- **The adjoint product followed by the tensor square of the centre projection on a point with coordinates** is the
combination of the tensor points of the moved coordinate points with the coefficients `M^* y`. -/
theorem adjMul_tensorPZ (y : Fin k → ℂ) :
    coordPt u y ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
        (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv =
      ∑ p : Fin k × Fin k, (Mpᴴ *ᵥ y) p •
        R.tensorPoint (coordPt u (S *ᵥ Pi.single p.1 1)) (coordPt u (S *ᵥ Pi.single p.2 1)) := by
  have hPP : R.G (statePZ P words) ⊗ₘ R.G (statePZ P words) =
      (pointsProj d u ⊗ₘ pointsProj d u) ≫ (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) := by
    rw [tensorHom_comp_tensorHom, hsupp]
  have hsplit : (R.e αA αA).hom ≫ (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv =
      ((R.e αA αA).hom ≫ (pointsProj d u ⊗ₘ pointsProj d u) ≫ (R.e αA αA).inv) ≫
        ((R.e αA αA).hom ≫ (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv) := by
    conv_lhs => rw [hPP]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hsplit, ← Category.assoc, ← Category.assoc, comp_tensorProj u, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsc : (coordPt u y ≫ d.adjoint (R.G (stateMulA P words))) ≫ d.adjoint (R.tensorPoint (u p.1) (u p.2)) =
      (Mpᴴ *ᵥ y) p • 𝟙 _ := by
    have h1 : (coordPt u y ≫ d.adjoint (R.G (stateMulA P words))) ≫ d.adjoint (R.tensorPoint (u p.1) (u p.2)) =
        d.adjoint (R.tensorPoint (u p.1) (u p.2) ≫ R.G (stateMulA P words) ≫ d.adjoint (coordPt u y)) := by
      rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    rw [h1, ← coordPt_single u p.1, ← coordPt_single u p.2, coordPt_mul_coord hmul, map_smulₛₗ, d.adjoint_id,
      vecTensor_single_one, Prod.mk.eta, starRingEnd_apply, star_dotProduct_mulVec_single]
  rw [Category.assoc, hsc, Linear.smul_comp, Category.id_comp, tensorPoint_comp_tensorHom,
    ← coordPt_single u p.1, ← coordPt_single u p.2, hS, hS]

/-- **The Gram operator of the read product in coordinates**: `S M (S ⊗ S) M^* S`. -/
def gramCoord (S : Matrix (Fin k) (Fin k) ℂ) (Mp : Matrix (Fin k) (Fin k × Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  S * Mp * (S ⊗ₖ S) * Mpᴴ * S

include hsupp hS hmul in
/-- **The Gram diagram acts on points with coordinates by the Gram operator in coordinates.** -/
theorem gram_coord (x : Fin k → ℂ) :
    coordPt u x ≫ R.diag (recordGenMapX P words (statePZ P words)) gramDiag = coordPt u (gramCoord S Mp *ᵥ x) := by
  calc coordPt u x ≫ R.diag (recordGenMapX P words (statePZ P words)) gramDiag
      = (coordPt u (S *ᵥ x) ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
          (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv) ≫ R.G (stateMulA P words) ≫
            R.G (statePZ P words) := by
        change coordPt u x ≫ R.G (statePZ P words) ≫ d.adjoint (R.G (stateMulA P words)) ≫ ((R.e αA αA).hom ≫
          (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv) ≫ R.G (stateMulA P words) ≫
            R.G (statePZ P words) = _
        rw [← Category.assoc (coordPt u x), hS]
        simp only [Category.assoc]
    _ = (∑ p : Fin k × Fin k, (Mpᴴ *ᵥ (S *ᵥ x)) p •
          R.tensorPoint (coordPt u (S *ᵥ Pi.single p.1 1)) (coordPt u (S *ᵥ Pi.single p.2 1))) ≫
            R.G (stateMulA P words) ≫ R.G (statePZ P words) := by
        rw [adjMul_tensorPZ hmul hsupp hS]
    _ = coordPt u (gramCoord S Mp *ᵥ x) := by
        rw [Preadditive.sum_comp]
        simp only [Linear.smul_comp, tensorPoint_mul_statePZ hmul hsupp hS, ← map_smul, ← map_sum]
        congr 1
        have hv : ∀ p : Fin k × Fin k,
            vecTensor (S *ᵥ Pi.single p.1 (1 : ℂ)) (S *ᵥ Pi.single p.2 1) = (S ⊗ₖ S) *ᵥ Pi.single p 1 := fun p => by
          rw [← kron_mulVec_vecTensor, vecTensor_single_one]
        simp only [hv, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum, ← pi_eq_sum_univ', gramCoord,
          ← Matrix.mulVec_mulVec]

include hsupp hS hmul in
/-- **The iterated Gram diagram acts on points with coordinates by the powers of the Gram operator.** -/
theorem gramIter_coord (n : ℕ) (x : Fin k → ℂ) :
    coordPt u x ≫ R.diag (recordGenMapX P words (statePZ P words)) (gramIter n) =
      coordPt u ((gramCoord S Mp) ^ (n + 1) *ᵥ x) := by
  induction n generalizing x with
  | zero => rw [zero_add, pow_one]; exact gram_coord hmul hsupp hS x
  | succ n ih =>
    change coordPt u x ≫ R.diag (recordGenMapX P words (statePZ P words)) (gramIter n) ≫
      R.diag (recordGenMapX P words (statePZ P words)) gramDiag = _
    rw [← Category.assoc, ih, gram_coord hmul hsupp hS, Matrix.mulVec_mulVec, pow_succ' _ (n + 1)]

variable (ev : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ) (hev : ev (𝟙 _) = 1)

/-- **The coordinates of an endomorphism of the strand on the points**, read by a functional `ev` of the closed
values. -/
def endCoord (w : Fin k → (𝟙_ Q ⟶ R.w αA)) (φ : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ) :
    (R.w αA ⟶ R.w αA) →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun T := Matrix.of fun n m => φ (w m ≫ T ≫ d.adjoint (w n))
  map_add' T T' := by
    ext n m
    simp only [Matrix.of_apply, Matrix.add_apply, Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c T := by
    ext n m
    simp only [Matrix.of_apply, Matrix.smul_apply, Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul,
      RingHom.id_apply]

include horth hev in
/-- **An endomorphism acting on points with coordinates by a matrix has that matrix as coordinates.** -/
theorem endCoord_eq {T : R.w αA ⟶ R.w αA} {G : Matrix (Fin k) (Fin k) ℂ}
    (hT : ∀ x, coordPt u x ≫ T = coordPt u (G *ᵥ x)) : endCoord u ev T = G := by
  ext n m
  change ev (u m ≫ T ≫ d.adjoint (u n)) = G n m
  rw [← Category.assoc, ← coordPt_single u m, hT, coordPt_comp_adjoint horth, map_smul, hev, smul_eq_mul, mul_one,
    Matrix.mulVec_single_one]
  rfl

/-- **The enlarged record palette at the centre projection has finitely many rays of diagrams of the strand.** -/
theorem gramIter_rays_finite :
    (projectiveRay ℂ '' Set.range fun n : ℕ =>
      R.diag (recordGenMapX P words (statePZ P words)) (gramIter n)).Finite := by
  have hraw := recordPaletteX_rays_finite P words (statePZ P words) (statePZ_rep (statePZ P words)) αA αA
  let Glin : (statePalette P words).homSpan αA αA →ₗ[ℂ] (R.w αA ⟶ R.w αA) :=
    { toFun := R.G
      map_add' := R.G_add
      map_smul' := R.G_smul }
  let gs : ℕ → (statePalette P words).homSpan αA αA := fun n =>
    ⟨(recordPaletteX P words (statePZ P words)).read' (gramIter n), subPalette_homSpan_le _ _ _ _ _
      ((recordPaletteX P words (statePZ P words)).read_mem (gramIter n))⟩
  have hgs : (projectiveRay ℂ '' Set.range gs).Finite := by
    refine finite_projectiveRay_of_injective_linear_image ℂ (Submodule.subtype _) Subtype.coe_injective _ ?_
    refine hraw.subset ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨gramIter n, rfl⟩, rfl⟩
  have himage : Glin '' Set.range gs =
      Set.range fun n : ℕ => R.diag (recordGenMapX P words (statePZ P words)) (gramIter n) := by
    rw [← Set.range_comp]
    congr 1
    funext n
    exact GeneratedReading.G_read' R (recordGenMapX P words (statePZ P words)) (gramIter n)
  rw [← himage]
  exact finite_projectiveRay_image ℂ Glin _ hgs

include horth hsupp hS hmul hev in
/-- **The Gram operator in coordinates has finitely many power rays.** -/
theorem gramCoord_finitePowerRays : Frames.FinitePowerRays (gramCoord S Mp) := by
  have h := finite_projectiveRay_image ℂ (endCoord u ev) _ (gramIter_rays_finite (R := R))
  have himage : (endCoord u ev) ''
      (Set.range fun n : ℕ => R.diag (recordGenMapX P words (statePZ P words)) (gramIter n)) =
      Set.range fun n : ℕ => (gramCoord S Mp) ^ (n + 1) := by
    rw [← Set.range_comp]
    congr 1
    funext n
    exact endCoord_eq horth ev hev (gramIter_coord hmul hsupp hS n)
  rw [himage] at h
  unfold Frames.FinitePowerRays
  rw [← Set.range_comp] at h
  exact h

end Coordinates

/-! ## One block dimension -/

section Blocks

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

/-- The Gram operator in coordinates of a scaled product. -/
theorem gramCoord_smul {k : ℕ} (S : Matrix (Fin k) (Fin k) ℂ) (Mp : Matrix (Fin k) (Fin k × Fin k) ℂ) (s : ℂ) :
    gramCoord S (s • Mp) = (s * star s) • gramCoord S Mp := by
  simp only [gramCoord, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- **Finitely many power rays persist under a nonzero scalar.** -/
theorem finitePowerRays_smul {k : ℕ} {T : Matrix (Fin k) (Fin k) ℂ} (h : Frames.FinitePowerRays T) {s : ℂ}
    (hs : s ≠ 0) : Frames.FinitePowerRays (s • T) := by
  unfold Frames.FinitePowerRays at h ⊢
  have e : (fun j : ℕ => projectiveRay ℂ ((s • T) ^ (j + 1))) = fun j : ℕ => projectiveRay ℂ (T ^ (j + 1)) := by
    funext j
    rw [smul_pow, SymPlGH.projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hs)]
  rw [e]
  exact h

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {k : ℕ}
  {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (hscale : pzScale P * c ^ 20 = sN * star sN)
  (φ : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ) (hφ : φ (𝟙 _) = 1)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **A nonzero identity of the unit is read one by a linear functional of the closed values.** -/
theorem exists_unitFunctional (h1 : 𝟙 (𝟙_ Q) ≠ 0) : ∃ φ : (𝟙_ Q ⟶ 𝟙_ Q) →ₗ[ℂ] ℂ, φ (𝟙 _) = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ h1
  exact ⟨(f (𝟙 _))⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]⟩

include horth hpin hc hmul hunit hcross hC hscale hφ in
/-- **The centre Gram operator of the coordinate algebra has finitely many power rays** (Lemma 17.19): it is `s s̄`
times the coordinates of the Gram diagram, whose powers are diagrams of the enlarged record palette. -/
theorem centreG_finitePowerRays (hsN : sN ≠ 0) : Frames.FinitePowerRays (coordAlgebra laws hn).centreG := by
  have h := gramCoord_finitePowerRays horth hmul (statePZ_support_of horth hpin hc)
    (statePZ_coord horth hpin hc hmul hunit hcross hC laws hn hscale) φ hφ
  have e : (coordAlgebra laws hn).centreG = (sN * star sN) • gramCoord (coordAlgebra laws hn).sep Mp :=
    (rfl : (coordAlgebra laws hn).centreG = gramCoord (coordAlgebra laws hn).sep (sN • Mp)).trans
      (gramCoord_smul _ Mp sN)
  rw [e]
  exact finitePowerRays_smul h (mul_ne_zero hsN (star_ne_zero.mpr hsN))

include horth hpin hc hmul hunit hcross hC hscale hφ in
/-- **The blocks of the coordinate algebra have one dimension** (Lemma 17.19: all `D_i` are one number `D`). -/
theorem exists_blockDim (hsN : sN ≠ 0) (Zb : (coordAlgebra laws hn).EvenBlocks) : ∃ Dk : ℕ, ∀ l, Zb.k l = Dk := by
  by_cases h : Zb.r = 0
  · exact ⟨0, fun l => absurd l.2 (by omega)⟩
  · exact ⟨Zb.k ⟨0, Nat.pos_of_ne_zero h⟩, fun l => Zb.k_eq_of_powers (coordAlgebra_special laws hn)
      (centreG_finitePowerRays horth hpin hc hmul hunit hcross hC laws hn hscale φ hφ hsN) l _⟩

include horth hpin hc hmul hunit hcross hC hscale in
/-- **The blocks of the coordinate algebra have one dimension** when the identity of the unit is nonzero. -/
theorem exists_blockDim_of_one_ne_zero (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsN : sN ≠ 0) (Zb : (coordAlgebra laws hn).EvenBlocks) :
    ∃ Dk : ℕ, ∀ l, Zb.k l = Dk := by
  obtain ⟨φ, hφ⟩ := exists_unitFunctional h1
  exact exists_blockDim horth hpin hc hmul hunit hcross hC laws hn hscale φ hφ hsN Zb

include horth hpin hc hmul hunit hcross hC hscale in
/-- **The blocks of the coordinate algebra have one nonzero dimension** when the identity of the unit is nonzero. -/
theorem exists_blockDim_pos (h1 : 𝟙 (𝟙_ Q) ≠ 0) (hsN : sN ≠ 0) (Zb : (coordAlgebra laws hn).EvenBlocks) :
    ∃ Dk : ℕ, Dk ≠ 0 ∧ ∀ l, Zb.k l = Dk := by
  by_cases hr : Zb.r = 0
  · exact ⟨1, one_ne_zero, fun l => absurd l.2 (by omega)⟩
  obtain ⟨Dk, hDk⟩ := exists_blockDim_of_one_ne_zero horth hpin hc hmul hunit hcross hC laws hn hscale h1 hsN Zb
  refine ⟨Dk, ?_, hDk⟩
  have h2 := Zb.k_ne_zero (coordAlgebra_special laws hn) ⟨0, Nat.pos_of_ne_zero hr⟩
  rw [hDk] at h2
  exact_mod_cast h2

end Blocks

end SymPlGH.Evaluation.Ordinary.Palette
