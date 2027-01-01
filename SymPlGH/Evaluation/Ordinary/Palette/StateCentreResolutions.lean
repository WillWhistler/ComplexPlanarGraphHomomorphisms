module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreUnits

/-!
# The two centre resolutions of the strand by the block units of the neutral part

Lemma 17.19 (the even graded-centre points `I` of `N`; for a point `i`, `L_i` and `R_i` are the multiplications by
its block unit; the tags `P_g L_i R_j`), Lemma 17.19 (the block units of the neutral part, all of one dimension
`D`).

Let a reading of the palette with field lines on states carry orthonormal points `u_n` of the strand spanning the
neutral part: the read product of two points of the span lies in the span, with coordinates `M`, and the read unit lies
in it, with coordinates `e`. Let `s M` and `s⁻¹ e` be the product and the unit of a special dagger Frobenius coordinate
algebra, and `z_l` its block units. The **block states** `ε_l = Σ_n s z_l(n) u_n` multiply as the block units
(`prodStates_blockState`) and sum to the read unit (`sum_blockState`). When the left and the right multiplications by
points of the span commute with the projection onto the span, the two involutions of the strand fix each block state,
by the star of the coordinate algebra (`starState_blockState`, `starStateR_blockState`). Hence the left
multiplications by the block states, and the right multiplications by them, are two complete families of orthogonal
self-adjoint idempotents (`lmulA_blockState_*`, `rmulA_blockState_*`): the two centre resolutions of the strand.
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
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The star of the coordinate algebra -/

section Star

variable {k : ℕ} {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ} {sN : ℂ}
  (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k)

/-- **The star of the coordinate algebra in the coordinates of the product and the unit**: the pairing of the products
with the basis vectors on the right against the unit coordinates, up to `s̄ s⁻¹`. -/
theorem coordAlgebra_sstar_apply (x : Fin k → ℂ) (n : Fin k) :
    (coordAlgebra laws hn).sstar x n =
      star sN * sN⁻¹ * (star (Mp *ᵥ vecTensor x (Pi.single n 1)) ⬝ᵥ ev) := by
  have hs : (coordAlgebra laws hn).sstar x = frobStar (sN • Mp) (sN⁻¹ • ev) x := (frobStar_eq _ _ x).symm
  have hl : ∀ j, (leftOf (sN • Mp) x) j n = sN * (Mp *ᵥ vecTensor x (Pi.single n 1)) j := fun j => by
    have h := congrFun (leftAction_mulVec (sN • Mp) x (Pi.single n 1)) j
    rw [Matrix.mulVec_single_one, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
    exact h
  rw [hs]
  calc frobStar (sN • Mp) (sN⁻¹ • ev) x n = ∑ j, ((leftOf (sN • Mp) x)ᴴ) n j * (sN⁻¹ * ev j) := rfl
    _ = ∑ j, star sN * sN⁻¹ * (star ((Mp *ᵥ vecTensor x (Pi.single n 1)) j) * ev j) :=
        Finset.sum_congr rfl fun j _ => by rw [Matrix.conjTranspose_apply, hl j, star_mul']; ring
    _ = _ := by rw [← Finset.mul_sum]; rfl

end Star

/-! ## The block states -/

section Blocks

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

variable {R u}

variable (horth : PointsOrth R u) {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp)
  {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hNmul : (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R ≫ pointsProj d u =
    (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R)
  (hNunit : unitReadA P words R ≫ pointsProj d u = unitReadA P words R)

include horth hmul hNmul in
/-- **The read product of two points of the span** is the point with the coordinate product. -/
theorem prodStates_coordPt (x y : Fin k → ℂ) :
    prodStates P words R (coordPt u x) (coordPt u y) = coordPt u (Mp *ᵥ vecTensor x y) := by
  have hmP : ((pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R) ≫ pointsProj d u =
      (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R := by
    rw [Category.assoc, hNmul]
  have hM : ∀ n a b, tensorPt (u a) (u b) ≫ ((pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R) ≫
      d.adjoint (u n) = Mp n (a, b) • 𝟙 _ := fun n a b => by
    have h := hmul a b n
    rw [GeneratedReading.tensorPoint, Category.assoc] at h
    rw [Category.assoc, OpenedPoints.tensorPt_tensorHom_assoc, point_comp_pointsProj horth,
      point_comp_pointsProj horth, mulReadA, Category.assoc]
    exact h
  rw [coordPt_mulVec hmP hM, prodStates, OpenedPoints.tensorPt]
  simp only [Category.assoc]
  rw [← Category.assoc ((coordPt u x) ⊗ₘ (coordPt u y)), MonoidalCategory.tensorHom_comp_tensorHom,
    coordPt_comp_pointsProj horth, coordPt_comp_pointsProj horth]

include horth hNunit hunit in
/-- The read unit is the point with the unit coordinates. -/
theorem unitReadA_eq_coordPt : unitReadA P words R = coordPt u ev :=
  eq_coordPt d u _ ev hNunit fun n => by rw [unitReadA, Category.assoc]; exact hunit n

variable {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks)

/-- **The coordinates of a block unit** of the coordinate algebra, as coordinates of the points. -/
def centreBlockCoord (l : Fin Zb.r) : Fin k → ℂ := Zb.z l

/-- The block units multiply as orthogonal idempotents for the coordinate product. -/
theorem centreBlockCoord_mul (l l' : Fin Zb.r) :
    (sN • Mp) *ᵥ vecTensor (centreBlockCoord laws hn Zb l) (centreBlockCoord laws hn Zb l') =
      if l = l' then centreBlockCoord laws hn Zb l else 0 :=
  Zb.orth l l'

/-- The block units sum to the coordinate unit. -/
theorem centreBlockCoord_sum : ∑ l, centreBlockCoord laws hn Zb l = sN⁻¹ • ev := Zb.sum

/-- The block units are fixed by the star of the coordinate algebra. -/
theorem centreBlockCoord_sstar (l : Fin Zb.r) (n : Fin k) :
    centreBlockCoord laws hn Zb l n =
      star sN * sN⁻¹ * (star (Mp *ᵥ vecTensor (centreBlockCoord laws hn Zb l) (Pi.single n 1)) ⬝ᵥ ev) := by
  have h := coordAlgebra_sstar_apply laws hn (centreBlockCoord laws hn Zb l) n
  have hsa : (coordAlgebra laws hn).sstar (centreBlockCoord laws hn Zb l) = centreBlockCoord laws hn Zb l := Zb.sa l
  exact (congrFun hsa n).symm.trans h

/-- The block units are central for the coordinate product. -/
theorem centreBlockCoord_central (hsN : sN ≠ 0) (l : Fin Zb.r) (y : Fin k → ℂ) :
    Mp *ᵥ vecTensor y (centreBlockCoord laws hn Zb l) = Mp *ᵥ vecTensor (centreBlockCoord laws hn Zb l) y := by
  have h : (sN • Mp) *ᵥ vecTensor y (centreBlockCoord laws hn Zb l) =
      (sN • Mp) *ᵥ vecTensor (centreBlockCoord laws hn Zb l) y :=
    (Zb.central l).2 y
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  exact smul_right_injective _ hsN h

variable (u) in
/-- **The block state** of a block unit of the coordinate algebra: `Σ_n s z_l(n) u_n`. -/
def centreBlockState (l : Fin Zb.r) : 𝟙_ Q ⟶ R.w αA := coordPt u (sN • centreBlockCoord laws hn Zb l)

include horth hmul hNmul in
/-- **The block states multiply as the block units.** -/
theorem prodStates_blockState (l l' : Fin Zb.r) :
    prodStates P words R (centreBlockState u laws hn Zb l) (centreBlockState u laws hn Zb l') =
      if l = l' then centreBlockState u laws hn Zb l else 0 := by
  unfold centreBlockState
  rw [prodStates_coordPt horth hmul hNmul, vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul,
    Matrix.mulVec_smul, ← Matrix.smul_mulVec, centreBlockCoord_mul]
  split_ifs
  · rfl
  · rw [smul_zero, map_zero]

include horth hNunit hunit in
/-- **The block states sum to the read unit**, for a nonzero scale. -/
theorem sum_blockState (hsN : sN ≠ 0) : ∑ l, centreBlockState u laws hn Zb l = unitReadA P words R := by
  unfold centreBlockState
  rw [← map_sum (coordPt u) (fun l => sN • centreBlockCoord laws hn Zb l) Finset.univ, ← Finset.smul_sum,
    centreBlockCoord_sum,
    unitReadA_eq_coordPt horth hunit hNunit, smul_smul, mul_inv_cancel₀ hsN, one_smul]

include horth hmul hNmul in
/-- The left multiplications by the block states are orthogonal idempotents. -/
theorem lmulA_blockState_comp (l l' : Fin Zb.r) :
    lmulA P words R (centreBlockState u laws hn Zb l) ≫ lmulA P words R (centreBlockState u laws hn Zb l') =
      if l = l' then lmulA P words R (centreBlockState u laws hn Zb l) else 0 := by
  rw [lmulA_comp, prodStates_blockState horth hmul hNmul]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    exact map_zero (lmulLinA P words R)

include horth hmul hNmul in
/-- The right multiplications by the block states are orthogonal idempotents. -/
theorem rmulA_blockState_comp (l l' : Fin Zb.r) :
    rmulA P words R (centreBlockState u laws hn Zb l) ≫ rmulA P words R (centreBlockState u laws hn Zb l') =
      if l = l' then rmulA P words R (centreBlockState u laws hn Zb l) else 0 := by
  rw [rmulA_comp, prodStates_blockState horth hmul hNmul]
  split_ifs
  · rfl
  · exact map_zero (rmulLinA P words R)

include horth hNunit hunit in
/-- The left multiplications by the block states sum to the identity. -/
theorem sum_lmulA_blockState (hsN : sN ≠ 0) : ∑ l, lmulA P words R (centreBlockState u laws hn Zb l) = 𝟙 _ :=
  (map_sum (lmulLinA P words R) _ _).symm.trans ((congrArg (lmulLinA P words R)
    (sum_blockState horth hunit hNunit laws hn Zb hsN)).trans (lmulA_unit P words R))

include horth hNunit hunit in
/-- The right multiplications by the block states sum to the identity. -/
theorem sum_rmulA_blockState (hsN : sN ≠ 0) : ∑ l, rmulA P words R (centreBlockState u laws hn Zb l) = 𝟙 _ :=
  (map_sum (rmulLinA P words R) _ _).symm.trans ((congrArg (rmulLinA P words R)
    (sum_blockState horth hunit hNunit laws hn Zb hsN)).trans (rmulA_unit P words R))

/-- The involution of a state through the left of the cup is the read unit followed by the adjoint left
multiplication. -/
theorem starState_eq (x : 𝟙_ Q ⟶ R.w αA) :
    starState P words R x = unitReadA P words R ≫ d.adjoint (lmulA P words R x) := by
  rw [starState, lmulA, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight,
    OpenedPoints.adjoint_leftUnitor_inv']
  simp only [Category.assoc]

/-- The involution of a state through the right of the cup is the read unit followed by the adjoint right
multiplication. -/
theorem starStateR_eq (x : 𝟙_ Q ⟶ R.w αA) :
    starStateR P words R x = unitReadA P words R ≫ d.adjoint (rmulA P words R x) := by
  have hρ : d.adjoint (ρ_ (R.w αA)).inv = (ρ_ (R.w αA)).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [starStateR, rmulA, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hρ]
  simp only [Category.assoc]

variable (hcomm : ∀ x : Fin k → ℂ,
  pointsProj d u ≫ lmulA P words R (coordPt u x) = lmulA P words R (coordPt u x) ≫ pointsProj d u ∧
    pointsProj d u ≫ rmulA P words R (coordPt u x) = rmulA P words R (coordPt u x) ≫ pointsProj d u)

include horth hmul hunit hNmul hNunit hcomm in
/-- **The involution of a point of the span through the left of the cup** is the point with the coordinates of the
pairings of the products `x u_n` with the unit. -/
theorem starState_coordPt (x : Fin k → ℂ) :
    starState P words R (coordPt u x) =
      coordPt u (fun n => star (Mp *ᵥ vecTensor x (Pi.single n 1)) ⬝ᵥ ev) := by
  refine eq_coordPt d u _ _ ?_ fun n => ?_
  · rw [starState_eq, Category.assoc, ← pointsProj_adjoint d u, ← d.adjoint_comp, (hcomm x).1, d.adjoint_comp,
      pointsProj_adjoint, ← Category.assoc, hNunit]
  · rw [starState_eq, Category.assoc, ← d.adjoint_comp, ← prodStates_eq_comp_lmulA, ← coordPt_single u n,
      prodStates_coordPt horth hmul hNmul, unitReadA_eq_coordPt horth hunit hNunit,
      coordPt_comp_adjoint_coordPt horth]

include horth hmul hunit hNmul hNunit hcomm in
/-- **The involution of a point of the span through the right of the cup** is the point with the coordinates of the
pairings of the products `u_n x` with the unit. -/
theorem starStateR_coordPt (x : Fin k → ℂ) :
    starStateR P words R (coordPt u x) =
      coordPt u (fun n => star (Mp *ᵥ vecTensor (Pi.single n 1) x) ⬝ᵥ ev) := by
  refine eq_coordPt d u _ _ ?_ fun n => ?_
  · rw [starStateR_eq, Category.assoc, ← pointsProj_adjoint d u, ← d.adjoint_comp, (hcomm x).2, d.adjoint_comp,
      pointsProj_adjoint, ← Category.assoc, hNunit]
  · rw [starStateR_eq, Category.assoc, ← d.adjoint_comp, ← prodStates_eq_comp_rmulA, ← coordPt_single u n,
      prodStates_coordPt horth hmul hNmul, unitReadA_eq_coordPt horth hunit hNunit,
      coordPt_comp_adjoint_coordPt horth]

include horth hmul hunit hNmul hNunit hcomm in
/-- **The involution through the left of the cup fixes the block states**, for a nonzero scale. -/
theorem starState_blockState (hsN : sN ≠ 0) (l : Fin Zb.r) :
    starState P words R (centreBlockState u laws hn Zb l) = centreBlockState u laws hn Zb l := by
  unfold centreBlockState
  rw [starState_coordPt horth hmul hunit hNmul hNunit hcomm]
  congr 1
  funext n
  rw [Pi.smul_apply, smul_eq_mul, centreBlockCoord_sstar laws hn Zb l n, vecTensor_smul_left, Matrix.mulVec_smul,
    star_smul,
    smul_dotProduct, smul_eq_mul]
  field_simp

include horth hmul hunit hNmul hNunit hcomm in
/-- **The involution through the right of the cup fixes the block states**, for a nonzero scale: the block units are
central. -/
theorem starStateR_blockState (hsN : sN ≠ 0) (l : Fin Zb.r) :
    starStateR P words R (centreBlockState u laws hn Zb l) = centreBlockState u laws hn Zb l := by
  have hc : ∀ n, Mp *ᵥ vecTensor (Pi.single n 1) (sN • centreBlockCoord laws hn Zb l) =
      Mp *ᵥ vecTensor (sN • centreBlockCoord laws hn Zb l) (Pi.single n 1) := fun n => by
    rw [vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul,
      centreBlockCoord_central laws hn Zb hsN l]
  calc starStateR P words R (centreBlockState u laws hn Zb l) =
        starState P words R (centreBlockState u laws hn Zb l) := by
        unfold centreBlockState
        rw [starStateR_coordPt horth hmul hunit hNmul hNunit hcomm,
          starState_coordPt horth hmul hunit hNmul hNunit hcomm]
        simp only [hc]
    _ = centreBlockState u laws hn Zb l := starState_blockState horth hmul hunit hNmul hNunit laws hn Zb hcomm hsN l

include horth hmul hunit hNmul hNunit hcomm in
/-- The left multiplications by the block states are self-adjoint. -/
theorem lmulA_blockState_adjoint (hsN : sN ≠ 0) (l : Fin Zb.r) :
    d.adjoint (lmulA P words R (centreBlockState u laws hn Zb l)) =
      lmulA P words R (centreBlockState u laws hn Zb l) := by
  rw [lmulA_adjoint, starState_blockState horth hmul hunit hNmul hNunit laws hn Zb hcomm hsN]

include horth hmul hunit hNmul hNunit hcomm in
/-- The right multiplications by the block states are self-adjoint. -/
theorem rmulA_blockState_adjoint (hsN : sN ≠ 0) (l : Fin Zb.r) :
    d.adjoint (rmulA P words R (centreBlockState u laws hn Zb l)) =
      rmulA P words R (centreBlockState u laws hn Zb l) := by
  rw [rmulA_adjoint, starStateR_blockState horth hmul hunit hNmul hNunit laws hn Zb hcomm hsN]

end Blocks

end SymPlGH.Evaluation.Ordinary.Palette
