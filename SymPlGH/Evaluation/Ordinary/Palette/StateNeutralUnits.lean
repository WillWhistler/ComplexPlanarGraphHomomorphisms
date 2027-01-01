module

public import SymPlGH.Evaluation.Ordinary.Palette.StateMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreRays
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreResolutions
public import SymPlGH.Algebra.SuperStar.StarMatrixUnits

/-!
# The matrix units of the neutral algebra as states of the strand

Lemma 17.19 (with `eta_i` the unit of the `i`-th graded block, all `D_i` are one number `D`; all blocks are of
type M or all of type Q), Lemma 17.27 (matrix factors are taken in orthonormal homogeneous matrix units with one
scale per corner, by the left and right star actions).

At a reading of the palette with field lines on states, let `u_n` be orthonormal points of the strand whose span `N`
(the range of `Π = Σ u_n^† u_n`) contains the read unit and is graded by the read product on both sides,
`(Π ⊗ 1) μ Π = (Π ⊗ Π) μ = (1 ⊗ Π) μ Π`, and let the read product and unit have the coordinates `M` and `e` on the
points. Then the multiplications by a state of `N` commute with `Π` (`lmulA_comm_pointsProj`,
`rmulA_comm_pointsProj`) and `N` is closed under the product (`pointsProj_mul_closed`), so the product of two states of
`N` is the state with the coordinates of `M` on the tensor of their coordinates, and the two involutions of a state of
`N` are the states whose coordinates pair the product with the unit through the left and through the right
(`prodStates_coordPt`, `starState_coordPt`, `starStateR_coordPt` of `StateCentreResolutions`).

For the coordinate algebra of `s M` and `s⁻¹ e` (`coordAlgebra`, `s` real), the states `s Σ_n c_n u_n` of matrix units
`c` of its blocks are matrix units of the blocks of the neutral algebra as states of the strand
(`stateMatrixUnits_of_coordinates`): the product, the unit and both involutions of the states are those of the
coordinates, the two involutions agreeing on `N` by the trace law of the coordinate algebra. With the blocks of one
dimension `D` Lemma 17.19, the coordinate algebra has such matrix units of size `√D` (`exists_starMatrixUnits`),
whence matrix units of the neutral algebra of one size, the diagonal ones of a block summing to its block state
(`centreBlockState`), every unit `s` times the state of its coordinates (`stateMatrixUnits_of_blocks`,
`exists_stateMatrixUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra SymPlGH.CopyPartition
open OpenedPoints (tensorPt)
open Matrix
open scoped BigOperators

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}

/-! ## Scalars and states -/

/-- The star state is conjugate-linear in the scalar. -/
theorem starState_smul (a : ℂ) (z : 𝟙_ Q ⟶ R.w αA) :
    starState P words R (a • z) = star a • starState P words R z := by
  unfold starState
  rw [map_smulₛₗ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
  rfl

/-- The right star state is conjugate-linear in the scalar. -/
theorem starStateR_smul (a : ℂ) (z : 𝟙_ Q ⟶ R.w αA) :
    starStateR P words R (a • z) = star a • starStateR P words R z := by
  unfold starStateR
  rw [map_smulₛₗ, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
  rfl

/-! ## A graded span of orthonormal points -/

section Points

variable {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u)
  (hgrL : (pointsProj d u ▷ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))) ≫ mulReadA P words R ≫
    pointsProj d u = (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R)
  (hgrR : (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ◁ pointsProj d u) ≫ mulReadA P words R ≫
    pointsProj d u = (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R)

include horth hgrL in
/-- **Left multiplication by a state of the span commutes with its projection.** -/
theorem lmulA_comm_pointsProj {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ pointsProj d u = z) :
    lmulA P words R z ≫ pointsProj d u = pointsProj d u ≫ lmulA P words R z := by
  have h1 : (z ▷ R.w αA) ≫ (pointsProj d u ▷ R.w αA) = z ▷ R.w αA := by rw [← comp_whiskerRight, hz]
  have h2 : (pointsProj d u ▷ R.w αA) ≫ mulReadA P words R ≫ pointsProj d u =
      (pointsProj d u ▷ R.w αA) ≫ (R.w αA ◁ pointsProj d u) ≫ mulReadA P words R := by
    rw [hgrL, MonoidalCategory.tensorHom_def, Category.assoc]
  have h3 : (z ▷ R.w αA) ≫ (R.w αA ◁ pointsProj d u) = (𝟙_ Q ◁ pointsProj d u) ≫ (z ▷ R.w αA) :=
    (whisker_exchange z (pointsProj d u)).symm
  have h4 : (λ_ (R.w αA)).inv ≫ (𝟙_ Q ◁ pointsProj d u) = pointsProj d u ≫ (λ_ (R.w αA)).inv :=
    (leftUnitor_inv_naturality (pointsProj d u)).symm
  unfold lmulA
  simp only [Category.assoc]
  conv_lhs => rw [← h1]
  rw [Category.assoc, h2, reassoc_of% h1, reassoc_of% h3, reassoc_of% h4]

include horth hgrR in
/-- **Right multiplication by a state of the span commutes with its projection.** -/
theorem rmulA_comm_pointsProj {z : 𝟙_ Q ⟶ R.w αA} (hz : z ≫ pointsProj d u = z) :
    rmulA P words R z ≫ pointsProj d u = pointsProj d u ≫ rmulA P words R z := by
  have h1 : (R.w αA ◁ z) ≫ (R.w αA ◁ pointsProj d u) = R.w αA ◁ z := by
    rw [← MonoidalCategory.whiskerLeft_comp, hz]
  have h2 : (R.w αA ◁ pointsProj d u) ≫ mulReadA P words R ≫ pointsProj d u =
      (R.w αA ◁ pointsProj d u) ≫ (pointsProj d u ▷ R.w αA) ≫ mulReadA P words R := by
    rw [hgrR, MonoidalCategory.tensorHom_def', Category.assoc]
  have h3 : (R.w αA ◁ z) ≫ (pointsProj d u ▷ R.w αA) = (pointsProj d u ▷ 𝟙_ Q) ≫ (R.w αA ◁ z) :=
    whisker_exchange (pointsProj d u) z
  have h4 : (ρ_ (R.w αA)).inv ≫ (pointsProj d u ▷ 𝟙_ Q) = pointsProj d u ≫ (ρ_ (R.w αA)).inv :=
    (rightUnitor_inv_naturality (pointsProj d u)).symm
  unfold rmulA
  simp only [Category.assoc]
  conv_lhs => rw [← h1]
  rw [Category.assoc, h2, reassoc_of% h1, reassoc_of% h3, reassoc_of% h4]

include horth hgrL in
/-- **The span is closed under the read product**: the product followed by the projection, on the tensor square of the
projection, is the product. -/
theorem pointsProj_mul_closed :
    (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R ≫ pointsProj d u =
      (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R := by
  have hWW : (R.w αA ◁ pointsProj d u) ≫ (R.w αA ◁ pointsProj d u) = R.w αA ◁ pointsProj d u := by
    rw [← MonoidalCategory.whiskerLeft_comp, pointsProj_idem horth]
  calc (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R ≫ pointsProj d u =
        (R.w αA ◁ pointsProj d u) ≫ ((pointsProj d u ▷ R.w αA) ≫ mulReadA P words R ≫ pointsProj d u) := by
        rw [MonoidalCategory.tensorHom_def', Category.assoc]
    _ = (R.w αA ◁ pointsProj d u) ≫ (R.w αA ◁ pointsProj d u) ≫ (pointsProj d u ▷ R.w αA) ≫
        mulReadA P words R := by
        rw [hgrL, MonoidalCategory.tensorHom_def', Category.assoc]
    _ = (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R := by
        rw [reassoc_of% hWW, MonoidalCategory.tensorHom_def', Category.assoc]

variable {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp)

variable {ev : Fin k → ℂ} (hunit : UnitCoords R u ev) (hη : unitReadA P words R ≫ pointsProj d u = unitReadA P words R)

include horth hgrL hgrR in
/-- The multiplications by a state of the span commute with its projection, in the form of `starState_coordPt`. -/
theorem lmulA_rmulA_comm_pointsProj (x : Fin k → ℂ) :
    pointsProj d u ≫ lmulA P words R (coordPt u x) = lmulA P words R (coordPt u x) ≫ pointsProj d u ∧
      pointsProj d u ≫ rmulA P words R (coordPt u x) = rmulA P words R (coordPt u x) ≫ pointsProj d u :=
  ⟨(lmulA_comm_pointsProj horth hgrL (coordPt_comp_pointsProj horth x)).symm,
    (rmulA_comm_pointsProj horth hgrR (coordPt_comp_pointsProj horth x)).symm⟩

/-! ## Matrix units of the coordinate algebra -/

variable {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k)

/-- The star of the coordinate algebra pairs the product with the unit through the left, for a real scale. -/
theorem coordAlgebra_sstar_real (hsN : star sN = sN) (hsN0 : sN ≠ 0) (x : Fin k → ℂ) (m : Fin k) :
    star (Mp *ᵥ vecTensor x (Pi.single m 1)) ⬝ᵥ ev = (coordAlgebra laws hn).sstar x m := by
  rw [coordAlgebra_sstar_apply, hsN, mul_inv_cancel₀ hsN0, one_mul]

include horth hgrL hgrR hmul hunit hη in
/-- **Matrix units of the coordinate algebra give matrix units of the neutral algebra as states of the strand**:
`s Σ_n c_n u_n`. -/
theorem stateMatrixUnits_of_coordinates (hsN : star sN = sN) (hsN0 : sN ≠ 0) {r s : ℕ}
    {c : Fin r → Fin s → Fin s → Fin k → ℂ} (hc : StarMatrixUnits (coordAlgebra laws hn) c) :
    StateMatrixUnits P words R (fun i p q => sN • coordPt u (c i p q)) where
  mul i p q i' p' q' := by
    have h : sN • (Mp *ᵥ vecTensor (c i p q) (c i' p' q')) = if i = i' ∧ q = p' then c i p q' else 0 := by
      rw [← smul_mulVec]
      exact hc.mul i p q i' p' q'
    have hs : prodStates P words R (sN • coordPt u (c i p q)) (sN • coordPt u (c i' p' q')) =
        (sN * sN) • prodStates P words R (coordPt u (c i p q)) (coordPt u (c i' p' q')) := by
      unfold prodStates
      rw [smul_tensorHom_smul, Linear.smul_comp, Linear.comp_smul]
    rw [hs, prodStates_coordPt horth hmul (pointsProj_mul_closed horth hgrL), ← smul_smul, ← map_smul, h]
    split_ifs
    · rfl
    · rw [map_zero, smul_zero]
  star i p q := by
    have h : (fun m => star (Mp *ᵥ vecTensor (c i p q) (Pi.single m 1)) ⬝ᵥ ev) = c i q p := by
      funext m
      rw [coordAlgebra_sstar_real laws hn hsN hsN0]
      exact congrFun (hc.star i p q) m
    rw [starState_smul, hsN, starState_coordPt horth hmul hunit (pointsProj_mul_closed horth hgrL) hη
      (lmulA_rmulA_comm_pointsProj horth hgrL hgrR), h]
  starR i p q := by
    have ht : ∀ m, star (Mp *ᵥ vecTensor (Pi.single m 1) (c i p q)) ⬝ᵥ ev =
        star (Mp *ᵥ vecTensor (c i p q) (Pi.single m 1)) ⬝ᵥ ev := fun m => by
      have h := (coordAlgebra laws hn).trace (Pi.single m 1) (c i p q)
      change star (sN⁻¹ • ev) ⬝ᵥ ((sN • Mp) *ᵥ vecTensor (Pi.single m 1) (c i p q)) =
        star (sN⁻¹ • ev) ⬝ᵥ ((sN • Mp) *ᵥ vecTensor (c i p q) (Pi.single m 1)) at h
      simp only [smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
      have hne : star sN⁻¹ * sN ≠ 0 := by
        rw [star_inv₀, hsN]
        exact mul_ne_zero (inv_ne_zero hsN0) hsN0
      have h1 : (star sN⁻¹ * sN) * (star ev ⬝ᵥ (Mp *ᵥ vecTensor (Pi.single m 1) (c i p q))) =
          (star sN⁻¹ * sN) * (star ev ⬝ᵥ (Mp *ᵥ vecTensor (c i p q) (Pi.single m 1))) := by
        rw [_root_.mul_comm (star sN⁻¹) sN, _root_.mul_assoc, _root_.mul_assoc]
        exact h
      have h' := mul_left_cancel₀ hne h1
      have key : ∀ X : Fin k → ℂ, star X ⬝ᵥ ev = star (star ev ⬝ᵥ X) := fun X => by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, _root_.star_star, _root_.mul_comm]
      rw [key, key, h']
    have h : (fun m => star (Mp *ᵥ vecTensor (Pi.single m 1) (c i p q)) ⬝ᵥ ev) = c i q p := by
      funext m
      rw [ht, coordAlgebra_sstar_real laws hn hsN hsN0]
      exact congrFun (hc.star i p q) m
    rw [starStateR_smul, hsN, starStateR_coordPt horth hmul hunit (pointsProj_mul_closed horth hgrL) hη
      (lmulA_rmulA_comm_pointsProj horth hgrL hgrR), h]
  sum := by
    have h : ∑ i, ∑ p, c i p p = sN⁻¹ • ev := hc.sum
    simp only [← Finset.smul_sum, ← map_sum]
    rw [h, unitReadA_eq_coordPt horth hunit hη, map_smul, smul_smul, mul_inv_cancel₀ hsN0, one_smul]

include horth hgrL hgrR hmul hunit hη laws hn in
/-- **Matrix units of the blocks of the neutral algebra, of one size, as states of the strand**
(Lemmas 17.19 and 17.27): when the blocks of the coordinate algebra have one dimension `D`, it is
the square of the size `√D` of
matrix units of the blocks, which give states of the strand. -/
theorem stateMatrixUnits_of_blocks (hsN : star sN = sN) (hsN0 : sN ≠ 0) (Zb : (coordAlgebra laws hn).EvenBlocks)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) :
    ∃ (c : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) → Fin k → ℂ)
      (f : Fin Zb.r → Fin (Nat.sqrt Dk) → Fin (Nat.sqrt Dk) → (𝟙_ Q ⟶ R.w αA)),
      StateMatrixUnits P words R f ∧ (∀ l, Zb.k l = Nat.sqrt Dk ^ 2) ∧
        (∀ l, ∑ p, f l p p = centreBlockState u laws hn Zb l) ∧ (∀ l p q, f l p q = sN • coordPt u (c l p q)) ∧
        ∀ l p q, ∃ x, f l p q = coordPt u x := by
  obtain ⟨cu, hcu, hdiag, hsq⟩ := exists_starMatrixUnits (A := coordAlgebra laws hn) rfl Zb hk
  refine ⟨cu, _, stateMatrixUnits_of_coordinates horth hgrL hgrR hmul hunit hη laws hn hsN hsN0 hcu, hsq,
    fun l => ?_, fun l p q => rfl, fun l p q => ⟨sN • cu l p q, (map_smul _ _ _).symm⟩⟩
  rw [← Finset.smul_sum, centreBlockState, centreBlockCoord, ← hdiag l]
  exact (((coordPt u).map_smul sN (∑ p, cu l p p)).trans
    (congrArg (sN • ·) (map_sum (coordPt u) (fun p => cu l p p) Finset.univ))).symm

end Points

end SymPlGH.Evaluation.Ordinary.Palette
