module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreDiagram

/-!
# The coproduct, the counit and the passages of the normalized block points

Lemma 17.19 (the centre code `P_Z` of the neutral part and its points),
Lemma 17.16. Let a reading of the palette with field lines on states carry orthonormal points
`u_n` of the strand with the properties of `StateCentreDiagram`, and let `z_i = D^(-1/2) Σ_n z_i(n) u_n` be the
normalized block points of the coordinate algebra, all blocks of dimension `D`.

* Points with coordinates pass the crossings of the strand literally when the `u_n` do (`coordPt_passes`).
* The read product pairs points with coordinates by the coordinate product (`coordPt_mul_coord`), and the read unit by
  the unit coordinates (`coordPt_unit_coord`).
* The adjoint product followed by the tensor square of the centre projection sends `z_i` to `D^(-1/2) s̄⁻¹ z_i ⊗ z_i`
  (`centrePt_coproduct`), and the adjoint unit sends it to `s̄ D^(1/2)` times the vacuum (`centrePt_counit`), for the
  scale `s` of the coordinate algebra.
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
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))


/-! ## The coordinates of the normalized block units -/

section Scalars

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk)
  {sN : ℂ}

/-- The normalization `D^(-1/2)` is real. -/
theorem star_sqrt_inv (Dk : ℕ) : star (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) = ((Real.sqrt Dk : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

include hsp hk in
/-- **The coordinate product of two normalized block units against a third** is `D^(-1/2) s⁻¹` on three equal
blocks and zero otherwise, for a product `m = s M`. -/
theorem centreBlock_mul_pair {Mp : Matrix (Fin A.N) (Fin A.N × Fin A.N) ℂ} (hm : A.m = sN • Mp) (hsN : sN ≠ 0)
    (hD : Dk ≠ 0) (i a b : Fin Zb.r) :
    star ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z i) ⬝ᵥ (Mp *ᵥ vecTensor ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z a)
        ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z b)) =
      if (a, b) = (i, i) then (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * sN⁻¹ else 0 := by
  have hm' : Mp *ᵥ vecTensor ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z a) ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z b) =
      ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * sN⁻¹) • A.mul (Zb.z a) (Zb.z b) := by
    rw [vecTensor_smul_left, vecTensor_smul_right, smul_smul, Matrix.mulVec_smul, FinSuperStarAlgebra.mul, hm,
      Matrix.smul_mulVec, smul_smul, mul_assoc _ sN⁻¹ sN, inv_mul_cancel₀ hsN, mul_one]
  rw [hm', Zb.orth]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    change FinSuperStarAlgebra.inner _ _ = _
    rw [inner_smul_right', inner_smul_left', star_sqrt_inv, Zb.inner_z, Zb.τ_z hsp, hk]
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, ite_eq_left rfl]
      linear_combination ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * sN⁻¹) * sqrt_inv_mul_self hD
    · rw [ite_eq_right hia, ite_eq_right (fun h => hia (Prod.mk.inj h).1.symm), MulZeroClass.mul_zero,
        MulZeroClass.mul_zero]
  · rw [ite_eq_right hab, smul_zero, dotProduct_zero,
      ite_eq_right (fun h => hab ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm))]

include hsp hk in
/-- **The unit coordinates against a normalized block unit** are `s D^(1/2)`, written `s (D^(-1/2) D)`, for a unit
`u = s⁻¹ e`. -/
theorem centreBlock_unit_pair {ev : Fin A.N → ℂ} (hu : A.u = sN⁻¹ • ev) (hsN : sN ≠ 0) (i : Fin Zb.r) :
    star ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z i) ⬝ᵥ ev = sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)) := by
  have hev : ev = sN • A.u := by rw [hu, smul_smul, mul_inv_cancel₀ hsN, one_smul]
  have hτ : FinSuperStarAlgebra.inner (Zb.z i) A.u = (Dk : ℂ) := by
    rw [← inner_conj]
    change star (A.τ (Zb.z i)) = _
    rw [Zb.τ_z hsp, hk, star_natCast]
  change FinSuperStarAlgebra.inner _ _ = _
  rw [hev, inner_smul_left', inner_smul_right', star_sqrt_inv, hτ]
  ring

end Scalars

section CentreOps

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- **The points of the strand pass the crossings of the strand with every letter literally.** -/
def PointsPass : Prop :=
  ∀ (b : PLetter L.period) n, R.PointPasses (u n) (R.G (stateLetterCross P words (some CompiledLetter.even) b))

variable {R u}

/-- **Points with coordinates pass the crossings literally** when the points do. -/
theorem coordPt_passes (hpass : PointsPass R u) (x : Fin k → ℂ) (b : PLetter L.period) :
    R.PointPasses (coordPt u x) (R.G (stateLetterCross P words (some CompiledLetter.even) b)) := by
  unfold GeneratedReading.PointPasses
  rw [coordPt_apply, sum_whiskerRight, Preadditive.sum_comp, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.comp_smul]
  exact congrArg (x n • ·) (hpass b n)

/-- The tensor point of two points with coordinates. -/
theorem tensorPoint_coordPt (x y : Fin k → ℂ) :
    R.tensorPoint (coordPt u x) (coordPt u y) =
      ∑ p : Fin k × Fin k, (x p.1 * y p.2) • R.tensorPoint (u p.1) (u p.2) := by
  unfold GeneratedReading.tensorPoint
  rw [tensorPt_coordPt, coordPt₂_apply, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun p _ => Linear.smul_comp _ _ _ _ _ _

/-- **The read product pairs points with coordinates by the coordinate product**: `⟨w, M (x ⊗ y)⟩`. -/
theorem coordPt_mul_coord {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) (x y w : Fin k → ℂ) :
    R.tensorPoint (coordPt u x) (coordPt u y) ≫ R.G (stateMulA P words) ≫ d.adjoint (coordPt u w) =
      (star w ⬝ᵥ (Mp *ᵥ vecTensor x y)) • 𝟙 _ := by
  have e : ∀ p : Fin k × Fin k, R.tensorPoint (u p.1) (u p.2) ≫ R.G (stateMulA P words) ≫ d.adjoint (coordPt u w) =
      (∑ n, star (w n) * Mp n p) • 𝟙 _ := fun p => by
    rw [coordPt_apply, map_sum, Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smulₛₗ, Linear.comp_smul, Linear.comp_smul, hmul p.1 p.2 n, smul_smul, starRingEnd_apply]
  rw [tensorPoint_coordPt, Preadditive.sum_comp]
  simp only [Linear.smul_comp, e, smul_smul]
  rw [← Finset.sum_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [dotProduct, Matrix.mulVec, vecTensor, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => by ring

/-- **The read unit pairs points with coordinates by the unit coordinates**: `⟨w, e⟩`. -/
theorem coordPt_unit_coord {ev : Fin k → ℂ} (hunit : UnitCoords R u ev) (w : Fin k → ℂ) :
    R.e₀.inv ≫ R.G (stateUnitA P words) ≫ d.adjoint (coordPt u w) = (star w ⬝ᵥ ev) • 𝟙 _ := by
  rw [coordPt_apply, map_sum, Preadditive.comp_sum, Preadditive.comp_sum, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smulₛₗ, Linear.comp_smul, Linear.comp_smul, hunit n, smul_smul, starRingEnd_apply, Pi.star_apply]

/-- **A point of the tensor square followed by the tensor square of the projection onto orthonormal points** is the
sum of its pairings with their tensor points. -/
theorem comp_tensorProj {r : ℕ} (z : Fin r → (𝟙_ Q ⟶ R.w αA)) (p : 𝟙_ Q ⟶ R.w (.tensor αA αA)) :
    p ≫ (R.e αA αA).hom ≫ (pointsProj d z ⊗ₘ pointsProj d z) ≫ (R.e αA αA).inv =
      ∑ q : Fin r × Fin r, (p ≫ d.adjoint (R.tensorPoint (z q.1) (z q.2))) ≫ R.tensorPoint (z q.1) (z q.2) := by
  rw [pointsProj_tensor, Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [GeneratedReading.tensorPoint, d.adjoint_comp, GeneratedReading.adjoint_e_inv]
  simp only [Category.assoc]

/-- **The read crossing of the strand with itself exchanges the factors of the tensor points** when the points pass
the crossings literally. -/
theorem crossFlips_of_pass (hpass : PointsPass R u) : CrossFlips R u :=
  fun a b => GeneratedReading.tensorPoint_pass (hpass (some CompiledLetter.even) a) (u b)

variable (horth : PointsOrth R u) {c : ℂ} (hpin : PinScales R u c) (hc : star c = c)
  {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp) {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hcross : CrossFlips R u) (hC : (cupCoord Mp ev)ᴴ * cupCoord Mp ev = 1)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks) {Dk : ℕ}
  (hk : ∀ l, Zb.k l = Dk) (hscale : pzScale P * c ^ 20 = sN * star sN)

include horth hpin hc hmul hunit hcross hC hk hscale in
/-- **The adjoint product followed by the tensor square of the centre projection on a normalized block point** is
`D^(-1/2) s̄⁻¹` times the tensor square of the point Lemma 17.19. -/
theorem centrePt_coproduct (hsN : sN ≠ 0) (hD : Dk ≠ 0) (i : Fin Zb.r) :
    centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
        (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv =
      ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹) •
        R.tensorPoint (centrePt u (Zb.z i) Dk) (centrePt u (Zb.z i) Dk) := by
  have hPZ : R.G (statePZ P words) = pointsProj d (fun l => centrePt u (Zb.z l) Dk) :=
    (statePZ_eq_centreSum horth hpin hc hmul hunit hcross hC laws hn Zb hk hscale).symm
  have hs : ∀ q : Fin Zb.r × Fin Zb.r, centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateMulA P words)) ≫
      d.adjoint (R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk)) ≫
        R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk) =
      (if q = (i, i) then (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (star sN)⁻¹ else 0) •
        R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk) := by
    intro q
    have h1 : (centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateMulA P words))) ≫
        d.adjoint (R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk)) =
        d.adjoint (R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk) ≫
          R.G (stateMulA P words) ≫ d.adjoint (centrePt u (Zb.z i) Dk)) := by
      rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    have h2 : R.tensorPoint (centrePt u (Zb.z q.1) Dk) (centrePt u (Zb.z q.2) Dk) ≫
        R.G (stateMulA P words) ≫ d.adjoint (centrePt u (Zb.z i) Dk) =
        (if q = (i, i) then (((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * sN⁻¹ else 0) • 𝟙 _ := by
      have h := coordPt_mul_coord hmul ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z q.1)
        ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z q.2) ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z i)
      have hsc := centreBlock_mul_pair (coordAlgebra_special laws hn) Zb hk (Mp := Mp) rfl hsN hD i q.1 q.2
      rw [Prod.mk.eta] at hsc
      exact h.trans (congrArg (· • 𝟙 _) hsc)
    rw [← Category.assoc, ← Category.assoc, h1, h2, map_smulₛₗ, d.adjoint_id, Linear.smul_comp, Category.id_comp]
    refine congrArg (· • _) ?_
    split_ifs
    · rw [starRingEnd_apply, star_mul', star_sqrt_inv, star_inv₀]
    · rw [map_zero]
  rw [hPZ, ← Category.assoc, comp_tensorProj]
  simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun q _ => hs q, Finset.sum_eq_single (i, i)
    (fun q _ hq => by rw [ite_eq_right hq, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]

include hunit hk in
/-- **The adjoint unit on a normalized block point** is `s̄ D^(1/2)` times the vacuum. -/
theorem centrePt_counit (hsN : sN ≠ 0) (i : Fin Zb.r) :
    centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateUnitA P words)) =
      (star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) • R.e₀.inv := by
  have h1 := (coordPt_unit_coord hunit ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z i)).trans
    (congrArg (· • 𝟙 _) (centreBlock_unit_pair (coordAlgebra_special laws hn) Zb hk (ev := ev) rfl hsN i))
  have h2 := congrArg d.adjoint h1
  simp only [d.adjoint_comp, d.adjoint_adjoint, R.adjoint_e₀_inv, map_smulₛₗ, d.adjoint_id, Category.assoc] at h2
  have hstar : starRingEnd ℂ (sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ))) =
      star sN * ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) * (Dk : ℂ)) := by
    rw [starRingEnd_apply, star_mul', star_mul', star_sqrt_inv, star_natCast]
  rw [hstar] at h2
  calc centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateUnitA P words))
      = (centrePt u (Zb.z i) Dk ≫ d.adjoint (R.G (stateUnitA P words)) ≫ R.e₀.hom) ≫ R.e₀.inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [show centrePt u (Zb.z i) Dk = coordPt u ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • Zb.z i) from rfl, h2,
          Linear.smul_comp, Category.id_comp]

/-- **The normalized block points pass the crossings literally.** -/
theorem centrePt_passes (hpass : PointsPass R u) (b : PLetter L.period) (i : Fin Zb.r) :
    R.PointPasses (centrePt u (Zb.z i) Dk) (R.G (stateLetterCross P words (some CompiledLetter.even) b)) :=
  coordPt_passes hpass _ b

end CentreOps

end SymPlGH.Evaluation.Ordinary.Palette
