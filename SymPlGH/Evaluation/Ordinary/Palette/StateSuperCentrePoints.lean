module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentrePoints
public import SymPlGH.Evaluation.Symmetric.SuperCentreSum

/-!
# The coproduct and the counit of the normalized graded block points

Lemma 17.19 (the centre code `P_Z` and its points), Lemma 17.16. Let a reading of the palette carry
orthonormal even points `u_n` whose product and unit coordinates are
the even coordinates of a special finite `*`-superalgebra `A` (numbered by `e : Fin m ⊕ Fin m' ≃ Fin N`, up to the
scale `s`), and let `z_l = D^(-1/2) Σ_n z_l(e n) u_n` be the normalized points of the graded blocks, all of dimension
`D`. The graded blocks have no odd coordinates, so the even coordinate pairings of their units are the pairings in
`A` (`evenPairing_mul`, `evenPairing_unit`).

* The adjoint product followed by the tensor square of the centre projection sends `z_i` to `D^(-1/2) s̄⁻¹ z_i ⊗ z_i`
  when the centre projection is the sum of the projections onto the `z_l` (`superCentrePt_coproduct`).
* The adjoint unit sends `z_i` to `s̄ D^(1/2)` times the vacuum (`superCentrePt_counit`).
* An endomorphism supported on the even and odd points, killing the odd points and acting on the even points by the
  separability operator with scale one, is the sum of the projections onto the `z_l` (`eq_pointsProj_superCentre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

universe u v

/-! ## Even coordinate pairings -/

section Scalars

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra} {m m' : ℕ} (e : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ}

/-- **The product pairing on the even coordinates** of vectors without odd coordinates is the pairing of `s⁻¹ m`,
when `s M = m` on the even coordinates. -/
theorem evenPairing_mul {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ}
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0)
    (x y w : Fin A.N → ℂ) (hx : ∀ j, x (e (.inr j)) = 0) (hy : ∀ j, y (e (.inr j)) = 0)
    (hw : ∀ j, w (e (.inr j)) = 0) :
    star (fun n => w (e (.inl n))) ⬝ᵥ (Mp *ᵥ vecTensor (fun n => x (e (.inl n))) (fun n => y (e (.inl n)))) =
      star w ⬝ᵥ ((s⁻¹ • A.m) *ᵥ vecTensor x y) := by
  have hM : ∀ n a b, Mp n (a, b) = s⁻¹ * A.m (e (.inl n)) (e (.inl a), e (.inl b)) := fun n a b => by
    rw [← hMp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  simp only [dotProduct, mulVec, vecTensor, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hw, star_zero, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hx, MulZeroClass.mul_zero, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hy, MulZeroClass.mul_zero, Finset.sum_const_zero, add_zero, hM]

/-- **The unit pairing on the even coordinates** of a vector without odd coordinates is the pairing of `s u`, when
`s⁻¹ e = u` on the even coordinates. -/
theorem evenPairing_unit {ev : Fin m → ℂ} (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n))) (hs : s ≠ 0)
    (w : Fin A.N → ℂ) (hw : ∀ j, w (e (.inr j)) = 0) :
    star (fun n => w (e (.inl n))) ⬝ᵥ ev = star w ⬝ᵥ (s • A.u) := by
  have he : ∀ n, ev n = s * A.u (e (.inl n)) := fun n => by
    rw [← hev, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hw, star_zero, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero, he]

end Scalars

/-! ## The coproduct and the counit -/

section CentreOps

open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} {instC : Category.{v} Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {A : FinSuperStarAlgebra} (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {D : ℕ} (hk : ∀ l, Zb.k l = D) {s : ℂ}

/-- The even coordinates of the unit of a graded block. -/
abbrev evenBlockCoord (l : Fin Zb.r) : Fin m → ℂ := fun n => Zb.z l (e (.inl n))

include hsp hodd hk in
/-- **The product coordinates against normalized graded block units** are `D^(-1/2) s⁻¹` on three equal blocks and
zero otherwise. -/
theorem superCentreBlock_mul_pair {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ}
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0) (hD : D ≠ 0)
    (i a b : Fin Zb.r) :
    star ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e i) ⬝ᵥ
        (Mp *ᵥ vecTensor ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e a)
          ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e b)) =
      if (a, b) = (i, i) then (((Real.sqrt D : ℝ) : ℂ)⁻¹) * s⁻¹ else 0 := by
  have h := evenPairing_mul e hMp hs ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • Zb.z a) ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • Zb.z b)
    ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • Zb.z i) (fun j => by simp [hodd]) (fun j => by simp [hodd])
    (fun j => by simp [hodd])
  have hm : A.m = s • (s⁻¹ • A.m) := by rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  exact h.trans (centreBlock_mul_pair hsp Zb hk hm hs hD i a b)

include hsp hodd hk in
/-- **The unit coordinates against a normalized graded block unit** are `s D^(1/2)`, written `s (D^(-1/2) D)`. -/
theorem superCentreBlock_unit_pair {ev : Fin m → ℂ} (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n))) (hs : s ≠ 0)
    (i : Fin Zb.r) :
    star ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e i) ⬝ᵥ ev =
      s * ((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (D : ℂ)) := by
  have h := evenPairing_unit e hev hs ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • Zb.z i) (fun j => by simp [hodd])
  have hu : A.u = s⁻¹ • (s • A.u) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  exact h.trans (centreBlock_unit_pair hsp Zb hk hu hs i)

include hsp hodd hk in
/-- **The adjoint product followed by the tensor square of the centre projection on a normalized graded block point**
is `D^(-1/2) s̄⁻¹` times the tensor square of the point Lemma 17.19, when the centre projection is the sum of the
projections onto the normalized graded block points. -/
theorem superCentrePt_coproduct {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp)
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0) (hD : D ≠ 0)
    (hPZ : R.G (statePZ P words) = pointsProj d (fun l => centrePt U (evenBlockCoord Zb e l) D)) (i : Fin Zb.r) :
    centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateMulA P words)) ≫ (R.e αA αA).hom ≫
        (R.G (statePZ P words) ⊗ₘ R.G (statePZ P words)) ≫ (R.e αA αA).inv =
      ((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (star s)⁻¹) •
        R.tensorPoint (centrePt U (evenBlockCoord Zb e i) D) (centrePt U (evenBlockCoord Zb e i) D) := by
  have hs' : ∀ q : Fin Zb.r × Fin Zb.r, centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateMulA P words)) ≫
      d.adjoint (R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D)) ≫
        R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D) =
      (if q = (i, i) then (((Real.sqrt D : ℝ) : ℂ)⁻¹) * (star s)⁻¹ else 0) •
        R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D) := by
    intro q
    have h1 : (centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateMulA P words))) ≫
        d.adjoint (R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D)) =
        d.adjoint (R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D) ≫
          R.G (stateMulA P words) ≫ d.adjoint (centrePt U (evenBlockCoord Zb e i) D)) := by
      rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    have h2 : R.tensorPoint (centrePt U (evenBlockCoord Zb e q.1) D) (centrePt U (evenBlockCoord Zb e q.2) D) ≫
        R.G (stateMulA P words) ≫ d.adjoint (centrePt U (evenBlockCoord Zb e i) D) =
        (if q = (i, i) then (((Real.sqrt D : ℝ) : ℂ)⁻¹) * s⁻¹ else 0) • 𝟙 _ := by
      have h := coordPt_mul_coord hmul ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e q.1)
        ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e q.2) ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e i)
      have hsc := superCentreBlock_mul_pair hsp Zb e hodd hk hMp hs hD i q.1 q.2
      rw [Prod.mk.eta] at hsc
      exact h.trans (congrArg (· • 𝟙 _) hsc)
    rw [← Category.assoc, ← Category.assoc, h1, h2, map_smulₛₗ, d.adjoint_id, Linear.smul_comp, Category.id_comp]
    congr 1
    split_ifs
    · rw [starRingEnd_apply, star_mul', star_sqrt_inv, star_inv₀]
    · rw [map_zero]
  rw [hPZ, ← Category.assoc, comp_tensorProj]
  simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun q _ => hs' q, Finset.sum_eq_single (i, i)
    (fun q _ hq => by rw [ite_eq_right hq, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]


include hsp hodd hk in
/-- **The adjoint unit on a normalized graded block point** is `s̄ D^(1/2)` times the vacuum. -/
theorem superCentrePt_counit {ev : Fin m → ℂ} (hunit : UnitCoords R U ev)
    (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n))) (hs : s ≠ 0) (i : Fin Zb.r) :
    centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateUnitA P words)) =
      (star s * ((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (D : ℂ))) • R.e₀.inv := by
  have h1 := (coordPt_unit_coord hunit ((((Real.sqrt D : ℝ) : ℂ)⁻¹) • evenBlockCoord Zb e i)).trans
    (congrArg (· • 𝟙 _) (superCentreBlock_unit_pair hsp Zb e hodd hk hev hs i))
  have h2 := congrArg d.adjoint h1
  simp only [d.adjoint_comp, d.adjoint_adjoint, R.adjoint_e₀_inv, map_smulₛₗ, d.adjoint_id, Category.assoc] at h2
  have hstar : starRingEnd ℂ (s * ((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (D : ℂ))) =
      star s * ((((Real.sqrt D : ℝ) : ℂ)⁻¹) * (D : ℂ)) := by
    rw [starRingEnd_apply, star_mul', star_mul', star_sqrt_inv, star_natCast]
  rw [hstar] at h2
  simp only [RingHom.id_apply, starRingEnd_self_apply] at h2
  calc centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateUnitA P words))
      = (centrePt U (evenBlockCoord Zb e i) D ≫ d.adjoint (R.G (stateUnitA P words)) ≫ R.e₀.hom) ≫ R.e₀.inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by
        rw [show centrePt U (evenBlockCoord Zb e i) D =
          (((Real.sqrt D : ℝ) : ℂ)⁻¹) • coordPt U (evenBlockCoord Zb e i) from map_smul _ _ _, h2,
          Linear.smul_comp, Category.id_comp]

end CentreOps

/-! ## The centre projection over the graded blocks -/

section Producer

open SymPlGH.Algebra.SuperStar

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q} {V f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ V)} {W : Fin m' → (f ⟶ V)}

/-- **An endomorphism supported on the even and odd points, killing the odd points and acting on the even points by
the separability operator with scale `κ = 1`, is the projection onto the normalized graded block
points** (Lemma 17.19), at blocks of one dimension `D`. -/
theorem eq_pointsProj_superCentre {Z : V ⟶ V} (hsupp : superProj d U W ≫ Z = Z) {A : FinSuperStarAlgebra}
    (hsp : A.m * A.mᴴ = 1) (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N) {κ : ℂ}
    (hU : ∀ i, U i ≫ Z = coordPt U (fun n => κ * (A.sep *ᵥ Pi.single (e (.inl i)) 1) (e (.inl n))))
    (hW : ∀ j, W j ≫ Z = 0) {D : ℕ} (hk : ∀ l, Zb.k l = D) (hκ : κ = 1) :
    Z = pointsProj d (fun l => centrePt U (fun n => Zb.z l (e (.inl n))) D) := by
  rw [eq_superCentreSum d hsupp hsp Zb e κ hU hW hk, hκ, one_smul, pointsProj]

end Producer

end SymPlGH.Evaluation.Ordinary.Palette
