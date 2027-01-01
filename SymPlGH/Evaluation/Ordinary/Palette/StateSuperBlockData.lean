module

public import SymPlGH.Evaluation.Ordinary.Palette.CentreBlockData
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentrePoints

/-!
# Block data of the graded blocks at a fermionic cut

Lemmas 17.16 and 17.19 (the even graded-centre points `I` of `N`). Let the even points `u_n` of the
strand carry the product and unit
coordinates of the even coordinates of a special finite `*`-superalgebra `A` (up to the scale `s`), and let `z_l` be the
units of its graded blocks, all of dimension `D`. The graded blocks have no odd coordinates, so the coordinate product
of the even parts of two vectors without odd coordinates is the even part of their product in `A`
(`evenMul_restrict`). The block states `ε_l = Σ_n s z_l(n) u_n` and the normalized block points then form block data
(`CentreBlockData.ofSuperBlocks`), with `κ = s √D`, once the two involutions of the strand fix the block states.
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
open scoped Matrix

universe u v

section Coords

variable {A : FinSuperStarAlgebra} {m m' : ℕ} (e : Fin m ⊕ Fin m' ≃ Fin A.N) {s : ℂ}

/-- The extension of an even coordinate vector by zero on the odd coordinates. -/
def evenExt (x : Fin m → ℂ) : Fin A.N → ℂ := fun k => Sum.elim x 0 (e.symm k)

/-- The even extension takes the given value at even coordinates. -/
theorem evenExt_inl (x : Fin m → ℂ) (n : Fin m) : evenExt e x (e (.inl n)) = x n := by
  simp [evenExt]

/-- The even extension vanishes at odd coordinates. -/
theorem evenExt_inr (x : Fin m → ℂ) (j : Fin m') : evenExt e x (e (.inr j)) = 0 := by
  simp [evenExt]

/-- **The coordinate product of the even parts of two vectors without odd coordinates is the even part of their
product**, scaled by `s⁻¹`, when `s M = m` on the even coordinates. -/
theorem evenMul_restrict {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ}
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0)
    (x y : Fin A.N → ℂ) (hx : ∀ j, x (e (.inr j)) = 0) (hy : ∀ j, y (e (.inr j)) = 0) :
    Mp *ᵥ vecTensor (fun n => x (e (.inl n))) (fun n => y (e (.inl n))) =
      fun n => s⁻¹ * A.mul x y (e (.inl n)) := by
  funext n
  have h := evenPairing_mul e hMp hs x y (Pi.single (e (.inl n)) 1) hx hy (fun j => by simp)
  have hl : (star fun k => (Pi.single (e (.inl n)) (1 : ℂ) : Fin A.N → ℂ) (e (.inl k))) = Pi.single n 1 := by
    funext k
    simp [Pi.single_apply, e.injective.eq_iff]
  rw [hl, show (star (Pi.single (e (.inl n)) (1 : ℂ)) : Fin A.N → ℂ) = Pi.single (e (.inl n)) 1 by simp] at h
  simp only [single_dotProduct, one_mul] at h
  rw [h, FinSuperStarAlgebra.mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end Coords

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R U) {Mp : Matrix (Fin m) (Fin m × Fin m) ℂ} (hmul : MulCoords R U Mp)
  {ev : Fin m → ℂ} (hunit : UnitCoords R U ev)
  (hNmul : (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R ≫ pointsProj d U =
    (pointsProj d U ⊗ₘ pointsProj d U) ≫ mulReadA P words R)
  (hNunit : unitReadA P words R ≫ pointsProj d U = unitReadA P words R)
  {A : FinSuperStarAlgebra} (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {D : ℕ} {s : ℂ}

/-- **The block state of a graded block**: `Σ_n s z_l(n) u_n` over the even coordinates. -/
abbrev superBlockState (U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (s : ℂ) (l : Fin Zb.r) : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) :=
  coordPt U (fun n => s * Zb.z l (e (.inl n)))

include horth hmul hunit hNmul hNunit hodd in
/-- **The graded blocks give block data** Lemmas 17.16 and 17.19: the block states `Σ_n s z_l(n) u_n` and the
normalized block points at blocks of one dimension `D`, with `κ = s √D`, when the two involutions of the strand fix
the block states. -/
theorem CentreBlockData.ofSuperBlocks
    (hMp : ∀ n a b, s • Mp n (a, b) = A.m (e (.inl n)) (e (.inl a), e (.inl b))) (hs : s ≠ 0)
    (hev : ∀ n, s⁻¹ • ev n = A.u (e (.inl n))) (hD : D ≠ 0)
    (hfixL : ∀ l, starState P words R (superBlockState Zb e U s l) = superBlockState Zb e U s l)
    (hfixR : ∀ l, starStateR P words R (superBlockState Zb e U s l) = superBlockState Zb e U s l) :
    CentreBlockData P words R U (superBlockState Zb e U s) (fun l => centrePt U (evenBlockCoord Zb e l) D)
      (s * ((Real.sqrt D : ℝ) : ℂ)) where
  coord l := ⟨_, rfl⟩
  mul l l' := by
    rw [superBlockState, superBlockState, prodStates_coordPt horth hmul hNmul]
    have hz : ∀ j, (s • Zb.z l) (e (.inr j)) = 0 := fun j => by simp [hodd]
    have hz' : ∀ j, (s • Zb.z l') (e (.inr j)) = 0 := fun j => by simp [hodd]
    have h := evenMul_restrict e hMp hs (s • Zb.z l) (s • Zb.z l') hz hz'
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    have hm : A.mul (s • Zb.z l) (s • Zb.z l') = (s * s) • (if l = l' then Zb.z l else 0) := by
      rw [FinSuperStarAlgebra.mul, vecTensor_smul_left, vecTensor_smul_right, Matrix.mulVec_smul,
        Matrix.mulVec_smul, smul_smul, ← FinSuperStarAlgebra.mul, Zb.orth]
    rw [hm]
    split_ifs with hll
    · congr 1
      funext n
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Pi.smul_apply, Pi.zero_apply, smul_zero, MulZeroClass.mul_zero]
      exact map_zero _
  sum := by
    rw [unitReadA_eq_coordPt horth hunit hNunit, ← map_sum]
    congr 1
    funext n
    rw [Finset.sum_apply]
    show ∑ c, s * Zb.z c (e (.inl n)) = ev n
    rw [← Finset.mul_sum]
    have h1 : ∑ l, Zb.z l (e (.inl n)) = A.u (e (.inl n)) := by
      rw [← Finset.sum_apply, Zb.sum]
    rw [h1, ← hev n, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  fixL := hfixL
  fixR := hfixR
  central l x := by
    rw [superBlockState, prodStates_coordPt horth hmul hNmul, prodStates_coordPt horth hmul hNmul]
    have hz : ∀ j, (s • Zb.z l) (e (.inr j)) = 0 := fun j => by simp [hodd]
    have h1 := evenMul_restrict e hMp hs (s • Zb.z l) (evenExt e x) hz (evenExt_inr e x)
    have h2 := evenMul_restrict e hMp hs (evenExt e x) (s • Zb.z l) (evenExt_inr e x) hz
    simp only [Pi.smul_apply, smul_eq_mul, evenExt_inl] at h1 h2
    rw [h1, h2]
    congr 2
    funext n
    rw [FinSuperStarAlgebra.mul, FinSuperStarAlgebra.mul, vecTensor_smul_left, vecTensor_smul_right,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← FinSuperStarAlgebra.mul, ← FinSuperStarAlgebra.mul,
      (Zb.central l).2 (evenExt e x)]
  smul l := by
    rw [superBlockState, centrePt, ← map_smul]
    congr 1
    funext n
    have hsD : ((Real.sqrt D : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
      exact_mod_cast Nat.pos_of_ne_zero hD
    simp only [Pi.smul_apply, smul_eq_mul, evenBlockCoord]
    field_simp

end SymPlGH.Evaluation.Ordinary.Palette
