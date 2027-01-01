module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreResolutions

/-!
# Block states and normalized block points of the strand

Lemma 17.16, Lemma 17.19 (the even graded-centre points `I` of `N`; for a point `i`, `L_i` and `R_i`
are the multiplications by its block unit), Lemma 17.19. The tags of `A` and the
controlled projectors at the cut use of the block states `ε_l` and the normalized block points `z_l` of the neutral
part only that the block states are points of the span of the neutral points, multiply as orthogonal idempotents,
add up to the read unit, are fixed by the two involutions of the strand, are central against the points of the span,
and are a fixed multiple `κ z_l` of the normalized block points (`CentreBlockData`). The block units of an ordinary
special coordinate algebra give such data (`CentreBlockData.ofBlocks`); so do the graded blocks of the super coordinate
algebra at a fermionic cut. The two centre resolutions follow (`CentreBlockData.lmulA_comp`, `sum_lmulA`,
`lmulA_adjoint` and the right-hand forms).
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

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {k : ℕ}
  (u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))

/-- **Block data of the neutral part**: block states `bs l` and normalized block points `zp l`, `l : Fin r`, such that
the block states are points of the span of the neutral points `u`, multiply as orthogonal idempotents, add up to the
read unit, are fixed by the two involutions of the strand, are central against the points of the span, and are
`κ` times the normalized block points. -/
structure CentreBlockData {r : ℕ}
    (bs zp : Fin r → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (κ : ℂ) : Prop where
  coord : ∀ l, ∃ x : Fin k → ℂ, bs l = coordPt u x
  mul : ∀ l l', prodStates P words R (bs l) (bs l') = if l = l' then bs l else 0
  sum : ∑ l, bs l = unitReadA P words R
  fixL : ∀ l, starState P words R (bs l) = bs l
  fixR : ∀ l, starStateR P words R (bs l) = bs l
  central : ∀ l (x : Fin k → ℂ), prodStates P words R (bs l) (coordPt u x) = prodStates P words R (coordPt u x) (bs l)
  smul : ∀ l, bs l = κ • zp l

variable {P words R u}

namespace CentreBlockData

variable {r : ℕ} {bs zp : Fin r → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))} {κ : ℂ}
  (Bd : CentreBlockData P words R u bs zp κ)
include Bd

/-- The left multiplications by the block states are orthogonal idempotents. -/
theorem lmulA_comp (l l' : Fin r) :
    lmulA P words R (bs l) ≫ lmulA P words R (bs l') = if l = l' then lmulA P words R (bs l) else 0 := by
  rw [Palette.lmulA_comp, Bd.mul]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    exact map_zero (lmulLinA P words R)

/-- The right multiplications by the block states are orthogonal idempotents. -/
theorem rmulA_comp (l l' : Fin r) :
    rmulA P words R (bs l) ≫ rmulA P words R (bs l') = if l = l' then rmulA P words R (bs l) else 0 := by
  rw [Palette.rmulA_comp, Bd.mul]
  split_ifs
  · rfl
  · exact map_zero (rmulLinA P words R)

/-- The left multiplications by the block states sum to the identity. -/
theorem sum_lmulA : ∑ l, lmulA P words R (bs l) = 𝟙 _ :=
  (map_sum (lmulLinA P words R) _ _).symm.trans ((congrArg (lmulLinA P words R) Bd.sum).trans
    (lmulA_unit P words R))

/-- The right multiplications by the block states sum to the identity. -/
theorem sum_rmulA : ∑ l, rmulA P words R (bs l) = 𝟙 _ :=
  (map_sum (rmulLinA P words R) _ _).symm.trans ((congrArg (rmulLinA P words R) Bd.sum).trans
    (rmulA_unit P words R))

/-- The left multiplications by the block states are self-adjoint. -/
theorem lmulA_adjoint (l : Fin r) : d.adjoint (lmulA P words R (bs l)) = lmulA P words R (bs l) := by
  rw [Palette.lmulA_adjoint, Bd.fixL]

/-- The right multiplications by the block states are self-adjoint. -/
theorem rmulA_adjoint (l : Fin r) : d.adjoint (rmulA P words R (bs l)) = rmulA P words R (bs l) := by
  rw [Palette.rmulA_adjoint, Bd.fixR]

end CentreBlockData

/-! ## The block units of an ordinary coordinate algebra -/

variable (horth : PointsOrth R u) {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ} (hmul : MulCoords R u Mp)
  {ev : Fin k → ℂ} (hunit : UnitCoords R u ev)
  (hNmul : (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R ≫ pointsProj d u =
    (pointsProj d u ⊗ₘ pointsProj d u) ≫ mulReadA P words R)
  (hNunit : unitReadA P words R ≫ pointsProj d u = unitReadA P words R)
  (hcomm : ∀ x : Fin k → ℂ,
    pointsProj d u ≫ lmulA P words R (coordPt u x) = lmulA P words R (coordPt u x) ≫ pointsProj d u ∧
      pointsProj d u ≫ rmulA P words R (coordPt u x) = rmulA P words R (coordPt u x) ≫ pointsProj d u)
  {sN : ℂ} (laws : SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1)
  (hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k) (Zb : (coordAlgebra laws hn).EvenBlocks)

/-- **The block states are the normalized block points scaled by `s √D`.** -/
theorem centreBlockState_smul_centrePt {Dk : ℕ} (hD : Dk ≠ 0) (i : Fin Zb.r) :
    centreBlockState u laws hn Zb i = (sN * ((Real.sqrt Dk : ℝ) : ℂ)) • centrePt u (Zb.z i) Dk := by
  have hs : ((Real.sqrt Dk : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero hD
  calc centreBlockState u laws hn Zb i = coordPt u (sN • centreBlockCoord laws hn Zb i) := rfl
    _ = coordPt u ((sN * ((Real.sqrt Dk : ℝ) : ℂ)) •
          ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • centreBlockCoord laws hn Zb i)) := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]
    _ = (sN * ((Real.sqrt Dk : ℝ) : ℂ)) • coordPt u ((((Real.sqrt Dk : ℝ) : ℂ)⁻¹) • centreBlockCoord laws hn Zb i) :=
        map_smul _ _ _
    _ = _ := rfl

include horth hmul hunit hNmul hNunit hcomm in
/-- **The block units of an ordinary special coordinate algebra give block data**: the block states
`Σ_n s z_l(n) u_n` and the normalized block points at blocks of one dimension `D`, with `κ = s √D`. -/
theorem CentreBlockData.ofBlocks (hsN : sN ≠ 0) {Dk : ℕ} (hD : Dk ≠ 0) :
    CentreBlockData P words R u (centreBlockState u laws hn Zb) (fun i => centrePt u (Zb.z i) Dk)
      (sN * ((Real.sqrt Dk : ℝ) : ℂ)) where
  coord l := ⟨_, rfl⟩
  mul := prodStates_blockState horth hmul hNmul laws hn Zb
  sum := sum_blockState horth hunit hNunit laws hn Zb hsN
  fixL := starState_blockState horth hmul hunit hNmul hNunit laws hn Zb hcomm hsN
  fixR := starStateR_blockState horth hmul hunit hNmul hNunit laws hn Zb hcomm hsN
  central l x := by
    unfold centreBlockState
    rw [prodStates_coordPt horth hmul hNmul, prodStates_coordPt horth hmul hNmul, vecTensor_smul_left,
      vecTensor_smul_right, Matrix.mulVec_smul, Matrix.mulVec_smul, centreBlockCoord_central laws hn Zb hsN l x]
  smul l := centreBlockState_smul_centrePt laws hn Zb hD l

end SymPlGH.Evaluation.Ordinary.Palette
