module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicGadget12Factor
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicExceptionalFactors
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicExceptionalSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicZeroProductNormalization
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterFromLeftFactor
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13PaidFamily
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeRightActionRestricted

/-!
# Paid cubic interpolation for the nonreal invariants

The spectral cases choose one literal unary gadget from Figure 3.4.
All six symmetric cores use one paid right-action compiler. Gadget 13
uses its directly certified boundary and the same finisher.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement
open KowalczykQuartic (doubledWeight)
open scoped Matrix

noncomputable section

private theorem generator_map {K : Type} [Field K] (embed : K →+* ℂ) (a b : K) :
    (guoWilliamsGenerator a b).map embed = guoWilliamsGenerator (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

private theorem doubledWeight_map {K : Type} [Field K] (embed : K →+* ℂ) (a b : K) :
    (doubledWeight a b).map embed = doubledWeight (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubledWeight, guoWilliamsGenerator]

private theorem diagonal7_map {K : Type} [Field K] (embed : K →+* ℂ) (a b : K) :
    (diagonal7 a b).map embed = diagonal7 (embed a) (embed b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal7, guoWilliamsDiagonal]

private theorem doubledWeight_symm {K : Type} [Field K] (a b : K) : (doubledWeight a b).IsSymm := by
  ext i j
  exact congrArg (fun z : K => z ^ 2) (generator_symm a b j i)

private theorem diagonal7_symm {K : Type} [Field K] (a b : K) : (diagonal7 a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal7, guoWilliamsDiagonal]

private theorem m10_model (a b : ℂ) :
    guoWilliamsGenerator a b * doubledWeight a b = kowalczykDegreeThreeM12 a b := by
  have doubled : doubledWeight a b = !![a ^ 2, 1; 1, b ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubledWeight, guoWilliamsGenerator]
  rw [doubled]
  rfl

private theorem m11_model (a b : ℂ) :
    guoWilliamsGenerator a b * diagonal7 a b = kowalczykDegreeThreeM21 a b := by
  have diagonal : diagonal7 a b = Matrix.diagonal ![a ^ 2 + b,b ^ 2 + a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal7, guoWilliamsDiagonal, add_comm]
  rw [diagonal]
  rfl

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWCubicNonrealInterpolation.embed := presentationComplexEmbedding P
open BooleanCSPCaiFuGWCubicNonrealInterpolation
private abbrev leftFactor := PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true)

private def factorQuery (params : HardParameters a b) (factor : leftFactor P a b)
    (B : Matrix (Fin 2) (Fin 2) P.K) (C : Matrix (Fin 2) (Fin 2) ℂ)
    (symmetric : B.IsSymm) (value : ∀ i j, factor.sourceValue ![i,j] = B i j)
    (circles : factor.gadget.shape.circles = 0)
    (labels : factor.UsesLabels (fun label => label.1 = false → label.2 = 3))
    (mapB : B.map (embed P) = C)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      (guoWilliamsGenerator (embed P a) (embed P b) * C)) :
    GuoWilliamsDegreeThreeDiagonalInterpolation P a b := by
  let chosen := guoWilliamsChosenFactorTransfer a b factor
  have map : (embed P).mapMatrix (guoWilliamsGenerator a b * B) =
      guoWilliamsGenerator (embed P a) (embed P b) * C := by
    change (guoWilliamsGenerator a b * B).map (embed P) = _
    rw [Matrix.map_mul, generator_map, mapB]
  refine guoWilliamsF1M2ThreePaidRightActionRestricted P a b chosen B symmetric ?_ ?_ ?_
    params.nonzeroProduct params.nonRankOne params.differentPowers (map.symm ▸ spectral)
  · intro i x y
    simpa only [guoWilliamsStarterFactorBoundary, List.length_replicate] using
      guoWilliamsStarterFactorBoundary_value P a b factor B symmetric value (List.replicate i ()) x y
  · intro i
    exact guoWilliamsStarterFactorBoundary_circles_of_transfer P a b factor
      ((guoWilliamsChosenFactorTransfer_circles a b factor).trans circles) (List.replicate i ())
  · exact chosenWidthOneFactorTransfer_usesLabels _ _ _
      (guoWilliamsF2GeneratorBoundary_usesLabels a b (by simp)) labels

private def tenthQuery (params : HardParameters a b)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeThreeM12 (embed P a) (embed P b))) :
    GuoWilliamsDegreeThreeDiagonalInterpolation P a b :=
  factorQuery P a b params (doubledLeft a b) (doubledWeight a b)
    (doubledWeight (embed P a) (embed P b))
    (doubledWeight_symm a b) (doubledLeft_value a b) (doubledLeft_circles a b)
    (doubledLeft_usesLabels a b (by simp) (by simp)) (doubledWeight_map (embed P) a b)
    ((m10_model (embed P a) (embed P b)).symm ▸ spectral)

private def eleventhQuery (params : HardParameters a b)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeThreeM21 (embed P a) (embed P b))) :
    GuoWilliamsDegreeThreeDiagonalInterpolation P a b :=
  factorQuery P a b params (diagonalLoop a b) (diagonal7 a b)
    (diagonal7 (embed P a) (embed P b))
    (diagonal7_symm a b) (diagonalLoop_value a b) (diagonalLoop_circles a b)
    (diagonalLoop_usesLabels a b (by simp) (by simp)) (diagonal7_map (embed P) a b)
    ((m11_model (embed P a) (embed P b)).symm ▸ spectral)

private theorem negativeOneY_points (A B : ℂ) (product : A * B = -1) (different : A ^ 3 ≠ B ^ 3) :
    A ^ 3 + B ^ 3 ≠ 2 * Complex.I ∧ A ^ 3 + B ^ 3 ≠ -(2 * Complex.I) := by
  have cubeProduct : A ^ 3 * B ^ 3 = -1 := by rw [← mul_pow, product]; norm_num
  have equation : (A ^ 3 + B ^ 3) ^ 2 + 4 = (A ^ 3 - B ^ 3) ^ 2 := by
    linear_combination 4 * cubeProduct
  have nonzero : (A ^ 3 + B ^ 3) ^ 2 + 4 ≠ 0 := equation.symm ▸ pow_ne_zero 2 (sub_ne_zero.mpr different)
  constructor <;> intro equality <;> apply nonzero <;> rw [equality] <;>
    simp [mul_pow, Complex.I_sq] <;> norm_num

/-- Nonreal cubic parameters select a paid original-palette family
whose actual interpolation queries retain the EQ₃ promise. -/
theorem exists_nonrealPaidDiagonals (params : HardParameters a b)
    (nonreal : ((embed P a) * (embed P b)).im ≠ 0 ∨
      ((embed P a) ^ 3 + (embed P b) ^ 3).im ≠ 0) :
    Nonempty (GuoWilliamsDegreeThreeDiagonalInterpolation P a b) := by
  let A := embed P a
  let B := embed P b
  let X := A * B
  let Y := A ^ 3 + B ^ 3
  have notOne : X ≠ 1 := by
    intro eq
    exact params.nonRankOne ((embed P).injective (by simpa only [map_mul, map_one] using eq))
  have different : A ^ 3 ≠ B ^ 3 := by
    intro eq
    exact params.differentPowers ((embed P).injective (by simpa only [map_pow] using eq))
  let m13 := guoWilliamsF1M2ThreeM13Restricted P a b params.nonzeroProduct params.nonRankOne params.differentPowers
  by_cases neg : X = -1
  · have Ynonreal : Y.im ≠ 0 := nonreal.resolve_left (by change ¬ X.im ≠ 0; simp [neg])
    have points := negativeOneY_points A B neg different
    rcases kowalczykDegreeThree_negativeOne_some_unequalNorm A B neg Ynonreal points.1 points.2 with m11 | s13
    · exact ⟨eleventhQuery P a b params m11⟩
    · exact ⟨m13 s13⟩
  by_cases middle : X ^ 2 + X + Y = 0
  · exact ⟨factorQuery P a b params (factor12 a b) (core12 a b) (core12 A B)
      (core12_symm a b) (factor12_value a b) (factor12_circles a b)
      (factor12_usesLabels a b (by simp) (by simp)) (core12_map (embed P) a b)
      (m12_spectrum_of_middle A B middle nonreal)⟩
  by_cases repeated : repeatedRootEquation X Y = 0
  · by_cases factors : det13Factor X Y = 0 ∨ det14Factor X Y = 0
    · rcases m15_or_m16_spectrum A B middle repeated factors nonreal with s15 | s16
      · exact ⟨factorQuery P a b params (factor15 P a b) (core15 a b) (core15 A B)
          (core15_symm a b) (factor15_value P a b) (factor15_circles P a b)
          (factor15_usesLabels P a b (by simp) (by simp)) (core15_map (embed P) a b) s15⟩
      · exact ⟨factorQuery P a b params (factor16 a b) (core16 a b) (core16 A B)
          (core16_symm a b) (factor16_value a b) (factor16_circles a b)
          (factor16_usesLabels a b (by simp) (by simp)) (core16_map (embed P) a b) s16⟩
    · rcases m13_or_m14_spectrum A B notOne repeated (fun h => factors (Or.inl h))
        (fun h => factors (Or.inr h)) nonreal with s13 | s14
      · exact ⟨m13 s13⟩
      · exact ⟨factorQuery P a b params (factor14 P a b) (core14 a b) (core14 A B)
          (core14_symm a b) (factor14_value P a b) (factor14_circles P a b)
          (factor14_usesLabels P a b (by simp) (by simp)) (core14_map (embed P) a b) s14⟩
  have middle' : X ^ 2 + X + A ^ 3 + B ^ 3 ≠ 0 := by simpa only [Y, add_assoc] using middle
  rcases kowalczykDegreeThree_shiftedPair_some_unequalNorm A B notOne neg middle' repeated nonreal with s10 | s11
  · exact ⟨tenthQuery P a b params s10⟩
  · exact ⟨eleventhQuery P a b params s11⟩

end

end SymPlGH.Bridge.KowalczykCubic
