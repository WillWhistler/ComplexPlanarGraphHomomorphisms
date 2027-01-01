module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularM13Hardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourLoopFactors
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourLoopSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterFromLeftFactor
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourFixedDegreeHardness

@[expose] public section

attribute [local simp] Function.swap

/-!
# Kowalczyk's regular and nonreal degree-four starters

The spectrum theorems select one fixed two-by-two transfer from
the four regular factors and the product of the two loop factors.
The paid starter printer uses their literal planar realizations.
The finishers and diagonal elimination give hardness on the
complete planar incidence encoding.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

variable {K : Type} [Field K]

theorem diagonal_isSymm (u v : K) : (guoWilliamsDiagonal u v).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsDiagonal]

abbrev B22 (a b : K) := guoWilliamsDiagonal (a ^ 3 + b) (b ^ 3 + a)
abbrev B40 (a b : K) := guoWilliamsDiagonal (a ^ 3 + a * b ^ 2) (b ^ 3 + a ^ 2 * b)

private theorem map_generator (f : K →+* ℂ) (a b : K) :
    f.mapMatrix (guoWilliamsGenerator a b) = kowalczykDegreeFourBase (f a) (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, guoWilliamsGenerator, kowalczykDegreeFourBase]

private theorem map_diagonal (f : K →+* ℂ) (u v : K) :
    f.mapMatrix (guoWilliamsDiagonal u v) = Matrix.diagonal ![f u,f v] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, guoWilliamsDiagonal, Matrix.diagonal]

theorem transition22 (f : K →+* ℂ) (a b : K) :
    f.mapMatrix (guoWilliamsGenerator a b * B22 a b) = kowalczykDegreeFourM22 (f a) (f b) := by
  rw [map_mul, map_generator, B22, map_diagonal]
  simp [kowalczykDegreeFourM22]

theorem transition40 (f : K →+* ℂ) (a b : K) :
    f.mapMatrix (guoWilliamsGenerator a b * B40 a b) = kowalczykDegreeFourM40 (f a) (f b) := by
  rw [map_mul, map_generator, B40, map_diagonal]
  simp [kowalczykDegreeFourM40]

variable (P : Presentation 2) (a b : P.K)

abbrev eqFourLabels (label : Bool × ℕ) := label.1 = false → label.2 = 4

def interpolateFromActualFactors
    (start : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
    (factor : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true))
    (A B : Matrix (Fin 2) (Fin 2) P.K) (startSymm : A.IsSymm) (factorSymm : B.IsSymm)
    (startTable : ∀ x y, start.sourceValue ![x,y] = A x y)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y)
    (startFree : start.gadget.shape.circles = 0) (factorFree : factor.gadget.shape.circles = 0)
    (startLabels : start.UsesLabels eqFourLabels) (factorLabels : factor.UsesLabels eqFourLabels)
    (nonzeroProduct : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      ((presentationComplexEmbedding P).mapMatrix (A * B))) :
    GuoWilliamsDegreeFourDiagonalInterpolation P a b := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  let palette := guoWilliamsF2Palette a b
  let bits (arity : ℕ) := canonicalSignatureEncoding (valueBitEncoding P) 2 arity
  let transfer := chosenWidthOneFactorTransfer palette start factor
  let boundary (i : ℕ) := chosenWidthOneRightStarterBoundary palette start transfer (List.replicate i ())
  have transferFree : transfer.actual.val.shape.circles = 0 := by
    change (chosenWidthOneFactorTransfer palette start factor).actual.val.shape.circles = 0
    rw [chosenWidthOneFactorTransfer_circles, startFree, factorFree]
  have circles (i : ℕ) : (boundary i).gadget.shape.circles = 0 := by
    change (chosenWidthOneRightStarterBoundary palette start
      (chosenWidthOneFactorTransfer palette start factor) (List.replicate i ())).gadget.shape.circles = 0
    rw [chosenWidthOneFactorStarter_circles palette start factor bits,
      show (chosenWidthOneFactorTransfer palette start factor).actual.val.shape.circles = 0 from transferFree,
      startFree, Nat.mul_zero, Nat.add_zero]
  have tables (i : ℕ) (x y : Fin 2) : (boundary i).sourceValue ![x,y] = ((A * B) ^ i * A) x y := by
    simpa only [List.length_replicate] using chosenWidthOneFactorStarter_value palette start factor
      bits A B startSymm factorSymm startTable factorTable (List.replicate i ()) x y
  obtain ⟨transitionUnit, nonscalar⟩ := spectral.original_field (presentationComplexEmbedding P) (A * B)
  have startUnit : IsUnit A := by
    have detUnit := (Matrix.isUnit_iff_isUnit_det (A * B)).mp transitionUnit
    rw [Matrix.det_mul] at detUnit
    exact (Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul detUnit.ne_zero))
  let program := chosenWidthOneFactorStarterProgram palette start factor bits
  have printed (i : ℕ) :
      program.run (List.replicate i ()) = PaletteLabelledOpenBoundary.ofBoundary (boundary i) :=
    chosenWidthOneFactorStarterProgram_exact palette start factor bits (List.replicate i ())
  have literal (i : ℕ) : (boundary i).UsesLabels eqFourLabels :=
    chosenWidthOneRightStarterBoundary_usesLabels palette start transfer (List.replicate i ())
      startLabels (chosenWidthOneFactorTransfer_usesLabels palette start factor startLabels factorLabels)
  let normal := guoWilliamsF3DegreeFour_normal_det_ne_zero a b nonzeroProduct nonRankOne differentPowers
  refine ⟨guoWilliamsPaidDiagonalInterpolationFamilyOfF3M2 P a b
    program boundary printed circles A B startSymm factorSymm startUnit transitionUnit nonscalar tables normal, ?_⟩
  intro accept eqFour left u v
  dsimp only
  intro input host output member
  exact guoWilliamsF3M2ActualInterpolation_leftLabels P a b
    program boundary printed circles left u v A B startSymm factorSymm startUnit transitionUnit nonscalar
    tables normal accept eqFour (fun i vertex side => literal i vertex side ▸ eqFour) host member

def interpolateFromFactor
    (factor : PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => true))
    (B : Matrix (Fin 2) (Fin 2) P.K) (symmetric : B.IsSymm)
    (factorTable : ∀ x y, factor.sourceValue ![x,y] = B x y)
    (factorFree : factor.gadget.shape.circles = 0)
    (factorLabels : factor.UsesLabels eqFourLabels)
    (nonzeroProduct : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      ((presentationComplexEmbedding P).mapMatrix (guoWilliamsGenerator a b * B))) :
    GuoWilliamsDegreeFourDiagonalInterpolation P a b :=
  interpolateFromActualFactors P a b (guoWilliamsF2GeneratorBoundary a b) factor
    (guoWilliamsGenerator a b) B (guoWilliamsGenerator_isSymm a b) symmetric
    (fun x y => congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b) ![x,y])
    factorTable (PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _)
    factorFree (guoWilliamsF2GeneratorBoundary_usesLabels a b (by simp [eqFourLabels]))
    factorLabels nonzeroProduct nonRankOne differentPowers spectral

private theorem originalProduct
    (regular : KowalczykDegreeFourRegular (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)) :
    a * b ≠ 0 ∧ a * b ≠ 1 := by
  constructor
  · intro zero
    apply regular.x_ne_zero
    simp [kowalczykDegreeFourX, ← map_mul, zero]
  · intro one
    apply regular.x_ne_one
    simp [kowalczykDegreeFourX, ← map_mul, one]

abbrev loopStartMatrix :=
  guoWilliamsGenerator a b * B40 a b * guoWilliamsGenerator a b

theorem loopStartMatrix_isSymm : (loopStartMatrix P a b).IsSymm := by
  unfold Matrix.IsSymm loopStartMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_isSymm,
    guoWilliamsGenerator_isSymm, Matrix.mul_assoc]

theorem map_loop_transition :
    (presentationComplexEmbedding P).mapMatrix (loopStartMatrix P a b * B22 a b) =
      kowalczykDegreeFourLoopProduct (presentationComplexEmbedding P a)
        (presentationComplexEmbedding P b) := by
  unfold loopStartMatrix kowalczykDegreeFourLoopProduct
  rw [Matrix.mul_assoc (guoWilliamsGenerator a b * B40 a b), map_mul, transition40, transition22]

def loopStartBoundary :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  let generator := guoWilliamsF2GeneratorBoundary a b
  guoWilliamsPhysicalPrepend (guoWilliamsGeneratorPresentation P a b) generator generator
    (guoWilliamsFourM40Factor a b)

theorem loopStartBoundary_value (x y : Fin 2) :
    (loopStartBoundary P a b).sourceValue ![x,y] = loopStartMatrix P a b x y := by
  let generator := guoWilliamsF2GeneratorBoundary a b
  let diagonal := guoWilliamsFourM40Factor a b
  have hgen := congrFun (guoWilliamsF2GeneratorBoundary_sourceValue a b)
  have hdiag (p : Fin 2 → Fin 2) : diagonal.sourceValue p = B40 a b (p 0) (p 1) := by
    have bits : (![p 0, p 1] : Fin 2 → Fin 2) = p := by
      funext z
      fin_cases z <;> rfl
    rw [← bits]
    exact guoWilliamsFourM40Factor_value a b (p 0) (p 1)
  exact guoWilliamsPhysicalPrepend_value (guoWilliamsGeneratorPresentation P a b)
    generator generator diagonal (guoWilliamsGenerator a b) (guoWilliamsGenerator a b) (B40 a b)
    hgen hgen hdiag (fun i j => (guoWilliamsGenerator_isSymm a b).apply j i)
    (fun i j => (diagonal_isSymm _ _).apply j i) ![x,y]

theorem loopStartBoundary_circles :
    (loopStartBoundary P a b).gadget.shape.circles = 0 := by
  have genFree : (guoWilliamsF2GeneratorBoundary a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  exact (guoWilliamsPhysicalPrepend_circles (guoWilliamsGeneratorPresentation P a b)
    (guoWilliamsF2GeneratorBoundary a b) (guoWilliamsF2GeneratorBoundary a b)
    (guoWilliamsFourM40Factor a b)).trans
      (by rw [genFree, guoWilliamsFourM40Factor_circles])

theorem loopStartBoundary_usesLabels :
    (loopStartBoundary P a b).UsesLabels eqFourLabels := by
  have gen : (guoWilliamsF2GeneratorBoundary a b).UsesLabels eqFourLabels :=
    guoWilliamsF2GeneratorBoundary_usesLabels a b (by simp [eqFourLabels])
  exact guoWilliamsPhysicalPrepend_usesLabels (guoWilliamsGeneratorPresentation P a b)
    _ _ _ gen gen (guoWilliamsFourM40Factor_usesLabels a b (fun _ => rfl) (by simp [eqFourLabels]))

/-- The two loop transfers and their product give literal paid
diagonal interpolation for the nonreal case with nonzero product. -/
def guoWilliamsFourNonrealDiagonalInterpolation
    (nonzeroProduct : a * b ≠ 0) (nonRankOne : a * b ≠ 1)
    (differentPowers : a ^ 4 ≠ b ^ 4)
    (nonreal :
      (kowalczykDegreeFourX (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0 ∨
      (kowalczykDegreeFourY (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0) :
    GuoWilliamsDegreeFourDiagonalInterpolation P a b := by
  let f := presentationComplexEmbedding P
  have product : kowalczykDegreeFourX (f a) (f b) = f (a * b) := (map_mul f a b).symm
  have hx : kowalczykDegreeFourX (f a) (f b) ≠ 0 := by
    rw [product, ← map_zero f]
    exact fun h => nonzeroProduct (f.injective h)
  have hone : kowalczykDegreeFourX (f a) (f b) ≠ 1 := by
    rw [product, ← map_one f]
    exact fun h => nonRankOne (f.injective h)
  apply Classical.choice
  rcases kowalczykDegreeFour_some_loopSpectrum (f a) (f b) hx hone nonreal with
    spectral | spectral | spectral
  · exact ⟨interpolateFromFactor P a b (guoWilliamsFourM40Factor a b) (B40 a b)
      (diagonal_isSymm _ _) (guoWilliamsFourM40Factor_value a b)
      (guoWilliamsFourM40Factor_circles a b)
      (guoWilliamsFourM40Factor_usesLabels a b (fun _ => rfl) (by simp [eqFourLabels]))
      nonzeroProduct nonRankOne differentPowers
      (by rw [transition40]; exact spectral)⟩
  · exact ⟨interpolateFromFactor P a b (guoWilliamsFourM22Factor P a b) (B22 a b)
      (diagonal_isSymm _ _) (guoWilliamsFourM22Factor_value P a b)
      (guoWilliamsFourM22Factor_circles P a b)
      (guoWilliamsFourM22Factor_usesLabels P a b (fun _ => rfl) (by simp [eqFourLabels]))
      nonzeroProduct nonRankOne differentPowers
      (by rw [transition22]; exact spectral)⟩
  · exact ⟨interpolateFromActualFactors P a b (loopStartBoundary P a b) (guoWilliamsFourM22Factor P a b)
      (loopStartMatrix P a b) (B22 a b) (loopStartMatrix_isSymm P a b) (diagonal_isSymm _ _)
      (loopStartBoundary_value P a b) (guoWilliamsFourM22Factor_value P a b)
      (loopStartBoundary_circles P a b) (guoWilliamsFourM22Factor_circles P a b)
      (loopStartBoundary_usesLabels P a b)
      (guoWilliamsFourM22Factor_usesLabels P a b (fun _ => rfl) (by simp [eqFourLabels]))
      nonzeroProduct nonRankOne differentPowers (by rw [map_loop_transition]; exact spectral)⟩

/-- The nonreal spectrum with nonzero product gives hardness on
the promised fixed EQ₄ model. -/
theorem guoWilliamsFourNonreal_fixedDegreeHard
    (nonzeroProduct : a * b ≠ 0) (nonRankOne : a * b ≠ 1)
    (differentPowers : a ^ 4 ≠ b ^ 4)
    (nonreal :
      (kowalczykDegreeFourX (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0 ∨
      (kowalczykDegreeFourY (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  let interpolate := guoWilliamsFourNonrealDiagonalInterpolation P a b
    nonzeroProduct nonRankOne differentPowers nonreal
  by_cases product : a * b = -1
  · exact guoWilliamsNegativeOneFour_fixedDegreeHard_of_diagonalInterpolation P a b product interpolate
  · exact guoWilliamsRegularFour_fixedDegreeHard_of_diagonalInterpolation P a b
      (left_ne_zero_of_mul nonzeroProduct) (right_ne_zero_of_mul nonzeroProduct) nonRankOne product interpolate

end

end SymPlGH.Bridge
