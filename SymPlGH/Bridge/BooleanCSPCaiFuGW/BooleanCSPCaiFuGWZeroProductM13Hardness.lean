module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2M1ActualInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWExceptionalIncidenceHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWKowalczykZeroProductSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourRegularHardness
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine

/-!
# The degree-four zero-product M₁₃ source

For `ab=0` and nonreal `a⁴+b⁴`, the physical right starter has
unequal-norm spectrum. Its literal labelled program and the paid F₂/M₁
finishers remove each marked diagonal. The zero-left/right Figure 4.2
cover gadgets then give encoded planar incidence hardness.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

variable (P : Presentation 2) (a b : P.K)

def zeroProductTransferChoice :
    ChosenActualFixedWidthOperator (guoWilliamsF2Palette a b) 1 where
  actual := guoWilliamsFourRecursiveTransfer a b
  certificate := (guoWilliamsFourRecursiveTransferBoundary a b).cert
  standard := (guoWilliamsFourRecursiveTransferBoundary a b).word

def zeroProductStarterBoundary (i : ℕ) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false) :=
  chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductTransferChoice P a b)
    (List.replicate i ())

def zeroProductSignatureBits (arity : ℕ) :
    BitEncoding (SymPlGH.Signature P.K 2 arity) :=
  canonicalSignatureEncoding (valueBitEncoding P) 2 arity

def zeroProductStarterProgram :
    Program (List Unit)
      (PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b) (fun _ : Fin 2 => false)) :=
  (chosenWidthOneRightStarterLabelledProgram (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductSignatureBits P)
    (zeroProductTransferChoice P a b)).certifyOutput
    (fun markers => ⟨chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) (zeroProductTransferChoice P a b)
      markers, rfl⟩)

theorem zeroProductStarterProgram_exact (i : ℕ) :
    (zeroProductStarterProgram P a b).run (List.replicate i ()) =
      PaletteLabelledOpenBoundary.ofBoundary (zeroProductStarterBoundary P a b i) :=
  Subtype.ext rfl

theorem zeroProductStarterBoundary_value (i : ℕ) (x y : Fin 2) :
    (zeroProductStarterBoundary P a b i).sourceValue ![x,y] =
      (((guoWilliamsGenerator a b * guoWilliamsFourRecursiveBMatrix a b) ^ i) *
        guoWilliamsGenerator a b) x y := by
  change (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductTransferChoice P a b)
    (List.replicate i ())).gadget.evaluate ![x,y] = _
  rw [chosenWidthOneRightStarterBoundary_gadget (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductSignatureBits P)]
  have actual := guoWilliamsFourRightStarterPowerProgram_value
    a b (zeroProductSignatureBits P) (List.replicate i ()) x y
  change ((actualWidthOneRightStarterPowerProgram (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductSignatureBits P)
    (zeroProductTransferChoice P a b).actual).run
      (List.replicate i ())).val.evaluate ![x,y] = _ at actual
  simpa only [List.length_replicate] using actual

theorem zeroProductStarterBoundary_circles (i : ℕ) :
    (zeroProductStarterBoundary P a b i).gadget.shape.circles = 0 := by
  unfold zeroProductStarterBoundary
  rw [chosenWidthOneRightStarterBoundary_gadget (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (zeroProductSignatureBits P)]
  exact guoWilliamsFourRightStarterPowerProgram_circles_zero
    a b (zeroProductSignatureBits P) (List.replicate i ())

theorem zeroProductStarterBoundary_usesLabels (i : ℕ)
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4)) (gen : allowed (true, 0)) :
    (zeroProductStarterBoundary P a b i).UsesLabels allowed :=
  chosenWidthOneRightStarterBoundary_usesLabels _ _ _ _
    (guoWilliamsF2GeneratorBoundary_usesLabels a b gen)
    (guoWilliamsFourRecursiveTransferBoundary_usesLabels P a b eqFour gen)

theorem originalY_ne_zero
    (hY : (kowalczykDegreeFourY (presentationComplexEmbedding P a)
      (presentationComplexEmbedding P b)).im ≠ 0) :
    a ^ 4 + b ^ 4 ≠ 0 := by
  intro zero
  have mapped : (presentationComplexEmbedding P a) ^ 4 +
      (presentationComplexEmbedding P b) ^ 4 = 0 := by
    simpa only [map_add, map_pow, map_zero] using
      congrArg (presentationComplexEmbedding P) zero
  exact hY (by simp [kowalczykDegreeFourY, mapped])

/-- Nonreal `a⁴+b⁴` supplies both the M₁₃ starter orbit and the
F₂/M₁ determinant in the original exact field. -/
def guoWilliamsZeroProductM13DiagonalInterpolation
    (hX : a * b = 0)
    (hY : (kowalczykDegreeFourY
      (presentationComplexEmbedding P a)
      (presentationComplexEmbedding P b)).im ≠ 0) :
    GuoWilliamsDegreeFourDiagonalInterpolation P a b := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have hXe : kowalczykDegreeFourX
      (presentationComplexEmbedding P a) (presentationComplexEmbedding P b) = 0 := by
    simpa [kowalczykDegreeFourX, ← map_mul] using
      congrArg (presentationComplexEmbedding P) hX
  have spectral := kowalczykDegreeFour_M13_unequalNorm_of_X_zero
    (presentationComplexEmbedding P a) (presentationComplexEmbedding P b) hXe hY
  obtain ⟨unit, noScalar⟩ :=
    guoWilliamsFourTransition_originalField P a b spectral
  have hYoriginal := originalY_ne_zero P a b hY
  have nonRankOne : a * b ≠ 1 := by
    rw [hX]
    exact zero_ne_one
  let family : GuoWilliamsPaidDiagonalInterpolationFamily P a b := fun left u v =>
    guoWilliamsF2M1FourZeroProductActualInterpolation P a b hX hYoriginal
    (zeroProductStarterProgram P a b) (zeroProductStarterBoundary P a b)
    (zeroProductStarterProgram_exact P a b)
    (zeroProductStarterBoundary_circles P a b)
    left u v
    (guoWilliamsGenerator a b) (guoWilliamsFourRecursiveBMatrix a b)
    (guoWilliamsGenerator_isSymm a b)
    (guoWilliamsFourRecursiveBMatrix_isSymm a b)
    (guoWilliamsGenerator_isUnit a b nonRankOne)
    unit noScalar (zeroProductStarterBoundary_value P a b)
  refine ⟨family, ?_⟩
  intro accept eqFour left u v
  dsimp only
  intro input host output member
  exact guoWilliamsThreeChoiceActualInterpolation_leftLabels P a b
    (guoWilliamsF2 4 a b) (guoWilliamsM1 4 a b)
    (guoWilliamsF2M1FourFinishedBoundary a b) (guoWilliamsF2M1FourFinisherProgram a b)
    (guoWilliamsF2M1FourFinisherProgram_exact a b)
    (guoWilliamsF2M1FourFinishedBoundary_circles a b) (guoWilliamsF2M1FourFinishedBoundary_value a b)
    (zeroProductStarterProgram P a b) (zeroProductStarterBoundary P a b)
    (zeroProductStarterProgram_exact P a b) (zeroProductStarterBoundary_circles P a b)
    left u v (guoWilliamsGenerator a b) (guoWilliamsFourRecursiveBMatrix a b)
    (guoWilliamsGenerator_isSymm a b) (guoWilliamsFourRecursiveBMatrix_isSymm a b)
    (guoWilliamsGenerator_isUnit a b nonRankOne) unit noScalar (zeroProductStarterBoundary_value P a b)
    (guoWilliamsF2M1_degreeFour_det_ne_zero a b hX hYoriginal)
    accept (fun label source uses =>
      guoWilliamsF2M1FourFinishedBoundary_usesLabels a b label source (fun _ => eqFour) (by simp) uses)
    (fun i => zeroProductStarterBoundary_usesLabels P a b i (fun _ => eqFour) (by simp)) host member

/-- The zero-product nonreal branch with the exact EQ₄ oracle promise. -/
theorem guoWilliamsZeroProductM13_fixedDegreeHard
    (hX : a * b = 0)
    (hY : (kowalczykDegreeFourY (presentationComplexEmbedding P a)
      (presentationComplexEmbedding P b)).im ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  have hYoriginal := originalY_ne_zero P a b hY
  rcases mul_eq_zero.mp hX with ha | hb
  · subst a
    have hb : b ≠ 0 := fun zero => hYoriginal (by simp [zero])
    exact guoWilliamsZeroLeftFour_fixedDegreeHard_of_diagonalInterpolation P b hb
      (guoWilliamsZeroProductM13DiagonalInterpolation P 0 b hX hY)
  · subst b
    have ha : a ≠ 0 := fun zero => hYoriginal (by simp [zero])
    exact guoWilliamsZeroRightFour_fixedDegreeHard_of_diagonalInterpolation P a ha
      (guoWilliamsZeroProductM13DiagonalInterpolation P a 0 hX hY)

/-- The complete nonreal quartic case on the fixed degree-four source,
including both product branches. -/
theorem guoWilliamsFourNonreal_fixedDegreeHard_of_product_ne_one
    (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (nonreal :
      (kowalczykDegreeFourX (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0 ∨
      (kowalczykDegreeFourY (presentationComplexEmbedding P a) (presentationComplexEmbedding P b)).im ≠ 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  by_cases zero : a * b = 0
  · have imagZero : (kowalczykDegreeFourX (presentationComplexEmbedding P a)
        (presentationComplexEmbedding P b)).im = 0 := by
      simp [kowalczykDegreeFourX, ← map_mul, zero]
    exact guoWilliamsZeroProductM13_fixedDegreeHard P a b zero
      (nonreal.resolve_left (fun nonzero => nonzero imagZero))
  · exact guoWilliamsFourNonreal_fixedDegreeHard P a b zero nonRankOne differentPowers nonreal

end

end SymPlGH.Bridge
