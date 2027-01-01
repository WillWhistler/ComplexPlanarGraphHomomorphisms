module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2ActualInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularThreeDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicFinisherLabels

/-!
# Degree-three label provenance for a paid right starter

The chosen width-one transfer and the F₁/M₂ finisher each use only
the original binary generator and EQ₃. This is retained at every
interpolation sample, including the samples selected adaptively.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

/-- The paid F₁/M₂ cubic interpolation preserves EQ₃ source labels
when its chosen transfer has literal EQ₃ label provenance. -/
def guoWilliamsF1M2ThreePaidRightActionRestricted
    (P : Presentation 2) (a b : P.K)
    (chosen : ChosenActualFixedWidthOperator (guoWilliamsF2Palette a b) 1)
    (B : Matrix (Fin 2) (Fin 2) P.K)
    (hBsymm : B.IsSymm)
    (hvalue : ∀ i x y,
      (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
        (guoWilliamsF2GeneratorBoundary a b) chosen
        (List.replicate i ())).sourceValue ![x,y] =
        (((guoWilliamsGenerator a b * B) ^ i) *
          guoWilliamsGenerator a b) x y)
    (hcircles : ∀ i,
      (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
        (guoWilliamsF2GeneratorBoundary a b) chosen
        (List.replicate i ())).gadget.shape.circles = 0)
    (hlabels : PaletteCodeUsesLabels
      (fun label => label.1 = false → label.2 = 3)
      chosen.certificate.labelledCode)
    (hX : a * b ≠ 0) (hXone : a * b ≠ 1)
    (hpower : a ^ 3 ≠ b ^ 3)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      ((presentationComplexEmbedding P).mapMatrix
        (guoWilliamsGenerator a b * B))) :
    GuoWilliamsDegreeThreeDiagonalInterpolation P a b := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  let bits (arity : ℕ) : BitEncoding (Signature P.K 2 arity) :=
    canonicalSignatureEncoding (valueBitEncoding P) 2 arity
  let boundary (i : ℕ) :=
    chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) chosen
      (List.replicate i ())
  let starter : Program (List Unit)
      (PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false)) :=
    (chosenWidthOneRightStarterLabelledProgram
      (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) bits chosen).certifyOutput
      (fun markers => ⟨chosenWidthOneRightStarterBoundary
        (guoWilliamsF2Palette a b)
        (guoWilliamsF2GeneratorBoundary a b) chosen markers, rfl⟩)
  have hcode (i : ℕ) :
      starter.run (List.replicate i ()) =
        PaletteLabelledOpenBoundary.ofBoundary (boundary i) :=
    Subtype.ext rfl
  obtain ⟨unit, noScalar⟩ :=
    spectral.original_field (presentationComplexEmbedding P)
      (guoWilliamsGenerator a b * B)
  refine ⟨(fun left u v => guoWilliamsF1M2ThreeActualInterpolation P a b
    starter boundary hcode hcircles left u v
    (guoWilliamsGenerator a b) B
    (guoWilliamsGenerator_isSymm a b) hBsymm
    (guoWilliamsGenerator_isUnit a b hXone)
    unit noScalar hvalue hX hXone hpower), ?_⟩
  intro accept eqThree left u v
  dsimp only
  intro input host output member
  have chosenAllowed : PaletteCodeUsesLabels
      (fun label => label.1 = false → accept label.2)
      chosen.certificate.labelledCode := by
    intro vertex opposite
    exact (hlabels vertex opposite) ▸ eqThree
  have starterAllowed (i : ℕ) :
      (boundary i).UsesLabels (fun label => label.1 = false → accept label.2) := by
    apply chosenWidthOneRightStarterBoundary_usesLabels
    · exact guoWilliamsF2GeneratorBoundary_usesLabels a b (by simp)
    · exact chosenAllowed
  exact guoWilliamsThreeChoiceActualInterpolation_leftLabels P a b
    (guoWilliamsF1DegreeThree a b) (guoWilliamsM2 3 a b)
    (guoWilliamsF1M2ThreeFinishedBoundary a b)
    (guoWilliamsF1M2ThreeFinisherProgram a b)
    (guoWilliamsF1M2ThreeFinisherProgram_exact a b)
    (guoWilliamsF1M2ThreeFinishedBoundary_circles a b)
    (guoWilliamsF1M2ThreeFinishedBoundary_value a b)
    starter boundary hcode hcircles left u v
    (guoWilliamsGenerator a b) B
    (guoWilliamsGenerator_isSymm a b) hBsymm
    (guoWilliamsGenerator_isUnit a b hXone)
    unit noScalar hvalue
    (guoWilliamsF1DegreeThree_normal_det_ne_zero a b hX hXone hpower)
    accept
    (fun label source uses =>
      guoWilliamsF1M2ThreeFinishedBoundary_usesLabels a b label source
        (fun _ => eqThree) (by simp) uses)
    starterAllowed host member

end

end SymPlGH.Bridge
