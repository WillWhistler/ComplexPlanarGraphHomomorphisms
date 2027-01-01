module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeM13CoreFactor
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2ActualInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeStarterSpectrum
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularThreeDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveRightStarterLabelProgram
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeRightActionRestricted
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWExceptionalIncidenceHardness
/-!
# Original-palette cubic M13 diagonal interpolation

The literal ten-vertex gadget supplies a source-paid width-one operator
over the presentation field.  Its symmetric five-generator core gives
the exact `(G B)^i G` right starter required by the F₁/M₂ finisher.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem.CSP
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open scoped Matrix

noncomputable section

variable (P : Presentation 2) (a b : P.K)

def m13TransferChoice :
    ChosenActualFixedWidthOperator (guoWilliamsF2Palette a b) 1 where
  actual := guoWilliamsThreeM13ActualOperator a b
  certificate := (kowalczykDegreeThreeM13ActualBoundary a b).cert
  standard := by
    change (kowalczykDegreeThreeM13ActualBoundary a b).cert.typedColour =
      PaletteFlagGadget.standardColour 1 1
    rw [(kowalczykDegreeThreeM13ActualBoundary a b).word]
    funext i
    fin_cases i <;> decide

private def m13SignatureBits (arity : ℕ) :
    BitEncoding (Signature P.K 2 arity) :=
  canonicalSignatureEncoding (valueBitEncoding P) 2 arity

theorem m13StarterBoundary_value (i : ℕ) (x y : Fin 2) :
    (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) (m13TransferChoice P a b)
      (List.replicate i ())).sourceValue ![x,y] =
      (((guoWilliamsGenerator a b * guoWilliamsThreeM13Core a b) ^ i) *
        guoWilliamsGenerator a b) x y := by
  change (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (m13TransferChoice P a b)
    (List.replicate i ())).gadget.evaluate ![x,y] = _
  rw [chosenWidthOneRightStarterBoundary_gadget
    (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (m13SignatureBits P)]
  have actual := guoWilliamsThreeM13RightStarterPowerProgram_value
    a b (m13SignatureBits P) (List.replicate i ()) x y
  change ((actualWidthOneRightStarterPowerProgram (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (m13SignatureBits P)
    (m13TransferChoice P a b).actual).run
      (List.replicate i ())).val.evaluate ![x,y] = _ at actual
  rw [← guoWilliamsThreeM13Core_factor] at actual
  simpa only [List.length_replicate] using actual

theorem m13StarterBoundary_circles (i : ℕ) :
    (chosenWidthOneRightStarterBoundary (guoWilliamsF2Palette a b)
      (guoWilliamsF2GeneratorBoundary a b) (m13TransferChoice P a b)
      (List.replicate i ())).gadget.shape.circles = 0 := by
  rw [chosenWidthOneRightStarterBoundary_gadget
    (guoWilliamsF2Palette a b)
    (guoWilliamsF2GeneratorBoundary a b) (m13SignatureBits P)]
  exact guoWilliamsThreeM13RightStarterPowerProgram_circles_zero
    a b (m13SignatureBits P) (List.replicate i ())

theorem m13Complex_embed :
    (presentationComplexEmbedding P).mapMatrix
      (guoWilliamsGenerator a b * guoWilliamsThreeM13Core a b) =
      kowalczykDegreeThreeM13
        (presentationComplexEmbedding P a)
        (presentationComplexEmbedding P b) := by
  rw [guoWilliamsThreeM13Core_factor]
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [RingHom.mapMatrix_apply, kowalczykDegreeThreeM13,
      map_add, map_mul, map_pow, map_ofNat]

theorem m13TransferChoice_labels : PaletteCodeUsesLabels
    (fun label => label.1 = false → label.2 = 3)
    (m13TransferChoice P a b).certificate.labelledCode := by
  change ∀ vertex : Fin 10,
    (m13Labels vertex).1 = false → (m13Labels vertex).2 = 3
  intro vertex
  fin_cases vertex <;> simp [m13Labels]

/-- The literal M13 width-one starter and F₁/M₂ finisher preserve
EQ₃ on the left in every paid interpolation query. -/
def guoWilliamsF1M2ThreeM13Restricted
    (hX : a * b ≠ 0) (hXone : a * b ≠ 1)
    (hpower : a ^ 3 ≠ b ^ 3)
    (spectral : BinaryComplexNonsingularUnequalNormSpectrum
      (kowalczykDegreeThreeM13
        (presentationComplexEmbedding P a)
        (presentationComplexEmbedding P b))) :
    GuoWilliamsDegreeThreeDiagonalInterpolation P a b := by
  have hSpectral : BinaryComplexNonsingularUnequalNormSpectrum
      ((presentationComplexEmbedding P).mapMatrix
        (guoWilliamsGenerator a b * guoWilliamsThreeM13Core a b)) := by
    rw [m13Complex_embed P a b]
    exact spectral
  exact guoWilliamsF1M2ThreePaidRightActionRestricted P a b
    (m13TransferChoice P a b) (guoWilliamsThreeM13Core a b)
    (guoWilliamsThreeM13Core_isSymm a b)
    (m13StarterBoundary_value P a b)
    (m13StarterBoundary_circles P a b)
    (m13TransferChoice_labels P a b)
    hX hXone hpower hSpectral

end

end SymPlGH.Bridge
