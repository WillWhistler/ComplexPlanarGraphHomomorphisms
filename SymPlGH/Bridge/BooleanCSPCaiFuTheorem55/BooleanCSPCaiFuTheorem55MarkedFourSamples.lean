module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55MarkedFourSource
public import SymPlGH.Bridge.Palette.PaletteArityProfile

/-!
# Virtual right EQ₄ interpolation from physical four-port powers

Retuning the one appended right label preserves every raw row, edge,
and planar rotation. The source-wide homogeneous coefficient from the
marked-row theorem then applies to each physical sample and to the
virtual equality target on the same encoded instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Matrix BigOperators

noncomputable section

variable (P : Presentation 2)

/-- Change only the table at the appended right four-port label.
The complete encoded source, including duplicate incidences, is
literally unchanged. -/
def caiFuFourMarkedReweight
    (oldTable newTable : (Fin 4 → Fin 2) → P.K)
    (input : PlaneInput (P.extend [] [caiFuFourTableSignature oldTable])) :
    PlaneInput (P.extend [] [caiFuFourTableSignature newTable]) :=
  planeInputEquivOfSameArityProfile _ _ (by
    intro shore
    cases shore <;> simp [Presentation.extend, Palette.extend,
      paletteSide, caiFuFourTableSignature]) input

/-- Reweighting the marked four-port table keeps the underlying instance. -/
@[simp] theorem caiFuFourMarkedReweight_val
    (oldTable newTable : (Fin 4 → Fin 2) → P.K)
    (input : PlaneInput (P.extend [] [caiFuFourTableSignature oldTable])) :
    (caiFuFourMarkedReweight P oldTable newTable input).val = input.val := rfl

/-- Virtual right EQ₄ is the all-identity evaluation of the exact
same coefficient vector used by every physical chain sample. -/
theorem caiFuFourVirtualEquality_value_eq_homogeneous
    (source : (Fin 4 → Fin 2) → P.K)
    (input : PlaneInput
      (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable])) :
    planarHolantTarget
        (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable]) input =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuFourMarkedCoefficient P source input.val) 1 0 := by
  have htable (bits : Fin 4 → Fin 2) :
      caiFuRightEQFourTable bits =
        1 * caiFuRightEQFourTable bits + 0 * source bits := by ring
  exact caiFuFourMarkedSource_value_eq_homogeneous P source
    caiFuRightEQFourTable 1 0 htable input

/-- One source-wide virtual sample changes every marked EQ₄ row to
the same actual four-port power and evaluates the common homogeneous
polynomial at its exact original-field coordinates. -/
theorem caiFuFourPhysicalSample_value_eq_homogeneous
    (caps : ActualEqualityCaps P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (input : PlaneInput
      (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable]))
    (n : ℕ) :
    let A := caiFuFourOuterBlock source.sourceValue
    let pair := binaryMatrixPowerPair A.trace A.det (n + 1)
    let target := (caiFuFourPowerBoundary caps source n).sourceValue
    planarHolantTarget
        (P.extend [] [caiFuFourTableSignature target])
        (caiFuFourMarkedReweight P caiFuRightEQFourTable target input) =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuFourMarkedCoefficient P source.sourceValue input.val)
        pair.1 pair.2 := by
  dsimp only
  have htable := caiFuFourPowerBoundary_linearCombination
    caps source hsupport n
  have value := caiFuFourMarkedSource_value_eq_homogeneous P
    source.sourceValue
    (caiFuFourPowerBoundary caps source n).sourceValue
    (binaryMatrixPowerPair (caiFuFourOuterBlock source.sourceValue).trace
      (caiFuFourOuterBlock source.sourceValue).det (n + 1)).1
    (binaryMatrixPowerPair (caiFuFourOuterBlock source.sourceValue).trace
      (caiFuFourOuterBlock source.sourceValue).det (n + 1)).2
    htable
    (caiFuFourMarkedReweight P caiFuRightEQFourTable
      (caiFuFourPowerBoundary caps source n).sourceValue input)
  simpa only [caiFuFourMarkedReweight_val] using value

end

end SymPlGH.Bridge
