module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerSampleBatch
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed original-field recovery of virtual right EQ₄

The ordered physical query list and its Cayley–Hamilton coordinate
list are both printed from the same source count. The
homogeneous diagonal readout recovers the virtual four-port equality
value from their answer list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section


variable (P : Presentation 2)

private theorem four_zip_of_fn {α β : Type} {n : ℕ}
    (first : Fin n → α) (second : Fin n → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn (fun i => (first i, second i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zip, List.getElem_ofFn]

def fourReadoutCoordinatesProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program (PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
      (List (GuoWilliamsDiagonalCoordinates P))
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))
      (listBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)) :=
  (mapFramedList
    (swapProduct (valueBitEncoding P) (valueBitEncoding P))).comp
    (caiFuFourPowerSampleCoordinateRowsProgram P A)

private theorem fourReadoutCoordinatesProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    (fourReadoutCoordinatesProgram P A).run input =
      List.ofFn (fun i : Fin (caiFuFourMarkedDegree P input.val + 1) =>
        (binaryGramSampleGramCoefficient A i,
          binaryGramSampleIdentityCoefficient A i)) := by
  change (mapFramedList
    (swapProduct (valueBitEncoding P) (valueBitEncoding P))).run
      ((caiFuFourPowerSampleCoordinateRowsProgram P A).run input) = _
  rw [caiFuFourPowerSampleCoordinateRowsProgram_exact,
    mapFramedList_run, List.map_ofFn]
  rfl

def fourReadoutSamplesProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × List P.K)
      (List (GuoWilliamsDiagonalSample P))
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        (listBitEncoding (valueBitEncoding P)))
      (listBitEncoding (guoWilliamsDiagonalSampleEncoding P)) := by
  let S := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  exact (zipFramedListsWithDefault C V 0).comp
    (((fourReadoutCoordinatesProgram P A).comp
      (projectFirst S (listBitEncoding V))).fanout
        (projectSecond S (listBitEncoding V)))

set_option maxHeartbeats 400000 in
private theorem fourReadoutSamplesProgram_exact
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (answer : Fin (caiFuFourMarkedDegree P input.val + 1) → P.K) :
    (fourReadoutSamplesProgram P A).run (input, List.ofFn answer) =
      List.ofFn fun i =>
        ((binaryGramSampleGramCoefficient A i,
            binaryGramSampleIdentityCoefficient A i), answer i) := by
  change (zipFramedListsWithDefault
    (guoWilliamsDiagonalCoordinatesEncoding P)
    (valueBitEncoding P) 0).run
      ((fourReadoutCoordinatesProgram P A).run input, List.ofFn answer) = _
  rw [fourReadoutCoordinatesProgram_exact]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  rw [four_zip_of_fn]

def fourReadoutPayloadProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × List P.K)
      (GuoWilliamsDiagonalCoordinates P × List (GuoWilliamsDiagonalSample P))
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        (listBitEncoding (valueBitEncoding P)))
      (guoWilliamsDiagonalReadoutEncoding P) := by
  let S := planeInputBitEncoding (P.extend []
    [caiFuFourTableSignature caiFuRightEQFourTable])
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  exact (constant (prodBitEncoding S (listBitEncoding V)) C (0,1)).fanout
    (fourReadoutSamplesProgram P A)

/-- Standard-TM2 field recovery from the complete source and one
ordered actual original-palette answer per power sample. -/
def caiFuFourSourceReadoutProgram
    (A : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]) × List P.K)
      P.K
      (prodBitEncoding
        (planeInputBitEncoding (P.extend []
          [caiFuFourTableSignature caiFuRightEQFourTable]))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) :=
  (guoWilliamsDiagonalReadoutProgram P).comp
    (fourReadoutPayloadProgram P A)

/-- The four-port readout program applies the diagonal readout to the answers and the sample
    coefficients. -/
theorem caiFuFourSourceReadoutProgram_run_ofFn
    (A : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (answer : Fin (caiFuFourMarkedDegree P input.val + 1) → P.K) :
    (caiFuFourSourceReadoutProgram P A).run (input, List.ofFn answer) =
      (guoWilliamsDiagonalReadoutProgram P).run
        ((0,1), List.ofFn fun i =>
          ((binaryGramSampleGramCoefficient A i,
              binaryGramSampleIdentityCoefficient A i), answer i)) := by
  rw [caiFuFourSourceReadoutProgram, Program.comp_run]
  change (guoWilliamsDiagonalReadoutProgram P).run
    ((0,1), (fourReadoutSamplesProgram P A).run
      (input, List.ofFn answer)) = _
  rw [fourReadoutSamplesProgram_exact]

variable (caps : ActualEqualityCaps P.palette)
variable (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))

/-- Paid physical query answers are evaluations of the common
homogeneous coefficient vector at the printed CH coordinates. -/
private theorem fourPaidSample_homogeneous
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable]))
    (i : Fin (caiFuFourMarkedDegree P input.val + 1)) :
    let A := caiFuFourOuterBlock source.sourceValue
    planarHolantTarget P
      ((caiFuFourPowerSampleQueryProgram P caps source).run
        (input, i.val)) =
      guoWilliamsDiagonalHomogeneousValue
        (caiFuFourMarkedCoefficient P source.sourceValue input.val)
        (binaryGramSampleIdentityCoefficient A i)
        (binaryGramSampleGramCoefficient A i) := by
  dsimp only
  rw [caiFuFourPowerSampleQueryProgram_value P caps source
    hsource hcap input i]
  have h := caiFuFourPhysicalSample_value_eq_homogeneous P
    caps source hsupport input i.val
  simpa only [Presentation.extend,
    binaryGramSampleIdentityCoefficient,
    binaryGramSampleGramCoefficient] using h

/-- The costed readout recovers the virtual right EQ₄ target from
the ordered list of actual source-paid query values. -/
theorem caiFuFourSourceReadoutProgram_correct
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (hdet : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuFourOuterBlock source.sourceValue) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    let A := caiFuFourOuterBlock source.sourceValue
    (caiFuFourSourceReadoutProgram P A).run
      (input, List.ofFn (fun i : Fin
        (caiFuFourMarkedDegree P input.val + 1) =>
        planarHolantTarget P
          ((caiFuFourPowerSampleQueryProgram P caps source).run
            (input, i.val)))) =
      planarHolantTarget
        (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable])
        input := by
  dsimp only
  rw [caiFuFourSourceReadoutProgram_run_ofFn]
  let A := caiFuFourOuterBlock source.sourceValue
  let coefficient := caiFuFourMarkedCoefficient P source.sourceValue input.val
  have samples :
      (List.ofFn fun i : Fin (caiFuFourMarkedDegree P input.val + 1) =>
        ((binaryGramSampleGramCoefficient A i,
            binaryGramSampleIdentityCoefficient A i),
          planarHolantTarget P
            ((caiFuFourPowerSampleQueryProgram P caps source).run
              (input, i.val)))) =
      (List.ofFn fun i : Fin (caiFuFourMarkedDegree P input.val + 1) =>
        ((binaryGramSampleGramCoefficient A i,
            binaryGramSampleIdentityCoefficient A i),
          guoWilliamsDiagonalHomogeneousValue coefficient
            (binaryGramSampleIdentityCoefficient A i)
            (binaryGramSampleGramCoefficient A i))) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rw [fourPaidSample_homogeneous P caps source hsupport
        hsource hcap input ⟨i, by simpa using hi⟩]
  rw [samples]
  rw [guoWilliamsDiagonalReadoutProgram_correct P coefficient
    (binaryGramSampleGramCoefficient A)
    (binaryGramSampleIdentityCoefficient A)
    (binaryGramSampleGramCoefficient_ne_zero A noScalar)
    (binaryGramSampleSlope_injective A hdet noScalar) 1 0]
  exact (caiFuFourVirtualEquality_value_eq_homogeneous P
    source.sourceValue input).symm

end

end SymPlGH.Bridge
