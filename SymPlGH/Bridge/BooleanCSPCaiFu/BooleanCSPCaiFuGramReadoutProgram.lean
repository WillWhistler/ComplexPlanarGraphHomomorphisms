module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramCoordinateOrbitProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWHomogeneousLagrangeProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed original-field readout of Gram-power samples

The source prints the exact Cayley–Hamilton coordinate row in the
same order as the paid physical queries. The homogeneous Lagrange
machine recovers the virtual EQ₂ value from the ordered answers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2)

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (first : Fin n → α) (second : Fin n → β) :
    (List.ofFn first).zip (List.ofFn second) =
      List.ofFn (fun i => (first i, second i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zip, List.getElem_ofFn]

def gramReadoutCoordinatesProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program (PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
      (List (GuoWilliamsDiagonalCoordinates P))
      (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
      (listBitEncoding (guoWilliamsDiagonalCoordinatesEncoding P)) :=
  (mapFramedList (swapProduct (valueBitEncoding P) (valueBitEncoding P))).comp
    (caiFuGramSampleCoordinateRowsProgram P G)

private theorem gramReadoutCoordinatesProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (gramReadoutCoordinatesProgram P G).run input =
      List.ofFn (fun i : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
        (binaryGramSampleGramCoefficient G i,
          binaryGramSampleIdentityCoefficient G i)) := by
  change (mapFramedList (swapProduct (valueBitEncoding P) (valueBitEncoding P))).run
    ((caiFuGramSampleCoordinateRowsProgram P G).run input) = _
  rw [caiFuGramSampleCoordinateRowsProgram_exact, mapFramedList_run,
    List.map_ofFn]
  rfl

set_option maxHeartbeats 400000 in
def gramReadoutSamplesProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × List P.K)
      (List (GuoWilliamsDiagonalSample P))
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        (listBitEncoding (valueBitEncoding P)))
      (listBitEncoding (guoWilliamsDiagonalSampleEncoding P)) := by
  let S := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let composed := (zipFramedListsWithDefault C V 0).comp
    (((gramReadoutCoordinatesProgram P G).comp
      (projectFirst S (listBitEncoding V))).fanout
        (projectSecond S (listBitEncoding V)))
  exact composed.transport
    (fun input => (zipFramedListsWithDefault C V 0).run
      ((gramReadoutCoordinatesProgram P G).run input.1, input.2))
    (by intro input; rfl)

private theorem gramReadoutSamplesProgram_exact
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (answer : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) → P.K) :
    (gramReadoutSamplesProgram P G).run (input, List.ofFn answer) =
      List.ofFn fun i =>
        ((binaryGramSampleGramCoefficient G i,
            binaryGramSampleIdentityCoefficient G i), answer i) := by
  change (zipFramedListsWithDefault (guoWilliamsDiagonalCoordinatesEncoding P)
    (valueBitEncoding P) 0).run
      ((gramReadoutCoordinatesProgram P G).run input, List.ofFn answer) = _
  rw [gramReadoutCoordinatesProgram_exact]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  rw [zip_ofFn]

/-- Exact polynomial-time field readout from the original planar
source and one ordered answer per positive Gram power. -/
def gramReadoutPayloadProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × List P.K)
      (GuoWilliamsDiagonalCoordinates P × List (GuoWilliamsDiagonalSample P))
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        (listBitEncoding (valueBitEncoding P)))
      (guoWilliamsDiagonalReadoutEncoding P) := by
  let S := planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature])
  let V := valueBitEncoding P
  let C := guoWilliamsDiagonalCoordinatesEncoding P
  let samples := gramReadoutSamplesProgram P G
  let target := constant (prodBitEncoding S (listBitEncoding V)) C (0,1)
  exact target.fanout samples

private theorem gramReadoutPayloadProgram_run
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × List P.K) :
    (gramReadoutPayloadProgram P G).run input =
      ((0,1), (gramReadoutSamplesProgram P G).run input) := by
  rfl

/-- The program reading out the original-field value from Gram-power samples. -/
def caiFuGramSourceReadoutProgram
    (G : Matrix (Fin 2) (Fin 2) P.K) :
    Program
      (PlaneInput (P.extend [] [caiFuRightEqualitySignature]) × List P.K)
      P.K
      (prodBitEncoding
        (planeInputBitEncoding (P.extend [] [caiFuRightEqualitySignature]))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) :=
  (guoWilliamsDiagonalReadoutProgram P).comp (gramReadoutPayloadProgram P G)

/-- The Gram readout program applies the diagonal readout to the answers and the Gram sample
    coefficients. -/
theorem caiFuGramSourceReadoutProgram_run_ofFn
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature]))
    (answer : Fin (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) → P.K) :
    (caiFuGramSourceReadoutProgram P G).run (input, List.ofFn answer) =
      (guoWilliamsDiagonalReadoutProgram P).run
        ((0,1), List.ofFn fun i =>
          ((binaryGramSampleGramCoefficient G i,
              binaryGramSampleIdentityCoefficient G i), answer i)) := by
  rw [caiFuGramSourceReadoutProgram, Program.comp_run,
    gramReadoutPayloadProgram_run]
  rw [gramReadoutSamplesProgram_exact]

/-- The checked homogeneous readout recovers the virtual right-EQ₂
value from the actual ordered Gram-chain answers. Together with
`caiFuGramSourceReadoutProgram_run_ofFn`, this is the costed recovery
law for the source-paid field-coordinate printer. -/
theorem caiFuGramSourceReadoutFormula_correct
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (hdet : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuBinaryLeftGramMatrix P binary) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (guoWilliamsDiagonalReadoutProgram P).run
        ((0,1), List.ofFn (fun i : Fin
          (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
          ((binaryGramSampleGramCoefficient (caiFuBinaryLeftGramMatrix P binary) i,
              binaryGramSampleIdentityCoefficient
                (caiFuBinaryLeftGramMatrix P binary) i),
            planarHolantTarget P
              ((caiFuBinaryGramSampleQueryProgram P copy right).run
                (input, i.val))))) =
      planarHolantTarget (P.extend [] [caiFuRightEqualitySignature]) input := by
  let G := caiFuBinaryLeftGramMatrix P binary
  have samples :
      (List.ofFn fun i : Fin
        (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
          ((binaryGramSampleGramCoefficient G i,
            binaryGramSampleIdentityCoefficient G i),
            planarHolantTarget P
              ((caiFuBinaryGramSampleQueryProgram P copy right).run
                (input, i.val)))) =
      (List.ofFn fun i : Fin
        (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
          ((binaryGramSampleGramCoefficient G i,
            binaryGramSampleIdentityCoefficient G i),
            guoWilliamsDiagonalHomogeneousValue
              (caiFuGramMarkedCoefficient P G input.val)
              (binaryGramSampleIdentityCoefficient G i)
              (binaryGramSampleGramCoefficient G i))) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rw [caiFuBinaryGramSampleQueryProgram_homogeneousValue P copy right binary
        htable rightFree input ⟨i, by simpa using hi⟩]
  rw [samples]
  rw [guoWilliamsDiagonalReadoutProgram_correct P
    (caiFuGramMarkedCoefficient P G input.val)
    (binaryGramSampleGramCoefficient G)
    (binaryGramSampleIdentityCoefficient G)
    (binaryGramSampleGramCoefficient_ne_zero G noScalar)
    (binaryGramSampleSlope_injective G hdet noScalar) 1 0]
  exact (caiFuVirtualRightEqualitySource_value_eq_homogeneous P G input).symm

/-- Final costed value law for the ordered physical Gram query list. -/
theorem caiFuGramSourceReadoutProgram_correct
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (hdet : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuBinaryLeftGramMatrix P binary) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (input : PlaneInput (P.extend [] [caiFuRightEqualitySignature])) :
    (caiFuGramSourceReadoutProgram P (caiFuBinaryLeftGramMatrix P binary)).run
        (input, List.ofFn (fun i : Fin
          (caiFuMarkedRightDiagonalDegree P.palette input.val + 1) =>
            planarHolantTarget P
              ((caiFuBinaryGramSampleQueryProgram P copy right).run
                (input, i.val)))) =
      planarHolantTarget (P.extend [] [caiFuRightEqualitySignature]) input := by
  rw [caiFuGramSourceReadoutProgram_run_ofFn]
  exact caiFuGramSourceReadoutFormula_correct P copy right binary
    htable rightFree hdet noScalar input

end

end SymPlGH.Bridge
