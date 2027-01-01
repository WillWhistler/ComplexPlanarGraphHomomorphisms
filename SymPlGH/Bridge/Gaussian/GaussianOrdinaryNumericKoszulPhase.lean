module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarFaceMaskProgram
public import SymPlGH.Bridge.PlaneNumericPhaseSemantics
public import SymPlGH.Core.PortOrder

/-!
# Costed Koszul phase of arbitrary Boolean edge bits

The pairwise inversion machine takes numbered source darts
with one parity bit each. We supply a bit from an arbitrary public
edge list by encoding it as the incidence of face number zero in the
two-endpoint pair `(0, bit)`. This reuses the checked polynomial-time
inversion circuit without imposing a grading on the ordinary palette.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.Matching

abbrev N_gaussianOrdinaryNumericKoszulPhase := natBitEncoding
abbrev B_gaussianOrdinaryNumericKoszulPhase := boolBitEncoding
abbrev LB_gaussianOrdinaryNumericKoszulPhase := listBitEncoding B_gaussianOrdinaryNumericKoszulPhase
abbrev NN_gaussianOrdinaryNumericKoszulPhase := prodBitEncoding N_gaussianOrdinaryNumericKoszulPhase N_gaussianOrdinaryNumericKoszulPhase
abbrev LNN_gaussianOrdinaryNumericKoszulPhase := listBitEncoding NN_gaussianOrdinaryNumericKoszulPhase
abbrev LNB_gaussianOrdinaryNumericKoszulPhase := listBitEncoding (prodBitEncoding N_gaussianOrdinaryNumericKoszulPhase B_gaussianOrdinaryNumericKoszulPhase)
abbrev GaussianOrdinaryNumericKoszulPhase.CodeBits := prodBitEncoding numericCodeBitEncoding LB_gaussianOrdinaryNumericKoszulPhase
open GaussianOrdinaryNumericKoszulPhase

/-- The face-zero incidence bit of this pair is exactly `bit`. -/
def ordinaryBitIncidencePair (bit : Bool) : ℕ × ℕ :=
  (0, if bit then 1 else 0)

/-- The incidence bit of the bit incidence pair is the bit. -/
@[simp] theorem ordinaryBitIncidencePair_bit
    (bit : Bool) :
    numericIncidenceBit 0 (ordinaryBitIncidencePair bit) = bit := by
  cases bit <;> decide

/-- Physical exact-bit printer for one artificial incidence pair. -/
noncomputable def ordinaryBitIncidencePairProgram :
    Program Bool (ℕ × ℕ) B_gaussianOrdinaryNumericKoszulPhase NN_gaussianOrdinaryNumericKoszulPhase := by
  let zero : Program Bool ℕ B_gaussianOrdinaryNumericKoszulPhase N_gaussianOrdinaryNumericKoszulPhase := constant B_gaussianOrdinaryNumericKoszulPhase N_gaussianOrdinaryNumericKoszulPhase 0
  let one : Program Bool ℕ B_gaussianOrdinaryNumericKoszulPhase N_gaussianOrdinaryNumericKoszulPhase := constant B_gaussianOrdinaryNumericKoszulPhase N_gaussianOrdinaryNumericKoszulPhase 1
  let selected := (selectByBool N_gaussianOrdinaryNumericKoszulPhase).comp
    ((Program.identity B_gaussianOrdinaryNumericKoszulPhase).fanout (one.fanout zero))
  exact zero.fanout selected

/-- The bit incidence pair program computes the bit incidence pair. -/
@[simp] theorem ordinaryBitIncidencePairProgram_run
    (bit : Bool) :
    ordinaryBitIncidencePairProgram.run bit =
      ordinaryBitIncidencePair bit := rfl


/-- A total numeric phase function on a code and edge bit list. -/
def numericOrdinaryKoszulPhase
    (code : NumericCode) (bits : List Bool) : Bool :=
  numericRawFacePhaseTarget
    (bits.map ordinaryBitIncidencePair)
    (numericRawOrderedDarts code) 0

/-- Standard TM2 for the complete pairwise inversion parity. -/
noncomputable def numericOrdinaryKoszulPhaseProgram :
    Program (NumericCode × List Bool) Bool
      CodeBits B_gaussianOrdinaryNumericKoszulPhase := by
  let code : Program _ _ CodeBits numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding LB_gaussianOrdinaryNumericKoszulPhase
  let bits : Program _ _ CodeBits LB_gaussianOrdinaryNumericKoszulPhase :=
    projectSecond numericCodeBitEncoding LB_gaussianOrdinaryNumericKoszulPhase
  let edges : Program _ _ CodeBits LNN_gaussianOrdinaryNumericKoszulPhase :=
    (mapFramedList ordinaryBitIncidencePairProgram).comp bits
  let darts : Program _ _ CodeBits LNB_gaussianOrdinaryNumericKoszulPhase :=
    numericRawOrderedDartsProgram.comp code
  let faceAndValue : Program _ _ CodeBits NN_gaussianOrdinaryNumericKoszulPhase :=
    constant CodeBits NN_gaussianOrdinaryNumericKoszulPhase (0, 0)
  exact numericRawFacePhaseTargetProgram.comp
    ((edges.fanout darts).fanout faceAndValue)

/-- The Koszul phase program computes the Koszul phase of an assignment. -/
@[simp] theorem numericOrdinaryKoszulPhaseProgram_run
    (code : NumericCode) (bits : List Bool) :
    numericOrdinaryKoszulPhaseProgram.run (code, bits) =
      numericOrdinaryKoszulPhase code bits := by
  simp [numericOrdinaryKoszulPhaseProgram,
    numericOrdinaryKoszulPhase,
    numericRawFacePhaseTargetProgram_run]
  congr 1

/-- The numeric inversion circuit agrees with the literal quadratic
Koszul phase on every complete Boolean edge list. -/
theorem numericOrdinaryKoszulPhase_rawCode
    (code : RawCode) (bits : List Bool)
    (hlength : bits.length = code.edgeCount) :
    boolFlipBit
      (numericOrdinaryKoszulPhase code.toNumeric bits) =
      koszulBinaryPhase code
        (fun edge => boolFlipBit (bits[edge.val]?.getD false)) := by
  let edgeBits : Fin code.edgeCount → ZMod 2 :=
    fun edge => boolFlipBit (bits[edge.val]?.getD false)
  unfold numericOrdinaryKoszulPhase numericRawFacePhaseTarget
  rw [numericRawOrderedDarts_rawCode]
  have hletter (edge : Fin code.edgeCount) :
      numericIncidenceBit 0
        ((bits.map ordinaryBitIncidencePair)[edge.val]?.getD (0, 0)) =
      binaryOdd (edgeBits edge) := by
    have hvalid : edge.val < bits.length := by
      rw [hlength]
      exact edge.isLt
    cases hbit : bits[edge.val] <;>
      simp [List.getElem?_eq_getElem hvalid,
        edgeBits, hbit, ordinaryBitIncidencePair_bit,
        binaryOdd, boolFlipBit]
  have hletters :
      ((orderedDarts code).map fun dart =>
          (dart.1.val, dart.2)).map
        (numericRawFaceLetter 0
          (bits.map ordinaryBitIncidencePair)) =
      (orderedDarts code).map fun dart =>
        (pairedRank dart, binaryOdd (edgeBits dart.1)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro dart _
    apply Prod.ext
    · simp [numericRawFaceLetter, pairedRank]
    · change numericIncidenceBit 0
        ((bits.map ordinaryBitIncidencePair)[dart.1.val]?.getD
          (0, 0)) = binaryOdd (edgeBits dart.1)
      exact hletter dart.1
  rw [hletters]
  have hcount := numericOddInversionPhase_eq_count
    ((orderedDarts code).map fun dart =>
      (pairedRank dart, binaryOdd (edgeBits dart.1)))
  let letters := (orderedDarts code).map fun dart =>
    (pairedRank dart, binaryOdd (edgeBits dart.1))
  have hlen : letters.length = (orderedDarts code).length := by
    simp [letters]
  let e : Fin letters.length × Fin letters.length ≃
      Fin (orderedDarts code).length ×
        Fin (orderedDarts code).length :=
    (finCongr hlen).prodCongr (finCongr hlen)
  have hcard :
      (Finset.univ.filter
        (fun ij : Fin letters.length × Fin letters.length =>
          ij.1 < ij.2 ∧
          letters[ij.1.val].2 ∧
          letters[ij.2.val].2 ∧
          letters[ij.1.val].1 > letters[ij.2.val].1)).card =
      oddInversionCountBits code (binaryOdd ∘ edgeBits) := by
    unfold oddInversionCountBits
    apply Finset.card_bijective e e.bijective
    intro ij
    simp [e, letters, List.getElem_map]
  exact hcount.trans
    (congrArg (fun n : ℕ => (n : ZMod 2)) hcard)

end SymPlGH.Bridge.Gaussian
