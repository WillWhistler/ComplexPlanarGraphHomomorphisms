module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductOccurrenceRowProgram
public import SymPlGH.Statement.EncodingSize

/-!
# Common-modulus meaning of a fixed product-coordinate coupon row

The scaled target and every cyclic-factor contribution are determined
by the fixed presentation certificate. This theorem works at a single
coupon before its ports are resolved to official wires.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The official source physically contains every wire. A fixed
number of cyclic coordinates therefore gives a source-paid product
dimension, including the zero-factor case. -/
theorem fixedAffineProduct_officialDimension_le_sourceBits
    {d : ℕ} (P : Presentation d)
    {G : Type*} [AddCommGroup G]
    (C : FixedAffineProductPresentation G)
    (input : PlaneInput P) :
    input.val.edgeCount * C.factorCount ≤
      (planeInputBitEncoding P).size input * C.factorCount := by
  have hedge := edgeCount_le_encodePlaneInput_length P input
  have hplane : input.val.edgeCount ≤
      (planeInputBitEncoding P).size input := by
    simp only [planeInputBitEncoding,
      bitizedEncoding_size]
    omega
  exact Nat.mul_le_mul_right _ hplane

/-- The same fixed-row writer on an official plane input. The raw-code
projection preserves its physical bytes and the occurrence number is
an explicit source field. -/
noncomputable def finiteNetworkOfficialAffineProductOccurrenceRowProgram
    {d : ℕ} (P : Presentation d)
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    (C : FixedAffineProductPresentation G)
    (row : FixedAffineCyclicEquation G arity)
    (R : FixedAffineProductRowCertificate C row) :
    Program
      (PlaneInput P × ℕ)
      (List (Option (ℕ × ℕ)) × ℕ)
      (prodBitEncoding
        (planeInputBitEncoding P)
        natBitEncoding)
      (prodBitEncoding
        (listBitEncoding
          (optionBitEncoding
            (prodBitEncoding
              natBitEncoding
              natBitEncoding)))
        natBitEncoding) := by
  let Source := prodBitEncoding (planeInputBitEncoding P)
    natBitEncoding
  let plane : Program _ (PlaneInput P) Source
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) natBitEncoding
  let vertex : Program _ ℕ Source natBitEncoding :=
    projectSecond (planeInputBitEncoding P) natBitEncoding
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize :=
        ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime :=
        ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  exact (fixedAffineProductOccurrenceRowProgram C row R).comp
    ((erase.comp plane).fanout vertex)

/-- The official occurrence row program computes the occurrence row of a vertex. -/
@[simp] theorem finiteNetworkOfficialAffineProductOccurrenceRowProgram_run
    {d : ℕ} (P : Presentation d)
    {G : Type*} [AddCommGroup G] {arity : ℕ}
    (C : FixedAffineProductPresentation G)
    (row : FixedAffineCyclicEquation G arity)
    (R : FixedAffineProductRowCertificate C row)
    (input : PlaneInput P) (vertex : ℕ) :
    (finiteNetworkOfficialAffineProductOccurrenceRowProgram
      P C row R).run (input, vertex) =
      (fixedAffineProductOccurrenceRowProgram C row R).run
        (input.val, vertex) := by
  simp [finiteNetworkOfficialAffineProductOccurrenceRowProgram]

end SymPlGH.Bridge
