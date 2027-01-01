module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductAnnihilatorSemantics

/-!
# Official source-paid product label encoding and decoding

The physical edge count of a plane input is bounded by its encoded
bits. The decoder converts that count to unary only after applying
the source-size cap, then splits the framed numeric solution word into
fixed-width rows. The encoder reads the supplied physical edge-label
word directly. Both programs are total on malformed label words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_finiteNetworkAffineProductOfficialLabels := natBitEncoding
abbrev FiniteNetworkAffineProductOfficialLabels.LN := listBitEncoding N_finiteNetworkAffineProductOfficialLabels
open FiniteNetworkAffineProductOfficialLabels

namespace FixedAffineProductPresentation

variable {G : Type*} [AddCommGroup G]
variable (C : FixedAffineProductPresentation G)

/-- Encode a physical edge-label word carried with an official input.
The writer follows the physical list frames, so it remains polynomial
on all source words. -/
noncomputable def officialEncodeLabelWordProgram
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G) :
    Program (PlaneInput P × List ℕ) (List ℕ)
      (prodBitEncoding (planeInputBitEncoding P) LN) LN :=
  (C.encodeLabelWordProgram basis).comp
    (projectSecond (planeInputBitEncoding P) LN)

/-- The official label encoding program encodes the label word of a plane input. -/
@[simp] theorem officialEncodeLabelWordProgram_run
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G)
    (input : PlaneInput P) (labels : List ℕ) :
    (C.officialEncodeLabelWordProgram P basis).run
      (input, labels) = C.encodeLabelWord basis labels := by
  simp [officialEncodeLabelWordProgram]

/-- Decode a flat common-modulus solution word at the number of edges
physically present in the official source. -/
noncomputable def officialDecodeLabelWordProgram
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G) :
    Program (PlaneInput P × List ℕ) (List ℕ)
      (prodBitEncoding (planeInputBitEncoding P) LN) LN := by
  let Source := prodBitEncoding (planeInputBitEncoding P) LN
  let plane : Program _ (PlaneInput P) Source
      (planeInputBitEncoding P) :=
    projectFirst (planeInputBitEncoding P) LN
  let flat : Program _ (List ℕ) Source LN :=
    projectSecond (planeInputBitEncoding P) LN
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize :=
        ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime :=
        ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let count : Program _ ℕ Source N_finiteNetworkAffineProductOfficialLabels :=
    SidePortSort.rawEdgeCountProgram.comp
      (erase.comp plane)
  let budget : Program _ ℕ Source unaryNatBitEncoding :=
    physicalEncodingSizeUnary Source
  let markers : Program _ (List Unit) Source
      (listBitEncoding unitBitEncoding) :=
    unaryMarkers.comp
      (boundedBinaryToUnary.comp (count.fanout budget))
  exact (C.decodeLabelWordProgram basis).comp
    (markers.fanout flat)

/-- The official label word decoder decodes one label per edge of the plane input. -/
@[simp] theorem officialDecodeLabelWordProgram_run
    {d : ℕ} (P : Presentation d)
    (basis : Fin d ≃ G)
    (input : PlaneInput P) (flat : List ℕ) :
    (C.officialDecodeLabelWordProgram P basis).run
      (input, flat) =
      C.decodeLabelWord basis
        (List.replicate input.val.edgeCount ()) flat := by
  have hedge := edgeCount_le_encodePlaneInput_length P input
  have hplane : input.val.edgeCount ≤
      (planeInputBitEncoding P).size input := by
    simp only [planeInputBitEncoding, bitizedEncoding_size]
    omega
  have hsource : input.val.edgeCount ≤
      (prodBitEncoding (planeInputBitEncoding P) LN).size
        (input, flat) := by
    simp only [prodBitEncoding_size]
    omega
  simp only [officialDecodeLabelWordProgram,
    Program.comp_run, Program.fanout_run,
    boundedBinaryToUnary_run,
    physicalEncodingSizeUnary_run]
  rw [C.decodeLabelWordProgram_run]
  change C.decodeLabelWord basis
    (List.replicate
      (min input.val.edgeCount
        ((prodBitEncoding (planeInputBitEncoding P) LN).size
          (input, flat))) ()) flat = _
  rw [Nat.min_eq_left hsource]

end FixedAffineProductPresentation

end SymPlGH.Bridge
