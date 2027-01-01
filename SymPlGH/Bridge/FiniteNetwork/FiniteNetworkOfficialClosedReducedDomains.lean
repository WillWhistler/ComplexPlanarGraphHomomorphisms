module

public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkReducedDomainsExactCheck

/-!
# Official bipartite input to a closed network with supplied domains

The certified statement input determines the closed network shape. A separate
physical frame supplies the reduced tuple domains and their global label
markers. The shape writer uses the source-paid raw-code scanner and
closed-shape field writer; the domain frame is copied without interpretation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev FiniteNetworkOfficialClosedReducedDomains.Domains := List Unit × List (List (List ℕ))
open FiniteNetworkOfficialClosedReducedDomains

abbrev FiniteNetworkOfficialClosedReducedDomains.domainsEncoding : BitEncoding Domains :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding (listBitEncoding (listBitEncoding natBitEncoding)))

/-- The official source bytes print the closed shape in its raw-backed
representation. The machine first scans the official raw code, then writes
the complete finite flag, attachment, pairing, and port tables. -/
noncomputable def finiteNetworkOfficialClosedShapeProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) ShapeCode
      (planeInputBitEncoding P) ShapeCode.rawBackedBitEncoding := by
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let raw := ClosedRawProgram.shapeProgram.comp erase
  let function : PlaneInput P → ShapeCode :=
    fun input => closedShape input.val input.property.1.2.2.1
      input.property.1.2.2.2
  have hbytes (input : PlaneInput P) :
      RawShapeCode.bitEncoding.encode (raw.run input) =
        ShapeCode.rawBackedBitEncoding.encode (function input) := by
    change RawShapeCode.bitEncoding.encode
        (ClosedRawProgram.candidateShape input.val) = _
    rw [ClosedRawProgram.candidateShape_eq_closedRawShape
      input.val input.property.1.2.2.1 input.property.1.2.2.2]
    exact closedRawShape_encode_eq_closedShape_rawBacked
      input.val input.property.1.2.2.1 input.property.1.2.2.2
  exact
    { run := function
      outputSize := PolynomialOutputSize.transport_encoding
        (inputMap := id) (function := function)
        (fun _ => rfl) hbytes raw.outputSize
      polytime := PolytimeComputable.transport_encoding
        (inputMap := id) (function := function)
        (fun _ => rfl) hbytes raw.polytime }

/-- The closed shape program computes the closed shape of the input. -/
@[simp] theorem finiteNetworkOfficialClosedShapeProgram_run
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (finiteNetworkOfficialClosedShapeProgram P).run input =
      closedShape input.val input.property.1.2.2.1
        input.property.1.2.2.2 := rfl

/-- Add physically supplied reduced tuple domains to the closed shape,
preserving their source order and all their bits. -/
noncomputable def finiteNetworkOfficialReducedDomainsProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × Domains) FiniteNetworkReducedDomainsInput
      (prodBitEncoding (planeInputBitEncoding P) domainsEncoding)
      finiteNetworkReducedDomainsInputEncoding :=
  (finiteNetworkOfficialClosedShapeProgram P).parallel
    (Program.identity domainsEncoding)

/-- The reduced-domains program computes the closed network of the input with the supplied domains. -/
@[simp] theorem finiteNetworkOfficialReducedDomainsProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P × Domains) :
    (finiteNetworkOfficialReducedDomainsProgram P).run input =
      (closedShape input.1.val input.1.property.1.2.2.1
        input.1.property.1.2.2.2, input.2) := by
  rcases input with ⟨code, domains⟩
  simp [finiteNetworkOfficialReducedDomainsProgram,
    Program.parallel_run, Program.identity_run]

/-- The resulting physical source can be passed directly to the checked
raw cup printer. Domain validity is checked by its independent validator. -/
noncomputable def finiteNetworkOfficialReducedDomainsRawProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P × Domains) FiniteNetworkFlagRawInput
      (prodBitEncoding (planeInputBitEncoding P) domainsEncoding)
      finiteNetworkFlagRawInputEncoding :=
  finiteNetworkReducedDomainsRawProgram.comp
    (finiteNetworkOfficialReducedDomainsProgram P)

/-- The official reduced domains program computes the reduced domains. -/
@[simp] theorem finiteNetworkOfficialReducedDomainsRawProgram_run
    {d : ℕ} (P : Presentation d)
    (input : PlaneInput P × Domains) :
    (finiteNetworkOfficialReducedDomainsRawProgram P).run input =
      finiteNetworkReducedDomainsRaw
        (closedShape input.1.val input.1.property.1.2.2.1
          input.1.property.1.2.2.2, input.2) := by
  simp [finiteNetworkOfficialReducedDomainsRawProgram]

end SymPlGH.Bridge
