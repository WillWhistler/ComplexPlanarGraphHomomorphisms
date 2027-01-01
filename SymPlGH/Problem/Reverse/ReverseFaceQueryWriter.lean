module

public import SymPlGH.Problem.Reverse.ReverseFaceEmissionIncidence
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter

/-!
# Issuing a pure-block oracle query from the paid output

The finite graph word and flag row supply all the machine's data.
The placed chart certifies the graph promise and does not enter the
encoded query. Replication pays the exact flag multiplicities.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_reverseFaceQueryWriter := natBitEncoding
abbrev U_reverseFaceQueryWriter := unaryNatBitEncoding
abbrev Counts_reverseFaceQueryWriter := prodBitEncoding U_reverseFaceQueryWriter U_reverseFaceQueryWriter
abbrev E_reverseFaceQueryWriter := prodBitEncoding N_reverseFaceQueryWriter N_reverseFaceQueryWriter
abbrev B_reverseFaceQueryWriter := boolBitEncoding
private abbrev Flags := listBitEncoding B_reverseFaceQueryWriter
abbrev ReverseFaceQueryWriter.Arms := listBitEncoding (prodBitEncoding E_reverseFaceQueryWriter B_reverseFaceQueryWriter)
open ReverseFaceQueryWriter
abbrev ReverseFaceQueryWriter.Ledger := prodBitEncoding U_reverseFaceQueryWriter (prodBitEncoding U_reverseFaceQueryWriter U_reverseFaceQueryWriter)
abbrev ReverseFaceQueryWriter.Body := prodBitEncoding Arms Ledger
abbrev Tuple := prodBitEncoding U_reverseFaceQueryWriter (prodBitEncoding U_reverseFaceQueryWriter (listBitEncoding E_reverseFaceQueryWriter))

/-- Forgetting the flags prints exactly the certified graph record. -/
def reverseFaceEmittedCodeProgram : Program ReverseFaceEmitterOutput GraphCode
    reverseFaceEmitterOutputBits graphNumericEncoding := by
  let counts := projectFirst Counts_reverseFaceQueryWriter Body
  let issued := (projectFirst Arms Ledger).comp (projectSecond Counts_reverseFaceQueryWriter Body)
  let edges := (mapFramedList (projectFirst E_reverseFaceQueryWriter B_reverseFaceQueryWriter)).comp issued
  let tuple : Program ReverseFaceEmitterOutput (ℕ × (ℕ × List (ℕ × ℕ))) reverseFaceEmitterOutputBits Tuple :=
    ((projectFirst U_reverseFaceQueryWriter U_reverseFaceQueryWriter).comp counts).fanout (((projectSecond U_reverseFaceQueryWriter U_reverseFaceQueryWriter).comp counts).fanout edges)
  apply Program.ofPolytime _ _ reverseFaceEmittedCode
  apply PolytimeComputable.transport_encoding (inputMap := id) (raw := tuple.polytime)
  · intro _
    rfl
  · intro input
    change Tuple.encode (tuple.run input) = graphNumericEncoding.encode (reverseFaceEmittedCode input)
    simp [tuple,counts,edges,issued,reverseFaceEmittedCode]
    rfl

/-- Running `reverseFaceEmittedCodeProgram` on `out` returns `reverseFaceEmittedCode out`. -/
@[simp] theorem reverseFaceEmittedCodeProgram_run (out : ReverseFaceEmitterOutput) :
    reverseFaceEmittedCodeProgram.run out = reverseFaceEmittedCode out := rfl

/-- This proof is supplied by the exact emitted incidence on the paid
placement. It does not alter the encoded output. -/
def ReverseFaceEmittedPlane (out : ReverseFaceEmitterOutput) : Prop :=
  ∃ valid : (reverseFaceEmittedCode out).Valid, ((reverseFaceEmittedCode out).toGraph valid).IsPlane

/-- Emitter outputs that are certified plane graphs. -/
abbrev ReverseFaceCertifiedEmission := Subtype ReverseFaceEmittedPlane
/-- The bit encoding of certified emitter outputs, restricted from the emitter output encoding. -/
abbrev reverseFaceCertifiedEmissionBits := reverseFaceEmitterOutputBits.restrict ReverseFaceEmittedPlane

/-- The flagged ancestor of the public pure-block query, with exactly the
printed old and new counts. -/
def reverseFaceCertifiedFlags (out : ReverseFaceCertifiedEmission) : FlaggedPlaneInput :=
  ⟨(⟨reverseFaceEmittedCode out.val,out.property⟩,reverseFaceEmittedFlags out.val),by simp⟩

def certifiedGraphProgram : Program ReverseFaceCertifiedEmission PlaneInput
    reverseFaceCertifiedEmissionBits publicInputBits := by
  let graph := GraphCode.numericToPublicProgram.comp
    (reverseFaceEmittedCodeProgram.restrictInput (predicate := ReverseFaceEmittedPlane))
  apply Program.ofPolytime _ _ (fun out => (reverseFaceCertifiedFlags out).val.1)
  apply PolytimeComputable.transport_encoding (inputMap := id)
    (function := fun out => (reverseFaceCertifiedFlags out).val.1) (raw := graph.polytime)
  · intro _
    rfl
  · intro _
    rfl

def certifiedFlagsProgram : Program ReverseFaceCertifiedEmission FlaggedPlaneInput
    reverseFaceCertifiedEmissionBits flaggedPlaneInputBits := by
  let issued := (projectFirst Arms Ledger).comp (projectSecond Counts_reverseFaceQueryWriter Body)
  let bits := ((mapFramedList (projectSecond E_reverseFaceQueryWriter B_reverseFaceQueryWriter)).comp issued).restrictInput (predicate := ReverseFaceEmittedPlane)
  let result := certifiedGraphProgram.fanout bits
  have read (out : ReverseFaceCertifiedEmission) : result.run out = (reverseFaceCertifiedFlags out).val := by
    simp [result,bits,issued,reverseFaceEmittedFlags,reverseFaceCertifiedFlags]
    rfl
  exact (result.transport (fun out => (reverseFaceCertifiedFlags out).val) read).certifyOutput
    (fun out => (reverseFaceCertifiedFlags out).property)

/-- The charged oracle graph contains only copies of the forward block. -/
def reverseFacePaidQueryProgram (period : ℕ) : Program ReverseFaceCertifiedEmission PlaneInput
    reverseFaceCertifiedEmissionBits publicInputBits :=
  (flaggedReplicationProgram 1 (period-1)).comp certifiedFlagsProgram

/-- The paid query program replicates each flagged edge `period - 1` times and every other edge
    once. -/
@[simp] theorem reverseFacePaidQueryProgram_run (period : ℕ) (out : ReverseFaceCertifiedEmission) :
    (reverseFacePaidQueryProgram period).run out = (reverseFaceCertifiedFlags out).replicateEdges 1 (period-1) := rfl

end SymPlGH.ProjectingSpider
