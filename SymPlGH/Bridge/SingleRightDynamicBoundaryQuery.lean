module

public import SymPlGH.Bridge.SingleRightDynamicOfficialWriter
public import SymPlGH.Bridge.Gadget.GadgetForeignMarkerMachine
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution

/-!
# Official input substitution by a supplied right boundary

The input carries a complete host and one literal open boundary.
The host's original labels pay for the entire insertion driver.
The marked signature's coefficient table is erased, so reweighting
that table preserves the written query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {d width : ℕ} (P : Presentation d)

abbrev SingleRightDynamicBoundaryQuery.OpenCode :=
  PaletteLabelledOpenBoundary P.palette (fun _ : Fin width => false)
open SingleRightDynamicBoundaryQuery

abbrev SingleRightDynamicBoundaryQuery.openBits : BitEncoding (OpenCode P (width := width)) :=
  paletteLabelledOpenBoundaryEncoding P.palette (fun _ : Fin width => false)

def packRightState (short : Statement.Signature P.K d) (arity : short.arity = width)
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (code : OpenCode P (width := width)) : SingleRightDynamicState P width := by
  let actual := code.boundary
  have literal : actual.cert.labelledCode = code.val := code.boundary_labelledCode
  refine ⟨(host.code, code.val), ⟨short, arity, host.plane⟩, host.closed, ?_⟩
  rw [← literal]
  refine ⟨actual.cert.palette_plane_code actual.planar, actual.gadget.boundaryCount_eq, ?_⟩
  apply actual.cert.boundaryMeetsSide_of_uniformTypedColour true
  intro port
  exact congrFun actual.word port

def packRightBoundary (short : Statement.Signature P.K d) (arity : short.arity = width)
    (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
    (code : OpenCode P (width := width)) : SingleRightCompleteDynamicInput P width :=
  ⟨(packRightState P short arity host code, (foreignMarkerProgram P.palette).run host.code),
    foreignMarkerProgram_length P.palette host.code⟩

set_option maxHeartbeats 500000 in
def packRightBoundaryProgram (short : Statement.Signature P.K d) (arity : short.arity = width) :
    Program (ClosedPalettePlaneCode (P.palette.extend [] [short]) × OpenCode P (width := width))
      (SingleRightCompleteDynamicInput P width)
      (prodBitEncoding (closedPalettePlaneCodeBitEncoding (P.palette.extend [] [short])) (openBits P))
      (singleRightCompleteDynamicInputBitEncoding P) := by
  let Source := ClosedPalettePlaneCode (P.palette.extend [] [short]) × OpenCode P (width := width)
  let f (pair : Source) := packRightBoundary P short arity pair.1 pair.2
  let bits := prodBitEncoding closedLabelledRawBackedBitEncoding closedLabelledRawBackedBitEncoding
  let markers := (foreignMarkerProgram P.palette).comp
    (projectFirst closedLabelledRawBackedBitEncoding closedLabelledRawBackedBitEncoding)
  let raw := (Program.identity bits).fanout markers
  let unpack (pair : Source) := (pair.1.code, pair.2.val)
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding
      (rawFunction := raw.run) unpack f (fun _ => rfl) (fun _ => rfl) raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawFunction := raw.run) unpack f (fun _ => rfl) (fun _ => rfl) raw.polytime }

/-- One official planar query substitutes the supplied actual boundary
at every occurrence of the appended right label. -/
def singleRightDynamicBoundaryQueryProgram (short : Statement.Signature P.K d)
    (arity : short.arity = width) :
    Program (PlaneInput (P.extend [] [short]) × OpenCode P (width := width)) (PlaneInput P)
      (prodBitEncoding (planeInputBitEncoding (P.extend [] [short])) (openBits P (width := width)))
      (planeInputBitEncoding P) :=
  (singleRightCompleteOfficialQueryProgram P).comp
    ((packRightBoundaryProgram P short arity).comp
      ((canonicalExtendedHostProgram P [] [short]).parallel
        (Program.identity (openBits P (width := width)))))

/-- The official query word depends on the original numeric host and
the actual replacement, and is invariant under reweighting the
erased appended signature. -/
theorem singleRightDynamicBoundaryQueryProgram_same_host
    (short next : Statement.Signature P.K d)
    (arity : short.arity = width) (nextArity : next.arity = width)
    (input : PlaneInput (P.extend [] [short])) (reweighted : PlaneInput (P.extend [] [next]))
    (same : input.val = reweighted.val) (code : OpenCode P (width := width)) :
    (singleRightDynamicBoundaryQueryProgram P short arity).run (input, code) =
      (singleRightDynamicBoundaryQueryProgram P next nextArity).run (reweighted, code) := by
  have hosts : (canonicalExtendedHost P [] [short] input).code =
      (canonicalExtendedHost P [] [next] reweighted).code := by
    rcases input with ⟨first, firstValid⟩
    rcases reweighted with ⟨second, secondValid⟩
    change first = second at same
    subst second
    rfl
  change (singleRightCompleteOfficialQueryProgram P).run
      (packRightBoundary P short arity (canonicalExtendedHost P [] [short] input) code) =
    (singleRightCompleteOfficialQueryProgram P).run
      (packRightBoundary P next nextArity (canonicalExtendedHost P [] [next] reweighted) code)
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun host => (host, code.val)) hosts
  · exact congrArg (foreignMarkerProgram P.palette).run hosts

/-- Exact official value of the substitution when the actual
replacement is circle-free. Its table may carry a nonzero scale,
paid once for every physical occurrence of the virtual right row. -/
theorem singleRightDynamicBoundaryQueryProgram_value
    (short : Statement.Signature P.K d) (arity : short.arity = width)
    (input : PlaneInput (P.extend [] [short]))
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin width => false))
    (circle_free : actual.gadget.shape.circles = 0)
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (table : ∀ ports : Fin width → Fin d, actual.sourceValue ports = scale *
      closedPaletteSignature (P.palette.extend [] [short]) width
        (true, P.palette.right.length) (ports ∘ Fin.revPerm)) :
    planarHolantTarget P ((singleRightDynamicBoundaryQueryProgram P short arity).run
      (input, PaletteLabelledOpenBoundary.ofBoundary actual)) =
      scale ^ (foreignVertexCount P.palette (canonicalExtendedHost P [] [short] input).code) *
        (show P.K from planarHolantTarget (P.extend [] [short]) input) := by
  let host := canonicalExtendedHost P [] [short] input
  let gadget := AdjoinedGadgetRealization.ofScaledActualBoundary P [] [short] width
    (true, P.palette.right.length) actual scale scaleNonzero table
  have packed : packRightBoundary P short arity host (PaletteLabelledOpenBoundary.ofBoundary actual) =
      singleRightCompleteInputOfHost P short arity host gadget := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · exact foreignMarkerProgram_eq_replicate P.palette host.code
  change planarHolantTarget P ((singleRightCompleteOfficialQueryProgram P).run
    (packRightBoundary P short arity host (PaletteLabelledOpenBoundary.ofBoundary actual))) = _
  rw [packed]
  have finalCircleFree : (singleRightMarkerFinal P short arity gadget host).code.shape.circles = 0 := by
    rw [singleRightMarkerFinal_circles]
    change 0 + foreignVertexCount P.palette host.code * actual.gadget.shape.circles = 0
    rw [circle_free, mul_zero, Nat.add_zero]
  have hostValue := host.diagramValue_eq_recoveredInput (P.extend [] [short])
  rw [show host.code.shape.circles = 0 from rfl, pow_zero, one_mul] at hostValue
  have result := singleRightCompleteOfficialQueryProgram_ofHost_value P short arity host gadget
  rw [finalCircleFree, show host.code.shape.circles = 0 from rfl, pow_zero, one_mul, one_mul] at result
  have recoveredValue :
      holant (P.palette.extend [] [short]) (host.recoveredInput (P.extend [] [short])).val =
        (show P.K from planarHolantTarget (P.extend [] [short]) input) :=
    hostValue.symm.trans (canonicalExtendedHost_diagramValue P [] [short] input)
  exact result.trans (congrArg (fun value : P.K =>
    scale ^ (foreignVertexCount P.palette host.code) * value) recoveredValue)

end

end SymPlGH.Bridge
