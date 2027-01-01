module

public import SymPlGH.Bridge.SingleLeftDynamicOfficialWriter
public import SymPlGH.Bridge.Palette.PaletteLabelledOpenBoundary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuScaledUnarySubstitution
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine

/-!
# Simultaneous left substitution on an official plane input

The complete query consumes the official host and a literal labelled
open-boundary word. Both finite palette tables and validity witnesses
are erased from the transmitted host and replacement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable section

variable {d width : ℕ} (P : Presentation d)

abbrev SingleLeftDynamicBoundaryQuery.OpenCode :=
  PaletteLabelledOpenBoundary P.palette (fun _ : Fin width => true)
open SingleLeftDynamicBoundaryQuery

abbrev SingleLeftDynamicBoundaryQuery.openBits : BitEncoding (OpenCode P (width := width)) :=
  paletteLabelledOpenBoundaryEncoding P.palette (fun _ : Fin width => true)

def packLeftBoundary (short : Statement.Signature P.K d)
    (arity : short.arity = width)
    (host : ClosedPalettePlaneCode (P.palette.extend [short] []))
    (code : OpenCode P (width := width)) :
    SingleLeftDynamicInput P width := by
  let actual := code.boundary
  have literal : actual.cert.labelledCode = code.val := code.boundary_labelledCode
  refine ⟨(host.code, code.val), ⟨short, arity, host.plane⟩, host.closed, ?_⟩
  rw [← literal]
  refine ⟨actual.cert.palette_plane_code actual.planar, actual.gadget.boundaryCount_eq, ?_⟩
  apply actual.cert.boundaryMeetsSide_of_uniformTypedColour false
  intro port
  exact congrFun actual.word port

def packLeftBoundaryProgram (short : Statement.Signature P.K d)
    (arity : short.arity = width) :
    Program (ClosedPalettePlaneCode (P.palette.extend [short] []) × OpenCode P (width := width))
      (SingleLeftDynamicInput P width)
      (prodBitEncoding (closedPalettePlaneCodeBitEncoding (P.palette.extend [short] []))
        (openBits P (width := width)))
      (singleLeftDynamicInputBitEncoding P) := by
  let Source := ClosedPalettePlaneCode (P.palette.extend [short] []) × OpenCode P (width := width)
  let f : Source → SingleLeftDynamicInput P width := fun pair => packLeftBoundary P short arity pair.1 pair.2
  let bits := prodBitEncoding closedLabelledRawBackedBitEncoding closedLabelledRawBackedBitEncoding
  let raw := Program.identity bits
  let unpack (pair : Source) := (pair.1.code, pair.2.val)
  have inputBytes (pair : Source) : bits.encode (unpack pair) =
      (prodBitEncoding (closedPalettePlaneCodeBitEncoding (P.palette.extend [short] []))
        (openBits P (width := width))).encode pair := rfl
  have outputBytes (pair : Source) : bits.encode (raw.run (unpack pair)) =
      (singleLeftDynamicInputBitEncoding P).encode (f pair) := rfl
  exact {
    run := f
    outputSize := PolynomialOutputSize.transport_encoding unpack f inputBytes outputBytes raw.outputSize
    polytime := PolytimeComputable.transport_encoding unpack f inputBytes outputBytes raw.polytime }

/-- The paid query for substituting every occurrence of one appended
left label by the supplied actual boundary code. -/
def singleLeftDynamicBoundaryQueryProgram (short : Statement.Signature P.K d)
    (arity : short.arity = width) :
    Program (PlaneInput (P.extend [short] []) × OpenCode P (width := width)) (PlaneInput P)
      (prodBitEncoding (planeInputBitEncoding (P.extend [short] [])) (openBits P (width := width)))
      (planeInputBitEncoding P) :=
  (singleLeftDynamicOfficialQueryProgram P).comp
    ((packLeftBoundaryProgram P short arity).comp
      ((canonicalExtendedHostProgram P [short] []).parallel (Program.identity (openBits P (width := width)))))

/-- The paid replacement preserves a left-label restriction shared by
the official host and the supplied boundary word. -/
theorem singleLeftDynamicBoundaryQueryProgram_leftLabels
    (short : Statement.Signature P.K d) (arity : short.arity = width)
    (input : PlaneInput (P.extend [short] [])) (code : OpenCode P (width := width))
    (allowed : ℕ → Prop)
    (host : ∀ row ∈ input.val.left, allowed row.label)
    (gadget : PaletteCodeUsesLabels (fun label => label.1 = false → allowed label.2) code.val) :
    ∀ row ∈ ((singleLeftDynamicBoundaryQueryProgram P short arity).run (input, code)).val.left,
      allowed row.label := by
  let packed := packLeftBoundary P short arity (canonicalExtendedHost P [short] [] input) code
  have hlab := singleLeftDynamicOfficialQueryProgram_leftLabels P packed
    (fun label => label.1 = false → allowed label.2)
    (PaletteCodeUsesLabels.closed_host_left_labels input host) gadget
  exact fun row occurs => hlab row occurs rfl

/-- With identical literal host rows and replacement bytes the query
is identical, even when the erased marked table is reweighted. -/
theorem singleLeftDynamicBoundaryQueryProgram_same_host
    (short next : Statement.Signature P.K d)
    (arity : short.arity = width) (nextArity : next.arity = width)
    (input : PlaneInput (P.extend [short] [])) (reweighted : PlaneInput (P.extend [next] []))
    (same : input.val = reweighted.val) (code : OpenCode P (width := width)) :
    (singleLeftDynamicBoundaryQueryProgram P short arity).run (input, code) =
      (singleLeftDynamicBoundaryQueryProgram P next nextArity).run (reweighted, code) := by
  change (singleLeftDynamicOfficialQueryProgram P).run
      (packLeftBoundary P short arity (canonicalExtendedHost P [short] [] input) code) =
    (singleLeftDynamicOfficialQueryProgram P).run
      (packLeftBoundary P next nextArity (canonicalExtendedHost P [next] [] reweighted) code)
  congr 1
  apply Subtype.ext
  change (closedLabelledPlaneInput (P.extend [short] []) input, code.val) =
    (closedLabelledPlaneInput (P.extend [next] []) reweighted, code.val)
  rcases input with ⟨input, hv⟩
  rcases reweighted with ⟨reweighted, hw⟩
  change input = reweighted at same
  subst reweighted
  rfl

/-- The double boundary reversal cancels when decoding the appended
left label in the local replacement certificate. -/
theorem singletonAppendedLeft_closedDecoder
    (short : Statement.Signature P.K d) (ports : Fin short.arity → Fin d) :
    closedPaletteSignature (P.palette.extend [short] []) short.arity
      (false, P.palette.left.length) (ports ∘ Fin.revPerm) = short.table ports := by
  let extended := P.palette.extend [short] []
  let label : Fin extended.left.length := ⟨P.palette.left.length, by simp [extended, Palette.extend]⟩
  have lookup : extended.left.get label = short := by
    simp [extended, label, Palette.extend, List.get_eq_getElem, List.getElem_append_right]
  have decode (sig : Statement.Signature P.K d) (found : extended.left.get label = sig)
      (assignment : Fin sig.arity → Fin d) :
      closedPaletteSignature extended sig.arity (false, label.val)
        (assignment ∘ Fin.revPerm) = sig.table assignment := by
    cases found
    rw [closedPaletteSignature_valid_left]
    congr 1
    funext i
    simp [Function.comp_def]
  exact decode short lookup ports

/-- Every actual circle-free boundary with the exact short table gives
the official marked value via a single paid query. -/
theorem singleLeftDynamicBoundaryQueryProgram_value
    (short : Statement.Signature P.K d) (arity : short.arity = width)
    (input : PlaneInput (P.extend [short] []))
    (actual : PaletteFormalBoundary P.palette (fun _ : Fin width => true))
    (circle_free : actual.gadget.shape.circles = 0)
    (table : ∀ ports : Fin width → Fin d, actual.sourceValue ports =
      closedPaletteSignature (P.palette.extend [short] []) width
        (false, P.palette.left.length) (ports ∘ Fin.revPerm)) :
    planarHolantTarget P
      ((singleLeftDynamicBoundaryQueryProgram P short arity).run
        (input, PaletteLabelledOpenBoundary.ofBoundary actual)) =
    planarHolantTarget (P.extend [short] []) input := by
  let host := canonicalExtendedHost P [short] [] input
  let gadget := AdjoinedGadgetRealization.ofScaledActualBoundary P [short] [] width
    (false, P.palette.left.length) actual 1 one_ne_zero (by simpa only [one_mul] using table)
  have packed :
      packLeftBoundary P short arity host (PaletteLabelledOpenBoundary.ofBoundary actual) =
        singleLeftDynamicInputOfHost P short arity host gadget := Subtype.ext rfl
  change planarHolantTarget P ((singleLeftDynamicOfficialQueryProgram P).run
    (packLeftBoundary P short arity host (PaletteLabelledOpenBoundary.ofBoundary actual))) = _
  rw [packed]
  exact (singleLeftDynamicOfficialQueryProgram_value P short arity host gadget
    (canonicalExtendedHost_circles P [short] [] input) circle_free rfl).trans
      (canonicalExtendedHost_diagramValue P [short] [] input)

end

end SymPlGH.Bridge
