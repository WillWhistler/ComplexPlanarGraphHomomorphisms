module

public import SymPlGH.Problem.Reverse.ReverseFaceAdaptiveQuery
public import SymPlGH.Problem.Reverse.ReverseFaceComponentDrawing
public import SymPlGH.Problem.Reverse.ReverseFacePublicOrderedQuery

/-!
# The public Eulerian reverse face reduction

The same finite emitter works on every even input. Component
placement certifies the whole emitted word and the ordered variant
selects original visits on one white face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Source
open SymPlGH.Record
open PlanarCounting.Statement SymPlGH.Medial SymPlGH.TwoSorted
open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open PlanarHom.Complexity (numberFieldEncoding)
open Matrix Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
/-- The actual paid graph is planar even when the source is empty,
edgeless, or has several components. Its numbered orbit roots are
retained in each component. -/
theorem reverseFacePublicEmitter_plane
    (x : ReverseFacePublicSource) (valid : x.1.val.Valid)
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree x.1.val valid) :
    ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x) := by
  let g := x.1.val
  let mixed := g.toPlanarHomMixedCode
  let good := g.toPlanarHomMixedCode_valid valid
  let R := g.computedCheckerboardRows valid
  let black := g.computedTypedBlack valid
  let face := R.rotation * reversePerm (Fin mixed.edges.length)
  have well : (g.computedMap valid).WellFormed := computedRotationMap_wellFormed mixed good
  have success := reverseFacePublicCheckerboard_succeeds x valid even
  have colours := publicComputedCheckerboardBit_sound x.1 valid even
  have stable : ∀ a, black (face a) = black a := colours.1
  have contrasts : ∀ a, black (reversePerm _ a) = !black a := colours.2
  let := reverseFacePublicRoots g valid well success
  have zero := g.computedCheckerboardRows_planarEulerMeasure valid (Classical.choose_spec x.1.property)
  obtain ⟨D⟩ := ReverseFaceComponent.assembly_planar R black stable zero contrasts
  let signed := reverseBlackFaceSign R black stable (reverseFacePublicSign g x.2)
  let arrive := reverseBlackFaceArrival (R := R) black stable
  let placed := D.pullback (reversePaidFaceIncidence signed arrive)
  let orbit := reverseFacePublicOrbit g valid well success
  let visit := ((displacedBlackVisitEquiv face black stable).trans
    (reverseBlackEdgeEquiv black contrasts)).trans (finCongr (List.length_map _))
  let read := reverseFaceEmitRead orbit visit signed arrive
  rw [reverseFacePublicEmitter_atVisits x valid well success stable contrasts]
  exact (read.flagged placed).val.1.property

variable {q : ℕ} (Q : Presentation q q) (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
  (conjugate : Q.field.K →+* Q.field.K) (embed : Q.field.K →+* ℂ)
  (compatible : ∀ a, embed (conjugate a) = star (embed a))
  (H : Matrix (Fin q) (Fin q) Q.field.K) (read_half : H.map embed = P.H)
  (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
  (readBlock : Matrix.map Q.block embed = P.scale • B)
  (period : ℕ) (factor : Q.field.Kˣ)
  (bundle : Matrix.map Q.block conjugate = (factor : Q.field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature Q.block (fun _ => 1))

abbrev Values_reverseFacePublicEvenQuery := valueBitEncoding Q.field.toValueCodecPresentation
abbrev ReverseFacePublicEvenQuery.Answers := (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding
open ReverseFacePublicEvenQuery
theorem even_plane (x : ReverseFaceEvenSource) :
    ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x.val) :=
  reverseFacePublicEmitter_plane x.val (Classical.choose x.val.1.property) x.property

/-- The charged writer and inverse field correction for every public
Eulerian input with its original signed occurrence list. -/
def reverseFacePublicEvenProgramRecovery :
    ProgramRecovery reverseFaceEvenSourceBits publicInputBits (Values_reverseFacePublicEvenQuery Q) (Answers Q)
      (fun x : ReverseFaceEvenSource => reverseFacePublicSignedValue Q conjugate H x.val) (bareValue Q) :=
  reverseFaceEvenProgramRecoveryOfPlane Q P B conjugate embed compatible H read_half triangle unitary
    readBlock period factor bundle even_plane

local notation "recovery" => reverseFacePublicEvenProgramRecovery Q P B conjugate embed compatible
  H read_half triangle unitary readBlock period factor bundle

abbrev selectedDart (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid)
    (root : Fin (x.val.1.val.computedMap valid).dartCount) :=
  (x.val.1.val.checkerboardDartNumber valid).symm root

abbrev ReverseFacePublicEvenQuery.selectedFace (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid) :=
  (x.val.1.val.computedCheckerboardRows valid).facePerm

/-- The very same paid instance used by the adaptive query retains each
selected distinct white visit and its original row number. -/
theorem exists_reverseFacePublicEvenQuery_atWhiteVisits
    (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid)
    (connected : (GraphComponentCode.support x.val.1.val.toPlanarHomMixedCode).Connected)
    (root : Fin (x.val.1.val.computedMap valid).dartCount)
    (white : x.val.1.val.computedTypedBlack valid (selectedDart x valid root) = false)
    {n : ℕ} (pick : Fin n → Fin (minimalPeriod (selectedFace x valid) (selectedDart x valid root)))
    (ordered : StrictMono pick)
    (distinct : Injective (whiteFaceVisitVertex (R := x.val.1.val.computedCheckerboardRows valid)
      (selectedDart x valid root) ∘ pick)) :
    let query := (recovery).transformProgram.run x
    let ports := whiteFaceSelectedPorts (R := x.val.1.val.computedCheckerboardRows valid)
      (selectedDart x valid root) pick distinct
    ∃ left : Fin x.val.1.val.vertices ↪ Fin query.val.leftVertices,
      (∀ v, (left v).val = v.val) ∧
      query.HasOrderedBoundary ((ports.trans left).trans Function.Embedding.inl) := by
  obtain ⟨out,left,wrote,position,aperture⟩ := exists_reverseFacePublicOrderedQuery
    x.val valid x.property connected root white pick ordered distinct period
  have same : out = ⟨reverseFacePublicEmitterProgram.run x.val,even_plane x⟩ := Subtype.ext wrote
  have query : (reverseFacePaidQueryProgram period).run out = (recovery).transformProgram.run x :=
    congrArg (reverseFacePaidQueryProgram period).run same
  dsimp only
  rw [← query]
  exact ⟨left,position,aperture⟩

end SymPlGH.ProjectingSpider
