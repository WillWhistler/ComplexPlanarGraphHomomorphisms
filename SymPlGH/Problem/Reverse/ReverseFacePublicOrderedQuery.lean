module

public import SymPlGH.Problem.Public.PublicForwardPolygonalDrawing
public import SymPlGH.Problem.DrawnComponentLabels
public import SymPlGH.Problem.Reverse.ReverseBlackFaceWhiteAccess
public import SymPlGH.Problem.Reverse.ReverseFacePublicPaidQuery
public import SymPlGH.Problem.Reverse.ReverseFaceQueryWriter
public import SymPlGH.Problem.Reverse.ReverseFaceWhiteBoundary

/-!
# The exact finite paid query retains an original white port row

The public input supplies the printed face and its original corner
ranks. The emitter and bundle writer issue the same code
and keep the selected old vertices in that order.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement SymPlGH.Medial SymPlGH.TwoSorted
open PlanarHom MultiGraph Kasteleyn PlanarityLRConstraints PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open SymPlGH.Source SymPlGH.Complexity.Structured Function
open scoped Classical

set_option backward.isDefEq.respectTransparency false

abbrev publicWhiteDart (x : ReverseFacePublicSource) (valid : x.1.val.Valid)
    (root : Fin (x.1.val.computedMap valid).dartCount) :=
  (x.1.val.checkerboardDartNumber valid).symm root

abbrev publicFace (x : ReverseFacePublicSource) (valid : x.1.val.Valid) :=
  (x.1.val.computedCheckerboardRows valid).rotation *
    reversePerm (Fin x.1.val.toPlanarHomMixedCode.edges.length)

set_option maxHeartbeats 500000 in
/-- A strictly increasing row of distinct original vertices at the
chosen white face is the aperture of the unchanged paid query. -/
theorem exists_reverseFacePublicOrderedQuery
    (x : ReverseFacePublicSource) (valid : x.1.val.Valid)
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree x.1.val valid)
    (connected : (GraphComponentCode.support x.1.val.toPlanarHomMixedCode).Connected)
    (root : Fin (x.1.val.computedMap valid).dartCount)
    (white : x.1.val.computedTypedBlack valid (publicWhiteDart x valid root) = false)
    {n : ℕ} (pick : Fin n → Fin (minimalPeriod (publicFace x valid) (publicWhiteDart x valid root)))
    (ordered : StrictMono pick)
    (distinct : Injective
      (whiteFaceVisitVertex (R := x.1.val.computedCheckerboardRows valid) (publicWhiteDart x valid root) ∘ pick))
    (period : ℕ) :
    let ports := whiteFaceSelectedPorts (R := x.1.val.computedCheckerboardRows valid)
      (publicWhiteDart x valid root) pick distinct
    ∃ (out : ReverseFaceCertifiedEmission)
      (left : Fin x.1.val.vertices ↪ Fin ((reverseFacePaidQueryProgram period).run out).val.leftVertices),
      out.val = reverseFacePublicEmitterProgram.run x ∧
      (∀ v, (left v).val = v.val) ∧
      ((reverseFacePaidQueryProgram period).run out).HasOrderedBoundary
        ((ports.trans left).trans Function.Embedding.inl) := by
  intro ports
  let g := x.1.val
  let mixed := g.toPlanarHomMixedCode
  let good := g.toPlanarHomMixedCode_valid valid
  let G := mixed.toMultiGraph good
  let R := g.computedCheckerboardRows valid
  let black := g.computedTypedBlack valid
  let P := publicFace x valid
  let corner := publicWhiteDart x valid root
  have well : (g.computedMap valid).WellFormed := computedRotationMap_wellFormed mixed good
  have success := reverseFacePublicCheckerboard_succeeds x valid even
  have colours := publicComputedCheckerboardBit_sound x.1 valid even
  have stable : ∀ a, black (P a) = black a := colours.1
  have contrasts : ∀ a, black (reversePerm _ a) = !black a := colours.2
  have across (u v : Fin mixed.vertices) : G.componentSetoid Finset.univ u v :=
    (GraphComponentCode.componentSetoid_univ_iff_reach mixed good u v).2
      ((GraphComponentCode.support_reachable_iff mixed good u v).1 (connected u v))
  obtain ⟨d,M,same,forward⟩ := exists_publicForwardPolygonalDrawing x.1 valid connected root
  have pre := M.drawing.support_isPreconnected_of_connected (G.dartPair corner).1 across
  let := reverseFacePublicRoots g valid well success
  obtain ⟨draw⟩ := M.exists_reverseBlackFaceDrawing_atWhitePorts black stable d same forward pre
    corner white pick ordered distinct
  let signed := reverseBlackFaceSign R black stable (reverseFacePublicSign g x.2)
  let arrive := reverseBlackFaceArrival (R := R) black stable
  let paid := reversePaidFaceDrawing signed arrive draw
  let orbit := reverseFacePublicOrbit g valid well success
  let visit := ((displacedBlackVisitEquiv P black stable).trans
    (reverseBlackEdgeEquiv black contrasts)).trans (finCongr (List.length_map _))
  let read := reverseFaceEmitRead orbit visit signed arrive
  let flagged := read.flagged paid.drawing
  let emitted := reverseFaceEmit (reverseFaceTypedRows orbit visit signed arrive)
  let out : ReverseFaceCertifiedEmission := ⟨emitted,flagged.val.1.property⟩
  let left : Fin g.vertices ↪ Fin flagged.val.1.val.leftVertices := Function.Embedding.inl.trans read.left.toEmbedding
  have wrote : out.val = reverseFacePublicEmitterProgram.run x :=
    (reverseFacePublicEmitter_atVisits x valid well success stable contrasts).symm
  refine ⟨out,left,wrote,read.oldAt,?_⟩
  exact (read.flagged_ordered paid).replicateEdgeOccurrences flagged.val.1
    (fun e => if flagged.flag e then period-1 else 1)

end SymPlGH.ProjectingSpider
