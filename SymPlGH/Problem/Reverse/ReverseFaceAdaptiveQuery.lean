module

public import SymPlGH.Problem.Reverse.ReverseFacePublicPaidQuery
public import SymPlGH.Problem.ParallelMeasuredRestriction
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import SymPlGH.Problem.Measured.MeasuredFaceCornerDirections
public import SymPlGH.Problem.Reverse.ReverseFaceQueryWriter
public import SymPlGH.Problem.Reverse.ReverseFaceFieldCorrection
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Costed reverse face reduction on the certified aperture

The source chart is a proof of the computed rotation, the exact
polygonal realization and the white wrapping corners. The program
reads the public graph and its old sign word, issues the paid pure
block, and decodes its answer by the three printed counters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted PlanarCounting.Statement
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Bridge.RotationWheel PlanarHom.CirclePoleChart
open Matrix Set
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

abbrev signedSourceMixed (x : ReverseFacePublicSource) := x.1.val.toPlanarHomMixedCode
abbrev signedSourceGraph (x : ReverseFacePublicSource) (valid : x.1.val.Valid) :=
  (signedSourceMixed x).toMultiGraph (x.1.val.toPlanarHomMixedCode_valid valid)
abbrev signedSourceRows (x : ReverseFacePublicSource) (valid : x.1.val.Valid) :=
    x.1.val.computedCheckerboardRows valid

/-- The geometry uses the literal printed checkerboard and the same
original boundary. These witnesses are erased from the source word. -/
structure ReverseFaceSourceChart (x : ReverseFacePublicSource) where
  valid : x.1.val.Valid
  even : SymPlGH.GHStatement.GraphCode.EvenDegree x.1.val valid
  well : (x.1.val.computedMap valid).WellFormed
  M : MeasuredPlaneDrawing (signedSourceRows x valid)
  count : ℕ
  ports : Fin (count+1) ↪ Fin x.1.val.vertices
  ordered : SymPlGH.OrderedPortDrawing (signedSourceGraph x valid) ports
  orderedDrawing : ordered.drawing = M.drawing
  polygonal : PolygonalDrawing (signedSourceGraph x valid)
  polygonalDrawing : polygonal.drawing = M.drawing
  forward : ∀ v, (M.row v).Forward
  connected : IsPreconnected M.drawing.support
  downward : ∀ v, (M.drawing.point v).2 = 0 → M.pole v = (0,-1)
  white : ∀ a : Dart (Fin (signedSourceMixed x).edges.length), x.1.val.computedTypedBlack valid a = true →
    let mate := (reversePerm _) a
    let v := ((signedSourceGraph x valid).dartPair mate).1
    (M.drawing.point v).2 = 0 → (M.portRank v ⟨mate,rfl⟩).val+1 < ((signedSourceRows x valid).row v).length

/-- The bit encoding of charted reverse face sources, restricted from the public source encoding. -/
abbrev reverseFaceChartedSourceBits := reverseFacePublicSourceBits.restrict
    (fun x => Nonempty (ReverseFaceSourceChart x))

variable {q : ℕ} (Q : Presentation q q) (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
  (conjugate : Q.field.K →+* Q.field.K) (embed : Q.field.K →+* ℂ)
  (compatible : ∀ a, embed (conjugate a) = star (embed a))
  (H : Matrix (Fin q) (Fin q) Q.field.K) (read_half : H.map embed = P.H)
  (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
  (readBlock : Matrix.map Q.block embed = P.scale • B)
  (period : ℕ) (factor : Q.field.Kˣ)
  (bundle : Matrix.map Q.block conjugate = (factor : Q.field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature Q.block (fun _ => 1))

/-- The triangle diagonal prints the old scale inside the block's own
exact field. No extra field extension is needed for this correction. -/
def reverseFacePaidScale (base : Fin q) : Q.field.K :=
  ∑ r, conjugate (Q.block base r) * Q.block base r * Q.block base r

include compatible triangle readBlock in
/-- The paid reverse face scale embeds as the scale. -/
theorem reverseFacePaidScale_read (base : Fin q) :
    embed (reverseFacePaidScale Q conjugate base) = P.scale := by
  have entry (i j : Fin q) : embed (Q.block i j) = P.scale * B i j :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M i j) readBlock
  have law : (q : ℂ) * (∑ r, star (B base r) * B base r * B base r) = 1 := by
    have read := (triangle base base base).symm
    simpa [physicalTriangle,P.diagonal_one] using read
  unfold reverseFacePaidScale
  simp only [map_sum,map_mul,compatible,entry,star_mul,P.scale_real]
  calc
    _ = P.scale * ((q : ℂ) * (∑ r, star (B base r) * B base r * B base r)) := by
      simp only [Finset.mul_sum,← P.scale_sq]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = P.scale := by rw [law,mul_one]

/-- The source evaluator uses original edge occurrences on the admitted
public graph, with an independent sign at each occurrence. -/
def reverseFacePublicSignedValue (x : ReverseFacePublicSource) : Q.field.K :=
  letI : DecidableEq (Fin x.1.val.vertices) := Classical.decEq _
  let g := signedSourceGraph x (Classical.choose x.1.property)
  ∑ old : Fin x.1.val.vertices → Fin q,
    ∏ e : Fin (signedSourceMixed x).edges.length,
      let v := H (old (g.src e)) (old (g.dst e))
      if reverseFacePublicSign x.1.val x.2 e then conjugate v else v

include compatible read_half in
private theorem signedValue_read (x : ReverseFacePublicSource) (valid : x.1.val.Valid) :
    letI : DecidableEq (Fin x.1.val.vertices) := Classical.decEq _
    embed (reverseFacePublicSignedValue Q conjugate H x) =
      ∑ old : Fin x.1.val.vertices → Fin q,
        ∏ e, faceEdgeSign (reverseFacePublicSign x.1.val x.2 e)
          (P.H (old ((signedSourceGraph x valid).src e)) (old ((signedSourceGraph x valid).dst e))) := by
  have entry (i j : Fin q) : embed (H i j) = P.H i j :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M i j) read_half
  simp only [reverseFacePublicSignedValue,map_sum,map_prod,faceEdgeSign]
  apply Finset.sum_congr rfl
  intro old _
  apply Finset.prod_congr rfl
  intro e _
  cases h : reverseFacePublicSign x.1.val x.2 e <;> simp [compatible,entry]

attribute [local irreducible] reverseFacePublicEmitterProgram reverseFacePaidQueryProgram

include compatible read_half triangle unitary readBlock bundle in
theorem publicPayment_atEmission (x : ReverseFacePublicSource) (valid : x.1.val.Valid)
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree x.1.val valid)
    (admitted : ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x)) (base : Fin q) :
    let out := reverseFacePublicEmitterProgram.run x
    let fees := out.2.2
    ((q : Q.field.K)/(factor : Q.field.K)) ^ fees.1 * reverseFacePublicSignedValue Q conjugate H x =
      ((reverseFacePaidScale Q conjugate base)⁻¹ ^ fees.2.1 * (factor : Q.field.K) ^ fees.2.2) *
        bareValue Q ((reverseFacePaidQueryProgram period).run ⟨out,admitted⟩) := by
  intro out fees
  let query := (reverseFacePaidQueryProgram period).run ⟨out,admitted⟩
  obtain ⟨_,weight,_,_,empty,_,paid⟩ := reverseFacePublicPaidValue_atEmission x valid even admitted
    P B triangle unitary conjugate embed compatible Q.block readBlock period factor bundle
  have entry (i j : Fin q) : embed (Q.block i j) = (P.scale • B) i j :=
    congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M i j) readBlock
  have target : embed (bareValue Q query) =
      weightedEdgeTableValue query.val (Classical.choose query.property)
        (fun _ => P.scale • B) (weight (fun _ _ => 1)) (fun _ _ => 1) := by
    simp only [bareValue,weightedEdgeTableValue,map_sum,map_prod,entry,empty,
      Finset.prod_const_one,mul_one]
  apply embed.injective
  change embed (((q : Q.field.K)/(factor : Q.field.K)) ^ fees.1 *
    reverseFacePublicSignedValue Q conjugate H x) = embed (_ * bareValue Q query)
  simp only [map_mul,map_div₀,map_pow,map_natCast,map_inv₀,
    signedValue_read Q P conjugate embed compatible H read_half x valid,
    reverseFacePaidScale_read Q P B conjugate embed compatible triangle readBlock base,target]
  simpa only [Finset.prod_const_one,mul_one] using paid (fun _ _ => 1)

abbrev Values_reverseFaceAdaptiveQuery := valueBitEncoding Q.field.toValueCodecPresentation
abbrev ReverseFaceAdaptiveQuery.Answers := (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding
open ReverseFaceAdaptiveQuery
private abbrev Input := reverseFaceChartedSourceBits
def paidBase : Fin q := ⟨0,by have := P.order_ge_two; omega⟩

/-- Apply the original paid ledger to the query issued for the same
source. The source value and the query may carry vertex marks. -/
def reverseFaceRecoveryOfPayment {Source Target : Type}
    {sourceBits : BitEncoding Source} {targetBits : BitEncoding Target}
    (emitted : Program Source ReverseFaceEmitterOutput sourceBits reverseFaceEmitterOutputBits)
    (query : Program Source Target sourceBits targetBits)
    {sourceValue : Source → Q.field.K} {targetValue : Target → Q.field.K}
    (verified : ∀ x, let fees := (emitted.run x).2.2
      ((q : Q.field.K)/(factor : Q.field.K)) ^ fees.1 * sourceValue x =
        ((reverseFacePaidScale Q conjugate (paidBase P))⁻¹ ^ fees.2.1 *
          (factor : Q.field.K) ^ fees.2.2) * targetValue (query.run x)) :
    ProgramRecovery sourceBits targetBits (Values_reverseFaceAdaptiveQuery Q) (Answers Q) sourceValue targetValue := by
  let headers := prodBitEncoding unaryNatBitEncoding unaryNatBitEncoding
  let arms := listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) boolBitEncoding)
  let body := prodBitEncoding arms reverseFaceLedgerBits
  let fees := ((projectSecond arms reverseFaceLedgerBits).comp (projectSecond headers body)).comp emitted
  let paid := fees.comp (projectFirst sourceBits (Answers Q))
  let answer := (SymPlGH.GHStatement.ghFieldAnswerToPublic Q.field).comp (projectSecond sourceBits (Answers Q))
  let sleeve : Q.field.K := (q : Q.field.K)/(factor : Q.field.K)
  let scale := reverseFacePaidScale Q conjugate (paidBase P)
  let correct := reverseFaceCorrectionProgram Q.field.toValueCodecPresentation sleeve⁻¹ scale⁻¹ (factor : Q.field.K)
  refine ⟨query,correct.comp (paid.fanout answer),?_⟩
  intro x
  have wide : (q : Q.field.K) ≠ 0 := by
    intro zero
    have mapZero := congrArg embed zero
    rw [map_natCast,map_zero] at mapZero
    exact (Nat.cast_ne_zero.mpr (show q ≠ 0 from by have := P.order_ge_two; omega)) mapZero
  change correct.run ((emitted.run x).2.2,targetValue (query.run x)) = _
  exact reverseFaceCorrection_of_cross Q.field.toValueCodecPresentation sleeve scale⁻¹ (factor : Q.field.K)
    (div_ne_zero wide (Units.ne_zero factor)) _ _ _ (verified x)

def reverseFaceProgramRecoveryOfPayment {predicate : ReverseFacePublicSource → Prop}
    (verified : ∀ x : Subtype predicate,
      let out := reverseFacePublicEmitterProgram.run x.val
      let fees := out.2.2
      ∃ admitted : ReverseFaceEmittedPlane out,
        ((q : Q.field.K)/(factor : Q.field.K)) ^ fees.1 * reverseFacePublicSignedValue Q conjugate H x.val =
          ((reverseFacePaidScale Q conjugate (paidBase P))⁻¹ ^ fees.2.1 *
            (factor : Q.field.K) ^ fees.2.2) *
            bareValue Q ((reverseFacePaidQueryProgram period).run ⟨out,admitted⟩)) :
    ProgramRecovery (reverseFacePublicSourceBits.restrict predicate) publicInputBits (Values_reverseFaceAdaptiveQuery Q) (Answers Q)
      (fun x : Subtype predicate => reverseFacePublicSignedValue Q conjugate H x.val) (bareValue Q) := by
  let input := reverseFacePublicSourceBits.restrict predicate
  let output := reverseFacePublicEmitterProgram.restrictInput (predicate := predicate)
  let issued := output.certifyOutput (fun x => (verified x).choose)
  let query := (reverseFacePaidQueryProgram period).comp issued
  exact reverseFaceRecoveryOfPayment Q P conjugate embed factor output query
    (fun x => (verified x).choose_spec)

/-- An Eulerian public input and its signed occurrence word. The degree
promise is erased from its encoding. -/
abbrev ReverseFaceEvenSource :=
  {x : ReverseFacePublicSource //
    SymPlGH.GHStatement.GraphCode.EvenDegree x.1.val (Classical.choose x.1.property)}

/-- The bit encoding of `ReverseFaceEvenSource`. -/
abbrev reverseFaceEvenSourceBits : BitEncoding ReverseFaceEvenSource :=
  reverseFacePublicSourceBits.restrict _

/-- The same paid writer and field recovery on the public Eulerian source.
The graph placement only certifies the emitted word as a legal query. -/
def reverseFaceEvenProgramRecoveryOfPlane
    (plane : ∀ x : ReverseFaceEvenSource, ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x.val)) :
    ProgramRecovery reverseFaceEvenSourceBits publicInputBits (Values_reverseFaceAdaptiveQuery Q) (Answers Q)
      (fun x : ReverseFaceEvenSource => reverseFacePublicSignedValue Q conjugate H x.val) (bareValue Q) :=
  reverseFaceProgramRecoveryOfPayment Q P conjugate embed H period factor (fun x =>
    ⟨plane x,publicPayment_atEmission Q P B conjugate embed compatible H read_half triangle unitary
      readBlock period factor bundle x.val (Classical.choose x.val.1.property) x.property (plane x) (paidBase P)⟩)

/-- The transform program of the reverse face even recovery is the paid query program applied to
    the emitted plane input. -/
@[simp] theorem reverseFaceEvenProgramRecovery_of_plane_query
    (plane : ∀ x : ReverseFaceEvenSource, ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x.val))
    (x : ReverseFaceEvenSource) :
    (reverseFaceEvenProgramRecoveryOfPlane Q P B conjugate embed compatible H read_half triangle unitary
      readBlock period factor bundle plane).transformProgram.run x =
        (reverseFacePaidQueryProgram period).run ⟨reverseFacePublicEmitterProgram.run x.val,plane x⟩ := rfl

end SymPlGH.ProjectingSpider
