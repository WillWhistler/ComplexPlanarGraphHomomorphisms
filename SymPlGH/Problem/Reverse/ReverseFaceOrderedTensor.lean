module

public import SymPlGH.Problem.Reverse.ReverseFacePublicEvenQuery
public import SymPlGH.Core.ProjectiveFrame

/-!
# Open tensors on the same public reverse query

All colours at the selected white visits are fixed before the site
sums. Each old field keeps its original row and every new row is
unweighted. The exact fee gives the same projective tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Reduction.Exact
open PlanarCounting.Statement SymPlGH.TwoSorted
open PlanarHom MultiGraph Kasteleyn
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open Matrix Function
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

def ReverseFaceOrderedTensor.pinRows {V : Type} {q n : ℕ}
    (ports : Fin n ↪ V) (weight : V → Fin q → ℂ) (pin : Fin n → Fin q) (v : V) (t : Fin q) : ℂ :=
  weight v t * ∏ i : Fin n, if ports i = v then (if pin i = t then 1 else 0) else 1
open ReverseFaceOrderedTensor

private theorem liftWeight_pinRows {V W : Type} {q n : ℕ}
    (left : V ↪ W) (ports : Fin n ↪ V)
    (liftWeight : (V → Fin q → ℂ) → W → Fin q → ℂ)
    (old : ∀ w v, liftWeight w (left v) = w v)
    (outside : ∀ w a t, (∀ v, left v ≠ a) → liftWeight w a t = 1)
    (weight : V → Fin q → ℂ) (pin : Fin n → Fin q) :
    liftWeight (pinRows ports weight pin) = pinRows (ports.trans left) (liftWeight weight) pin := by
  funext a t
  by_cases h : ∃ v, left v = a
  · obtain ⟨v,rfl⟩ := h
    simp only [pinRows,old,Embedding.trans_apply,left.injective.eq_iff]
  · have away (v : V) : left v ≠ a := fun e => h ⟨v,e⟩
    simp [pinRows,outside _ a t away,away]

abbrev ReverseFaceOrderedTensor.originalGraph (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid) :=
  x.val.1.val.toPlanarHomMixedCode.toMultiGraph (x.val.1.val.toPlanarHomMixedCode_valid valid)

/-- The signed source tensor, with any retained original row fields
and the stipulated colours at the marked visits. -/
def reverseFaceSignedTensor {q n : ℕ} (P : ProjectingHalf q)
    (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid)
    (ports : Fin n ↪ Fin x.val.1.val.vertices) (weight : Fin x.val.1.val.vertices → Fin q → ℂ)
    (pin : Fin n → Fin q) : ℂ :=
  letI : DecidableEq (Fin x.val.1.val.vertices) := Classical.decEq _
  ∑ old : Fin x.val.1.val.vertices → Fin q,
    (∏ e, faceEdgeSign (reverseFacePublicSign x.val.1.val x.val.2 e)
      (P.H (old ((originalGraph x valid).src e)) (old ((originalGraph x valid).dst e)))) *
      ∏ v, pinRows ports weight pin v (old v)

/-- The open pure-block tensor at the actual retained left rows. -/
def reverseFaceBlockTensor {q n : ℕ} (F : Matrix (Fin q) (Fin q) ℂ)
    (input : PlaneInput) (ports : Fin n ↪ Fin input.val.leftVertices)
    (weight : Fin input.val.leftVertices → Fin q → ℂ) (pin : Fin n → Fin q) : ℂ :=
  weightedEdgeTableValue input.val (Classical.choose input.property) (fun _ => F)
    (pinRows ports weight pin) (fun _ _ => 1)

variable {q : ℕ} (Q : Presentation q q) (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
  (conjugate : Q.field.K →+* Q.field.K) (embed : Q.field.K →+* ℂ)
  (compatible : ∀ a, embed (conjugate a) = star (embed a))
  (H : Matrix (Fin q) (Fin q) Q.field.K) (read_half : H.map embed = P.H)
  (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
  (readBlock : Matrix.map Q.block embed = P.scale • B)
  (period : ℕ) (factor : Q.field.Kˣ)
  (bundle : Matrix.map Q.block conjugate = (factor : Q.field.K) •
    (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature Q.block (fun _ => 1))

local notation "recovery" => reverseFacePublicEvenProgramRecovery Q P B conjugate embed compatible
  H read_half triangle unitary readBlock period factor bundle

abbrev ReverseFaceOrderedTensor.whiteDart (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid)
    (root : Fin (x.val.1.val.computedMap valid).dartCount) :=
  (x.val.1.val.checkerboardDartNumber valid).symm root

/-- The reverse direction of the open face comparison, with the exact
issued graph, source fields and white occurrence order. The two-port
instance compares the binary rays in the symmetric-component argument. -/
theorem exists_reverseFaceOrderedTensor_atWhiteVisits
    (x : ReverseFaceEvenSource) (valid : x.val.1.val.Valid)
    (connected : (GraphComponentCode.support x.val.1.val.toPlanarHomMixedCode).Connected)
    (root : Fin (x.val.1.val.computedMap valid).dartCount)
    (white : x.val.1.val.computedTypedBlack valid (whiteDart x valid root) = false)
    {n : ℕ} (pick : Fin n → Fin (minimalPeriod (x.val.1.val.computedCheckerboardRows valid).facePerm
      (whiteDart x valid root)))
    (ordered : StrictMono pick)
    (distinct : Injective (whiteFaceVisitVertex (R := x.val.1.val.computedCheckerboardRows valid)
      (whiteDart x valid root) ∘ pick))
    (weight : Fin x.val.1.val.vertices → Fin q → ℂ) :
    let query := (recovery).transformProgram.run x
    let ledger := (reverseFacePublicEmitterProgram.run x.val).2.2
    let payment := embed (factor : Q.field.K)
    let ports := whiteFaceSelectedPorts (R := x.val.1.val.computedCheckerboardRows valid)
      (whiteDart x valid root) pick distinct
    ∃ (left : Fin x.val.1.val.vertices ↪ Fin query.val.leftVertices)
      (paidWeight : Fin query.val.leftVertices → Fin q → ℂ),
      (∀ v, (left v).val = v.val) ∧
      (∀ v, paidWeight (left v) = weight v) ∧
      (∀ a, (∀ v, left v ≠ a) → paidWeight a = fun _ => 1) ∧
      query.HasOrderedBoundary ((ports.trans left).trans Function.Embedding.inl) ∧
      (((q : ℂ) / payment) ^ ledger.1 • reverseFaceSignedTensor P x valid ports weight =
        (P.scale⁻¹ ^ ledger.2.1 * payment ^ ledger.2.2) •
          reverseFaceBlockTensor (P.scale • B) query (ports.trans left) paidWeight) ∧
      projectiveRay ℂ (reverseFaceSignedTensor P x valid ports weight) =
        projectiveRay ℂ (reverseFaceBlockTensor (P.scale • B) query (ports.trans left) paidWeight) := by
  intro query ledger payment ports
  have plane (z : ReverseFaceEvenSource) : ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run z.val) :=
    reverseFacePublicEmitter_plane z.val (Classical.choose z.val.1.property) z.property
  obtain ⟨placed_left,placedNumbers,aperture⟩ := exists_reverseFacePublicEvenQuery_atWhiteVisits
    Q P B conjugate embed compatible H read_half triangle unitary readBlock period factor bundle
    x valid connected root white pick ordered distinct
  obtain ⟨left,paidWeight,numbers,old,_,outside,paid⟩ :=
    reverseFacePublicPaidValue_atEmission x.val valid x.property (plane x) P B triangle unitary
      conjugate embed compatible Q.block readBlock period factor bundle
  have same : left = placed_left := Embedding.ext (fun v => Fin.ext ((numbers v).trans (placedNumbers v).symm))
  refine ⟨left,paidWeight weight,numbers,old weight,fun a h => funext fun t => outside weight a t h,
    same.symm ▸ aperture,?_⟩
  let oldFactor : ℂ := ((q : ℂ) / payment) ^ ledger.1
  let newFactor : ℂ := P.scale⁻¹ ^ ledger.2.1 * payment ^ ledger.2.2
  have exactValue : oldFactor • reverseFaceSignedTensor P x valid ports weight =
      newFactor • reverseFaceBlockTensor (P.scale • B) query (ports.trans left) (paidWeight weight) := by
    funext pin
    change oldFactor * reverseFaceSignedTensor P x valid ports weight pin = newFactor * _
    have scalar := paid (pinRows ports weight pin)
    rw [liftWeight_pinRows left ports paidWeight old outside weight pin] at scalar
    exact scalar
  refine ⟨exactValue,?_⟩
  have wide : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.order_ge_two; omega)
  have paymentLive : payment ≠ 0 := (map_ne_zero embed).2 (Units.ne_zero factor)
  have oldLive : oldFactor ≠ 0 := pow_ne_zero _ (div_ne_zero wide paymentLive)
  have newLive : newFactor ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero P.scale_ne_zero))
    (pow_ne_zero _ paymentLive)
  rw [← projectiveRay_smul_nonzero ℂ oldFactor oldLive,exactValue,projectiveRay_smul_nonzero ℂ newFactor newLive]

end SymPlGH.ProjectingSpider
