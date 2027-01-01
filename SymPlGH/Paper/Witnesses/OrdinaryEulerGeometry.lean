module

public import SymPlGH.Problem.Reverse.ReverseFacePublicOrderedQuery
public import SymPlGH.Paper.Witnesses.FaceSurgeryEuler

/-!
# The Eulerian replacement on a supplied plane rotation

Lemmas 16.6 and 16.7 (the reverse construction), for Theorem 48.2. Let `R` be a genus-zero
rotation system of a connected multigraph with all degrees even, and colour its faces black and
white, with a chosen face white. The black faces are replaced by the paid fans of three-arm
columns; the resulting sorted graph is the one printed by the face emitter from the rows of
the black face walks.

* `exists_paidQuery_orderedBoundary`: the printed query keeps any strictly increasing row of
  distinct vertices of the chosen white face as an ordered boundary.
* `paidQuery_value`: the value identity of the replacement, for arbitrary weights at the old
  vertices (pin indicators included).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour Function
open PlanarHom.FinitePermutationCycles
open scoped Classical Matrix BigOperators


variable {n : ℕ} {E : Type} [Fintype E] {G : PlanarHom.MultiGraph (Fin n) E} [DecidableEq (Dart E)]

/-- A connected rotation system with `V + F = E + 2` has planar Euler measure zero. -/
theorem planarEulerMeasure_eq_zero (R : RotationRows G) (anchor : Dart E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (euler : n + count R.facePerm = Fintype.card E + 2) :
    (rotationSystem R).planarEulerMeasure = 0 := by
  let _ : Nonempty E := ⟨anchor.1⟩
  have one := componentCount_rotationSystem R anchor connected
  have vertexCount : count R.rotation = Fintype.card (Fin n) :=
    Fisher.rotation_count_of_incident R (Fisher.incident_of_connected connected)
  rw [Fintype.card_fin] at vertexCount
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  rw [card_dart_div_two, one, ← card_orbitQuotient, ← card_orbitQuotient]
  change 2 * ((1 : ℕ) : ℤ) - (count R.rotation : ℤ) - (count R.facePerm : ℤ) +
    (Fintype.card E : ℤ) = 0
  rw [vertexCount]
  omega

variable (R : RotationRows G) (black : Dart E → Bool)
  [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
  (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)
  (contrasts : ∀ a, black (reversePerm E a) = !black a)
  {nc m : ℕ} (orbit : Fin nc ≃ DisplacedBlackOrbit (R.rotation * reversePerm E) black)
  (visit : DisplacedBlackVisit (R.rotation * reversePerm E) black ≃ Fin m)
  (negative : E → Bool)

/-- The rows of the black face walks of `R`, in the order of `orbit`. -/
abbrev paidRows : ReverseFaceEmitterInput :=
  reverseFaceTypedRows orbit visit (reverseBlackFaceSign R black stable negative)
    (reverseBlackFaceArrival (R := R) black stable)

/-- The face emitter's output on those rows. -/
abbrev paidOut : ReverseFaceEmitterOutput :=
  reverseFaceEmit (paidRows R black stable orbit visit negative)

/-- The incidence read of the emitted graph. -/
abbrev paidRead :=
  reverseFaceEmitRead orbit visit (reverseBlackFaceSign R black stable negative)
    (reverseBlackFaceArrival (R := R) black stable)

/-- **The replacement keeps the chosen white face as an ordered boundary**: for distinct
vertices met at strictly increasing positions of the walk around a white face, the printed
query has a drawing with these vertices in order on its boundary axis. -/
theorem exists_paidQuery_orderedBoundary (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (root : Dart E) (euler : n + count R.facePerm = Fintype.card E + 2)
    (white : black root = false)
    {p : ℕ} (pick : Fin p → Fin (minimalPeriod (R.rotation * reversePerm E) root))
    (ordered : StrictMono pick)
    (distinct : Injective (whiteFaceVisitVertex (R := R) root ∘ pick)) (period : ℕ) :
    let ports := whiteFaceSelectedPorts (R := R) root pick distinct
    let read := paidRead R black stable orbit visit negative
    ∃ D : PlaneDrawing (reversePaidFaceGraph (reverseBlackFaceSign R black stable negative)
        (reverseBlackFaceArrival (R := R) black stable)).graph,
      ((read.flagged D).replicateEdges 1 (period-1)).HasOrderedBoundary
        ((ports.trans (Function.Embedding.inl.trans read.left.toEmbedding)).trans
          Function.Embedding.inl) := by
  intro ports read
  let _ : Nonempty E := ⟨root.1⟩
  have plane := planarEulerMeasure_eq_zero R root connected euler
  obtain ⟨d, M, same, forward⟩ := exists_forwardPolygonalDrawing_of_connected_rotation R plane
      connected
  have pre := M.drawing.support_isPreconnected_of_connected (G.dartPair root).1 connected
  obtain ⟨draw⟩ := M.exists_reverseBlackFaceDrawing_atWhitePorts black stable d same forward pre
    root white pick ordered distinct
  let paid := reversePaidFaceDrawing (reverseBlackFaceSign R black stable negative)
    (reverseBlackFaceArrival (R := R) black stable) draw
  refine ⟨paid.drawing, ?_⟩
  exact (read.flagged_ordered paid).replicateEdgeOccurrences (read.flagged paid.drawing).val.1
    (fun e => if (read.flagged paid.drawing).flag e then period-1 else 1)

include contrasts in
/-- **The value of the replacement** on any placement of the printed query: the old weighted
value, with one core entry per old edge, equals the weighted value of the query with the block
`Λ = P.scale • B`, up to the counted scalars of the emitter. -/
theorem paidQuery_value {q : ℕ} (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
    (period : ℕ) (payment : ℂ) (live : payment ≠ 0)
    (bundle : ∀ i j, star ((P.scale • B) i j) = payment * ((P.scale • B) i j) ^ (period-1))
    (D : PlaneDrawing (reversePaidFaceGraph (reverseBlackFaceSign R black stable negative)
        (reverseBlackFaceArrival (R := R) black stable)).graph)
    (weight : Fin n → Fin q → ℂ) :
    let read := paidRead R black stable orbit visit negative
    let ledger := (paidOut R black stable orbit visit negative).2.2
    let query := (read.flagged D).replicateEdges 1 (period-1)
    ((q : ℂ)/payment) ^ ledger.1 *
      (∑ old : Fin n → Fin q,
        (∏ e, faceEdgeSign (negative e) (P.H (old (G.src e)) (old (G.dst e)))) *
          ∏ v, weight v (old v)) =
      (P.scale⁻¹ ^ ledger.2.1 * payment ^ ledger.2.2) *
        weightedEdgeTableValue query.val (Classical.choose query.property) (fun _ => P.scale • B)
          (read.weights weight) (fun _ _ => 1) := by
  intro read ledger query
  have paid := MeasuredPlaneDrawing.reverseBlackFaceValue_cross_mul R P B triangle unitary
    period payment live bundle black stable contrasts negative weight
  have sleeves : ledger.1 = Fintype.card (DisplacedBlackVisit
      (R.rotation * reversePerm E) black) := by
    change (reverseFaceEmit (paidRows R black stable orbit visit negative)).2.2.1 = _
    rw [reverseFaceEmit_ledger]
  rw [sleeves, ← reverseFaceEmit_charge P payment orbit visit
    (reverseBlackFaceSign R black stable negative) (reverseBlackFaceArrival (R := R) black stable)]
  convert paid.trans (congrArg (reversePaidFaceCharge (reverseBlackFaceSign R black stable negative)
    P payment * ·) (read.value D (P.scale • B) period weight).symm)

end SymPlGH.Paper.Witnesses
