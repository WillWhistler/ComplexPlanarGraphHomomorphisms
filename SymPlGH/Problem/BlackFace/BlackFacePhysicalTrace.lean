module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalClosedScalar
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedTrace
public import SymPlGH.Source.Map.MapOrbitPortListSuccessor

/-!
# The closed face reads of the written checkerboard exterior

The selected face closes with the same ordered matrix-unit
table as each unopened face. Under a colour assignment its
contraction is the cyclic product of successive leaf overlaps.
The face positions together enumerate the original black darts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram.OrderedGadget SymPlGH.TwoSorted
open scoped BigOperators Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalTrace.map := publicBlockFaceMap input
open BlackFacePhysicalTrace
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

theorem BlackFacePhysicalTrace.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFacePhysicalTrace.face := (map input).facePermutation (oldPlane input).1
abbrev BlackFacePhysicalTrace.lengthAt (s : PublicBlackDart input) := (MapCode.orbitPortList (face input) s.val).length

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList otherBlackFaceRoots numberedCheckerboardProgram

private theorem faceRow_next (m : MapCode) (well : m.WellFormed) (seed : Fin m.dartCount)
    (i : Fin (MapCode.orbitPortList (m.facePermutation well) seed).length) :
    let row := MapCode.orbitPortList (m.facePermutation well) seed
    row.get (finRotate row.length i) = m.faceRotation (row.get i) := by
  intro row
  exact (MapCode.orbitPortList_get_rotate (m.facePermutation well) seed i).trans
    (MapCode.facePermutation_apply m well (row.get i))

/-- The cyclic successor of an actual numbered contour port
follows the original face permutation, also at the last port. -/
theorem publicCheckerboardContourAt_next (seed : PublicBlackDart input) (i : Fin (lengthAt input seed)) :
    (publicCheckerboardContourAt input success seed (finRotate (lengthAt input seed) i)).val =
      (map input).faceRotation (publicCheckerboardContourAt input success seed i).val := by
  dsimp only [publicCheckerboardContourAt]
  let contour := MapCode.orbitPortList (face input) seed.val
  change contour.get (finRotate contour.length i) = (map input).faceRotation (contour.get i)
  exact faceRow_next (map input) (oldPlane input).1 seed.val i

variable {K : Type} [Field K] {l r d : ℕ} (basis : Domain d ≃ Fin l × Fin l)
variable (seed : PublicBlackDart input)

/-- The cyclic trace table at the actual external port names. -/
def checkerboardSelectedTrace (pins : PublicCheckerboardBoundary input success seed → Domain d) : K :=
  numberedFaceTrace basis (pins ∘ (publicCheckerboardBoundaryIndex input success seed).symm)

/-- The cyclic trace table at a retained unopened face. -/
def checkerboardUnopenedTrace (f : PublicCheckerboardTrace input seed)
    (pins : Fin (publicCheckerboardTraceWidth input seed f) → Domain d) : K :=
  numberedFaceTrace basis pins

section Assignment

variable {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFacePhysicalTrace.graph := source.graph
variable (checked : (numberedCheckerboardProgram.run (numericCheckerboardTables (map (graph source)))).1 = true)
variable (root : PublicBlackDart (graph source))
variable (primal dual : Fin l → Fin r → P.field.K) (sigma : PublicBlockAssignment (graph source) l r)

def columnAt (column : Fin l → Fin r → P.field.K)
    (dart : Fin (map (graph source)).dartCount) (x : Fin l) : P.field.K :=
  (publicBlockFaceHost (graph source) dart).elim
    (fun v => if x = sigma.1 v then 1 else 0) (fun v => column x (sigma.2 v))

/-- The adjacent overlap is read at the endpoints of the
literal old black dart, in its original face orientation. -/
def checkerboardDartOverlap (dart : PublicBlackDart (graph source)) : P.field.K :=
  ∑ x : Fin l, columnAt source sigma dual dart.val x *
    columnAt source sigma primal ((map (graph source)).faceRotation dart.val) x

/-- Read the oriented overlap at one original edge occurrence.
On a negative edge the right inclusion is read in its dual. -/
def checkerboardEdgeOverlap (edge : Fin source.graph.val.edges.length) : P.field.K :=
  let valid := Classical.choose source.graph.property
  let ends := source.graph.val.edges.get edge
  let x := sigma.1 ⟨ends.1,(valid edge).1⟩
  let y := sigma.2 ⟨ends.2,(valid edge).2⟩
  if computedPublicNegativeEdge source.graph checked edge then dual x y else primal x y

/-- The overlap of a black dart is the overlap of its edge. -/
theorem checkerboardDartOverlap_eq_edge (dart : PublicBlackDart (graph source)) :
    checkerboardDartOverlap source primal dual sigma dart =
      checkerboardEdgeOverlap source checked primal dual sigma (publicBlackDartEquiv (graph source) checked dart) := by
  let e := publicBlackDartEquiv (graph source) checked dart
  let g := source.graph.val.toGraph (Classical.choose source.graph.property)
  have ends : (publicBlockFaceHost (graph source) dart.val,
      publicBlockFaceHost (graph source) ((map (graph source)).faceRotation dart.val)) =
        if dart.val.val % 2 = 1 then (g.src e,g.dst e) else (g.dst e,g.src e) :=
    publicBlockFaceHosts_endpoints (graph source) dart.val
  have sign : computedPublicNegativeEdge (graph source) checked e = decide (dart.val.val % 2 = 0) := by
    exact congrArg (fun p : PublicBlackDart (graph source) => decide (p.val.val % 2 = 0))
      ((publicBlackDartEquiv (graph source) checked).symm_apply_apply dart)
  change _ = checkerboardEdgeOverlap source checked primal dual sigma e
  unfold checkerboardDartOverlap columnAt checkerboardEdgeOverlap
  rw [sign]
  by_cases forward : dart.val.val % 2 = 1
  · have odd : ¬dart.val.val % 2 = 0 := by omega
    rw [ite_eq_left forward] at ends
    rw [(Prod.mk.inj ends).1,(Prod.mk.inj ends).2]
    simp [g,GraphCode.toGraph,odd,ite_mul]
  · have even : dart.val.val % 2 = 0 := by omega
    rw [ite_eq_right forward] at ends
    rw [(Prod.mk.inj ends).1,(Prod.mk.inj ends).2]
    simp [g,GraphCode.toGraph,even,mul_ite]

private theorem numberedOverlap_eq_dart (s : PublicBlackDart (graph source))
    (i : Fin (lengthAt (graph source) s)) :
    (∑ x : Fin l,
      columnAt source sigma dual (publicCheckerboardContourAt (graph source) checked s i).val x *
      columnAt source sigma primal (publicCheckerboardContourAt (graph source) checked s
        (finRotate (lengthAt (graph source) s) i)).val x) =
    checkerboardDartOverlap source primal dual sigma (publicCheckerboardContourAt (graph source) checked s i) := by
  rw [publicCheckerboardContourAt_next]
  rfl

/-- Closing the selected physical boundary yields the original
successive pairings without a separate supplied trace equation. -/
theorem checkerboardSelectedTrace_rankOne :
    (∑ pins : PublicCheckerboardBoundary (graph source) checked root → Domain d,
      checkerboardSelectedTrace (graph source) checked basis root pins *
        ∏ i, checkerboardPlacedLeaf source checked root basis primal dual sigma (.inl i) (pins i)) =
      ∏ i : Fin (lengthAt (graph source) root), checkerboardDartOverlap source primal dual sigma
        (publicCheckerboardContourAt (graph source) checked root i) := by
  let dart (j : Fin (lengthAt (graph source) root)) := (publicCheckerboardContourAt (graph source) checked root j).val
  let first := columnAt source sigma primal ∘ dart
  let second := columnAt source sigma dual ∘ dart
  have paired := numberedFaceTrace_rankOne_reindex
    (publicCheckerboardBoundaryIndex (graph source) checked root) basis first second
  refine paired.trans ?_
  exact Finset.prod_congr rfl (fun i _ => numberedOverlap_eq_dart source checked primal dual sigma root i)

/-- Each unopened face has exactly the original cyclic overlaps
at its own numbered occurrences. -/
theorem checkerboardUnopenedTrace_rankOne (f : PublicCheckerboardTrace (graph source) root) :
    (∑ pins : Fin (publicCheckerboardTraceWidth (graph source) root f) → Domain d,
      checkerboardUnopenedTrace (graph source) basis root f pins *
        ∏ i, checkerboardPlacedLeaf source checked root basis primal dual sigma (.inr ⟨f,i⟩) (pins i)) =
      ∏ i : Fin (publicCheckerboardTraceWidth (graph source) root f),
        checkerboardDartOverlap source primal dual sigma (publicCheckerboardContourAt (graph source) checked
          (publicCheckerboardUnopenedSeed (graph source) root f) i) := by
  let s := publicCheckerboardUnopenedSeed (graph source) root f
  let dart (j : Fin (lengthAt (graph source) s)) := (publicCheckerboardContourAt (graph source) checked s j).val
  let first := columnAt source sigma primal ∘ dart
  let second := columnAt source sigma dual ∘ dart
  refine (numberedFaceTrace_rankOne basis first second).trans ?_
  exact Finset.prod_congr rfl (fun i _ => numberedOverlap_eq_dart source checked primal dual sigma s i)

variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K)

/-- The full checkerboard trace contracts each black dart exactly
once. Every site moment and signed edge keeps its old address. -/
theorem checkerboardPlacedClosedScalar_eq_dartOverlaps :
    checkerboardPlacedClosedScalar source checked root basis primal dual leftPhase rightPhase signed
      (checkerboardUnopenedTrace (graph source) basis root)
      (checkerboardSelectedTrace (graph source) checked basis root) =
    ∑ sigma : PublicBlockAssignment (graph source) l r,
      (∏ v, checkerboardPublicMoment source leftPhase rightPhase sigma v) *
      (∏ e : PublicNegativeEdge (graph source) checked, checkerboardNegativeEdgeValue source
        (computedPublicNegativeEdge (graph source) checked) signed sigma e) *
      ∏ dart : PublicBlackDart (graph source), checkerboardDartOverlap source primal dual sigma dart := by
  unfold checkerboardPlacedClosedScalar
  apply Finset.sum_congr rfl
  intro sigma _
  simp_rw [checkerboardSelectedTrace_rankOne,checkerboardUnopenedTrace_rankOne]
  rw [mul_assoc]
  congr 1
  rw [mul_comm]
  have collect := (publicCheckerboardContourSlots (graph source) checked root).prod_comp
    (checkerboardDartOverlap source primal dual sigma)
  rw [Fintype.prod_sum_type,Fintype.prod_sigma] at collect
  exact collect

/-- The closed contraction reads each original edge exactly
once, with the original computed direction and colour pair. -/
theorem checkerboardPlacedClosedScalar_eq_edgeOverlaps :
    checkerboardPlacedClosedScalar source checked root basis primal dual leftPhase rightPhase signed
      (checkerboardUnopenedTrace (graph source) basis root)
      (checkerboardSelectedTrace (graph source) checked basis root) =
    ∑ sigma : PublicBlockAssignment (graph source) l r,
      (∏ v, checkerboardPublicMoment source leftPhase rightPhase sigma v) *
      (∏ e : PublicNegativeEdge (graph source) checked, checkerboardNegativeEdgeValue source
        (computedPublicNegativeEdge (graph source) checked) signed sigma e) *
      ∏ e : Fin source.graph.val.edges.length, checkerboardEdgeOverlap source checked primal dual sigma e := by
  rw [checkerboardPlacedClosedScalar_eq_dartOverlaps]
  apply Finset.sum_congr rfl
  intro sigma _
  simp only [checkerboardDartOverlap_eq_edge source checked primal dual sigma]
  rw [(publicBlackDartEquiv (graph source) checked).prod_comp]

end Assignment
end SymPlGH.Record
