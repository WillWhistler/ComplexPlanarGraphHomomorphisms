module

public import SymPlGH.Problem.Public.PublicCheckerboardExterior
public import SymPlGH.Problem.SubdividedForwardRotation
public import SymPlGH.Problem.PolygonalUnsubdivide
public import SymPlGH.Problem.PolygonalGermPreservation

/-!
# The public rotation on one polygonal drawing

First realize the actual inherited rotation on the loopless edge
subdivision, then polygonalize along every measured ray. Suppression
joins the two polygonal halves and preserves both directed endpoint
rays, including the two different darts of an original loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization CirclePoleChart
open SymPlGH.Source SymPlGH.Bridge.RotationContour

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} {G : MultiGraph V E}
variable [DecidableEq (Dart E)] [DecidableEq (Dart (E × Bool))] (R : RotationRows G)

private theorem finCongr_finRotate {m n : ℕ} (same : m = n) (i : Fin m) :
    finCongr same (finRotate m i) = finRotate n (finCongr same i) := by subst n; rfl

private theorem exists_originalForwardRows
    (D : MeasuredPlaneDrawing (G.subdivideRows R)) (forward : ∀ v, (D.row v).Forward) (v : V) :
    ∃ row : MeasuredRotationRow R (D.dartHeight ∘ subdivideOriginalArm) v, row.Forward := by
  let row := D.row (.inl v)
  have width : (R.row v).length = ((G.subdivideRows R).row (.inl v)).length := by
    change (R.row v).length = ((R.row v).map subdivideOriginalArm).length
    simp only [List.length_map]
  let place := finCongr width
  let rank := (place.trans row.rank).trans place.symm
  let sorted := row.sorted ∘ place
  have same (i : Fin (R.row v).length) :
      ((G.subdivideRows R).row (.inl v)).get (place i) = subdivideOriginalArm ((R.row v).get i) := by
    let j : Fin ((R.row v).map subdivideOriginalArm).length :=
      ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    change ((R.row v).map subdivideOriginalArm).get j = _
    simp only [List.get_eq_getElem,List.getElem_map,j]
  have read (i : Fin (R.row v).length) : sorted (rank i) = (D.dartHeight ∘ subdivideOriginalArm) ((R.row v).get i) := by
    change row.sorted (place (place.symm (row.rank (place i)))) = _
    rw [Equiv.apply_symm_apply,row.reads,same]
    rfl
  have direct : Function.Semiconj rank (finRotate _) (finRotate _) := by
    intro i
    change place.symm (row.rank (place (finRotate _ i))) = finRotate _ (place.symm (row.rank (place i)))
    change finCongr width.symm (row.rank (finCongr width (finRotate _ i))) =
      finRotate _ (finCongr width.symm (row.rank (finCongr width i)))
    rw [finCongr_finRotate,forward (.inl v) (place i),finCongr_finRotate]
  exact ⟨⟨rank,sorted,(fun _ _ lt => row.increasing lt),read,Or.inl direct⟩,direct⟩

/-- A connected edgeful planar rotation admits a single polygonal
drawing measuring every original cyclic row forward. -/
theorem exists_forwardPolygonalDrawing_of_connected_rotation [Fintype V] [Fintype E] [Nonempty E]
    (plane : (rotationSystem R).planarEulerMeasure = 0)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ (P : PolygonalDrawing G) (M : MeasuredPlaneDrawing R),
      P.drawing = M.drawing ∧ (∀ v, (M.row v).Forward) := by
  classical
  obtain ⟨D,forward⟩ := exists_forwardMeasuredSubdivision R plane connected
  obtain ⟨P,_,germs⟩ := D.drawing.exists_polygonalDrawing_along_germs subdivide_nonloop D.ray D.germ
  let Q := P.unsubdivide
  have results (v : V) :
      ∃ row : MeasuredRotationRow R
        (fun a => height (D.pole (.inl (G.dartPair a).1)) (D.ray (subdivideOriginalArm a))) v, row.Forward := by
    have equal : D.dartHeight ∘ subdivideOriginalArm =
        (fun a => height (D.pole (.inl (G.dartPair a).1)) (D.ray (subdivideOriginalArm a))) := by
      funext a
      change height (D.pole ((G.subdivide.dartPair (subdivideOriginalArm a)).1)) _ = _
      rw [subdivideOriginalArm_tail]
    rw [← equal]
    exact exists_originalForwardRows R D forward v
  choose rows order using results
  let M : MeasuredPlaneDrawing R :=
    { drawing := Q.drawing
      ray := D.ray ∘ subdivideOriginalArm
      pole := D.pole ∘ Sum.inl
      unit := fun a => D.unit (subdivideOriginalArm a)
      away := fun a => by
        have clear := D.away (subdivideOriginalArm a)
        rwa [subdivideOriginalArm_tail] at clear
      germ := fun a => by
        apply P.unsubdivide_straightGerm a
        have read := germs (subdivideOriginalArm a)
        rwa [subdivideOriginalArm_tail] at read
      poleCircle := fun v => D.poleCircle (.inl v)
      row := rows }
  exact ⟨Q,M,rfl,order⟩

end SymPlGH.Bridge.RotationWheel

namespace PlanarCounting.Statement

open PlanarHom MultiGraph Kasteleyn
open SymPlGH.Bridge.RotationWheel
open scoped Classical

/-- Realize precisely the public numbered rotation on the original
graph. The named dart supplies edgefulness, and the input supplies
planarity and its connected support. -/
theorem exists_publicForwardPolygonalDrawing (input : PlaneGraphInput) (valid : input.val.Valid)
    (connected : (GraphComponentCode.support input.val.toPlanarHomMixedCode).Connected)
    (dart : Fin (input.val.computedMap valid).dartCount) :
    let G := input.val.toPlanarHomMixedCode.toMultiGraph (input.val.toPlanarHomMixedCode_valid valid)
    ∃ (P : PolygonalDrawing G) (M : MeasuredPlaneDrawing (input.val.computedCheckerboardRows valid)),
      P.drawing = M.drawing ∧ (∀ v, (M.row v).Forward) := by
  let mixed := input.val.toPlanarHomMixedCode
  let good := input.val.toPlanarHomMixedCode_valid valid
  let G := mixed.toMultiGraph good
  let original := (input.val.checkerboardDartNumber valid).symm dart
  let : Nonempty (Fin mixed.edges.length) := ⟨original.1⟩
  have across (u v : Fin mixed.vertices) : G.componentSetoid Finset.univ u v :=
    (GraphComponentCode.componentSetoid_univ_iff_reach mixed good u v).2
      ((GraphComponentCode.support_reachable_iff mixed good u v).1 (connected u v))
  exact exists_forwardPolygonalDrawing_of_connected_rotation (input.val.computedCheckerboardRows valid)
    (input.val.computedCheckerboardRows_planarEulerMeasure valid (Classical.choose_spec input.property)) across

end PlanarCounting.Statement
