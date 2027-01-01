module

public import SymPlGH.Problem.Numbered.NumberedOccurrencePath
public import SymPlGH.Problem.Ordinary.OrdinaryThetaRayOrder

/-!
# Read a theta from three numbered original paths

The two measured triples are the initial darts and the reversed
final darts. The path proof uses literal occurrence identities:
different vertex-disjoint interior paths can meet only at their
two selected end vertices.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization CirclePoleChart RadialPottsAssemblyGeometry Set unitInterval

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)

/-- Three simple directed occurrence paths with the displayed
shared endpoints give opposite orders of their actual outgoing
rays in the same drawing. -/
theorem theta_cyclicRayOrder_of_numberedPaths {x y : V} (apart : x ≠ y)
    (length : Fin 3 → ℕ) (arm : ∀ i : Fin 3, NumberedOccurrencePath G (length i+1))
    (starts : ∀ i, (arm i).vertex 0 = x)
    (ends : ∀ i, (arm i).vertex (Fin.last (length i+1)) = y)
    (separateEdges : ∀ i j, i ≠ j → ∀ a b, ((arm i).step a).1 ≠ ((arm j).step b).1)
    (sharedVertices : ∀ i j, i ≠ j → ∀ a b, (arm i).vertex a = (arm j).vertex b →
      (arm i).vertex a = x ∨ (arm i).vertex a = y)
    (rays : Dart E → Plane) (nonzero : ∀ a, rays a ≠ 0)
    (germs : ∀ a, StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (rays a))
    (p q : Plane) (pCircle : rayLength p = 1) (qCircle : rayLength q = 1)
    (pAway : ∀ i, circleRay (rays ((arm i).step 0)) ≠ p)
    (qAway : ∀ i, let final := (arm i).step (Fin.last (length i))
      circleRay (rays (final.1,!final.2)) ≠ q) :
    let a (i : Fin 3) := height p (circleRay (rays ((arm i).step 0)))
    let b (i : Fin 3) :=
      let final := (arm i).step (Fin.last (length i))
      height q (circleRay (rays (final.1,!final.2)))
    CyclicHeightOrder (a 0) (a 1) (a 2) ↔ CyclicHeightOrder (b 0) (b 2) (b 1) := by
  let path (i : Fin 3) : Path (D.point x) (D.point y) :=
    ((arm i).arc D).cast (congrArg D.point (starts i).symm) (congrArg D.point (ends i).symm)
  have simple (i : Fin 3) : Function.Injective (path i) := (arm i).arc_injective D
  have intersection (i j : Fin 3) (different : i ≠ j) (s t : I) (same : path i s = path j t) :
      path i s = D.point x ∨ path i s = D.point y := by
    have onFirst : path i s ∈ range ((arm i).arc D) := ⟨s,rfl⟩
    have onSecond : path i s ∈ range ((arm j).arc D) := ⟨t,same.symm⟩
    rw [NumberedOccurrencePath.arc_range] at onFirst onSecond
    obtain ⟨e,onEdge⟩ := mem_iUnion.mp onFirst
    obtain ⟨f,onOther⟩ := mem_iUnion.mp onSecond
    obtain ⟨v,read,onEnd,anotherEnd⟩ := NumberedOccurrencePath.different_occurrences_meet_at_endpoints
      D (separateEdges i j different e f) onEdge onOther
    have site : v = x ∨ v = y := by
      have atFirst : ∃ a, (arm i).vertex a = v := by
        rcases (arm i).step_endpoint e onEnd with source | target
        · exact ⟨e.castSucc,source⟩
        · exact ⟨e.succ,target⟩
      have atSecond : ∃ b, (arm j).vertex b = v := by
        rcases (arm j).step_endpoint f anotherEnd with source | target
        · exact ⟨f.castSucc,source⟩
        · exact ⟨f.succ,target⟩
      obtain ⟨a,first⟩ := atFirst
      obtain ⟨b,second⟩ := atSecond
      rw [← first]
      exact sharedVertices i j different a b (first.trans second.symm)
    exact site.imp (fun atX => read.trans (congrArg D.point atX)) (fun atY => read.trans (congrArg D.point atY))
  let left (i : Fin 3) := rays ((arm i).step 0)
  let right (i : Fin 3) :=
    let final := (arm i).step (Fin.last (length i))
    rays (final.1,!final.2)
  have leftGerm (i : Fin 3) : StraightGerm (path i) (D.point x) (left i) := by
    obtain ⟨ε,k,positive,speed,read⟩ := (arm i).arc_source_germ D rays germs
    refine ⟨ε,k,positive,speed,fun t first => (read t first).trans ?_⟩
    rw [starts]
  have rightGerm (i : Fin 3) : StraightGerm (path i).symm (D.point y) (right i) := by
    obtain ⟨ε,k,positive,speed,read⟩ := (arm i).arc_target_germ D rays germs
    refine ⟨ε,k,positive,speed,fun t first => (read t first).trans ?_⟩
    rw [ends]
  exact theta_cyclicRayOrder_of_paths (D.point_injective.ne apart) path simple intersection left right
    (fun _ => nonzero _) (fun _ => nonzero _) leftGerm rightGerm p q pCircle qCircle pAway qAway

end PlanarHom.MultiGraph.PlaneDrawing
