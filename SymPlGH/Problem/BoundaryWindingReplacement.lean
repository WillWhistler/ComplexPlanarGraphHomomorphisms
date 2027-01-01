module

public import SymPlGH.Problem.BoundaryPathWinding

/-!
# Winding when one segment of a loop changes inside a disk

The changing part is joined to its replacement inside the
complement of the fixed probe. The other part and both join
points remain fixed.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval

variable {a b z : Plane}

/-- Winding of the given based loop about a point off its image. -/
def windingOfLoop (P : Path a a) (z : Plane) (away : z ∉ range P) : ℤ :=
  boundaryPathWinding P.toContinuousMap (P.target.trans P.source.symm) z away

/-- The winding number of a loop depends only on the loop. -/
theorem windingOfLoop_congr {L S : Path a a} (same : L = S)
    (left : z ∉ range L) (right : z ∉ range S) :
    windingOfLoop L z left = windingOfLoop S z right := by
  cases same
  rfl

private abbrev Off (z : Plane) := {p : Plane // p ≠ z}

private def offPath {z : Plane} (P : Path a b) (away : ∀ t, P t ≠ z) :
    Path (⟨a,fun eq => away 0 (P.source.trans eq)⟩ : Off z)
      (⟨b,fun eq => away 1 (P.target.trans eq)⟩ : Off z) where
  toFun t := ⟨P t,away t⟩
  continuous_toFun := P.continuous.subtype_mk away
  source' := Subtype.ext P.source
  target' := Subtype.ext P.target

private def pathFit (H : Plane ≃ₜ Plane) (L S : Path a b) (s t : I) : Plane :=
  H ((1-(s : ℝ)) • H.symm (L t) + (s : ℝ) • H.symm (S t))

private theorem pathFit_inside (H : Plane ≃ₜ Plane) (L S : Path a b)
    (left : ∀ t, L t ∈ homeomorphicClosedDisk H) (right : ∀ t, S t ∈ homeomorphicClosedDisk H)
    (s t : I) : pathFit H L S s t ∈ homeomorphicClosedDisk H := by
  have coords (x : Plane) (inside : x ∈ homeomorphicClosedDisk H) :
      H.symm x ∈ closedBall (0 : Plane) 1 := by
    obtain ⟨u,here,rfl⟩ := inside
    rwa [Homeomorph.symm_apply_apply]
  refine ⟨_,(convex_closedBall (0 : Plane) 1) (coords _ (left t)) (coords _ (right t))
    (sub_nonneg.mpr s.prop.2) s.prop.1 (by ring),rfl⟩

private def offPathHomotopy (H : Plane ≃ₜ Plane) (L S : Path a b)
    (left : ∀ t, L t ∈ homeomorphicClosedDisk H) (right : ∀ t, S t ∈ homeomorphicClosedDisk H)
    (out : z ∉ homeomorphicClosedDisk H) :
    (offPath (z := z) L (fun t hit => out (hit ▸ left t)) : Path (_ : Off z) _).Homotopy
      (offPath (z := z) S (fun t hit => out (hit ▸ right t))) where
  toFun st := ⟨pathFit H L S st.1 st.2,fun hit => out (hit ▸ pathFit_inside H L S left right st.1 st.2)⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun st : I × I => pathFit H L S st.1 st.2)
    unfold pathFit
    fun_prop
  map_zero_left t := by
    apply Subtype.ext
    change pathFit H L S 0 t = L t
    simp [pathFit]
  map_one_left t := by
    apply Subtype.ext
    change pathFit H L S 1 t = S t
    simp [pathFit]
  prop' s t ht := by
    apply Subtype.ext
    rcases ht with first | last
    · rw [show t = 0 from first]
      change pathFit H L S s 0 = L 0
      simp [pathFit,← add_smul]
    · rw [show t = 1 from last]
      change pathFit H L S s 1 = L 1
      simp [pathFit,← add_smul]

private def offInclusion (z : Plane) : C(Off z, Plane) := ⟨Subtype.val,continuous_subtypeVal⟩

private theorem windingOfLoop_eq_of_offHomotopy {p : Off z} (L S : Path p p)
    (h : L.Homotopy S) (offL : z ∉ range (L.map (offInclusion z).continuous))
    (offS : z ∉ range (S.map (offInclusion z).continuous)) :
    windingOfLoop (L.map (offInclusion z).continuous) z offL =
      windingOfLoop (S.map (offInclusion z).continuous) z offS := by
  let family : C(I × I,Plane) := (offInclusion z).comp h.toHomotopy.toContinuousMap
  apply boundaryPathWinding_eq_of_loopFamily _ _ _ _ z offL offS family
  · intro t
    change (h (0,t)).val = (L t).val
    exact congrArg Subtype.val (h.map_zero_left t)
  · intro t
    change (h (1,t)).val = (S t).val
    exact congrArg Subtype.val (h.map_one_left t)
  · intro s
    change (h (s,1)).val = (h (s,0)).val
    rw [h.source,h.target]
  · exact fun st => (h st).property

/-- Change the middle path inside a disk missing the probe. The
first and last paths keep their original placements. -/
theorem windingOfLoop_replaceMiddle {p q r : Plane} (H : Plane ≃ₜ Plane)
    (L : Path p q) (M N : Path q r) (R : Path r p)
    (old : ∀ t, M t ∈ homeomorphicClosedDisk H) (replacement : ∀ t, N t ∈ homeomorphicClosedDisk H)
    (out : z ∉ homeomorphicClosedDisk H) (leftOff : ∀ t, L t ≠ z) (rightOff : ∀ t, R t ≠ z)
    (before : z ∉ range ((L.trans M).trans R)) (after : z ∉ range ((L.trans N).trans R)) :
    windingOfLoop ((L.trans M).trans R) z before = windingOfLoop ((L.trans N).trans R) z after := by
  let l := offPath L leftOff
  let m := offPath (z := z) M (fun t hit => out (hit ▸ old t))
  let n := offPath (z := z) N (fun t hit => out (hit ▸ replacement t))
  let r := offPath R rightOff
  have source : ((l.trans m).trans r).map (offInclusion z).continuous = (L.trans M).trans R := by
    rw [Path.map_trans,Path.map_trans]
    rfl
  have target : ((l.trans n).trans r).map (offInclusion z).continuous = (L.trans N).trans R := by
    rw [Path.map_trans,Path.map_trans]
    rfl
  have pull := windingOfLoop_eq_of_offHomotopy ((l.trans m).trans r) ((l.trans n).trans r)
    (((Path.Homotopy.refl l).hcomp (offPathHomotopy H M N old replacement out)).hcomp (.refl r))
    (source.symm ▸ before) (target.symm ▸ after)
  exact (windingOfLoop_congr source _ _).symm.trans (pull.trans (windingOfLoop_congr target _ _))

end PlanarHom.MultiGraph
