module

public import SymPlGH.Problem.Measured.MeasuredDisplacedFaceBoundary

/-!
# Original corner access to the same displaced walks

Each radial lead reaches the middle of its own corner arc on the one
displaced drawing. Different visits have disjoint positive leads, even
where they depart from the same original vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart
open Set unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

abbrev faceBoundarySteps (R : RotationRows G) := alternatingBoundaryStep (R.rotation * reversePerm E)

omit [Fintype V] [Fintype E] in
/-- Build the radial access on the exact supplied face drawing and
retain the affine parameter of each lead. -/
theorem exists_displacedFaceAccess (M : MeasuredPlaneDrawing R)
    (A : PlaneDrawing (permutationArrows (faceBoundarySteps R))) {ρ δ : ℝ}
    (positive : 0 < ρ) (room : ρ < δ)
    (stripOutside : ∀ (a : Dart E) (t : I) (v : V), Inside t →
      ρ < rayLength (A.curve (a,false) t-M.drawing.point v))
    (onCircle : ∀ (a : Dart E) (t : I),
      rayLength (A.curve (a,true) t-M.drawing.point (G.dartPair ((reversePerm E) a)).1) = ρ)
    (oldRay : ∀ (a : Dart E) (t : I) (b : PolygonalDrawing.TwoSidedStripData.HostDart G
        (G.dartPair ((reversePerm E) a)).1),
      circleRay (A.curve (a,true) t-M.drawing.point (G.dartPair ((reversePerm E) a)).1) ≠ M.ray b.val)
    (disks : Pairwise (fun v w => Disjoint (Metric.closedBall (M.drawing.point v) δ)
      (Metric.closedBall (M.drawing.point w) δ)))
    (localRay : ∀ (v : V) (p : Plane), rayLength (p-M.drawing.point v) < δ →
      (p ∈ M.drawing.support ↔ p = M.drawing.point v ∨
        ∃ a : Dart E, (G.dartPair a).1 = v ∧ circleRay (p-M.drawing.point v) = M.ray a)) :
    let arrive (a : Dart E) := M.drawing.point (G.dartPair ((reversePerm E) a)).1
    ∃ lead : ∀ a : Dart E, Path (arrive a) (A.curve (a,true) PlaneDrawing.half),
      (∀ a t, Inside t → lead a t ∉ (M.drawing.support ∪ A.support)) ∧
      (∀ a, Function.Injective (lead a)) ∧
      Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) ∧
      ∀ a (t : I), lead a t = arrive a + (t : ℝ) • (A.curve (a,true) PlaneDrawing.half-arrive a) := by
  let vertex (a : Dart E) := (G.dartPair ((reversePerm E) a)).1
  let centre (a : Dart E) := M.drawing.point (vertex a)
  let tip (a : Dart E) := A.curve (a,true) PlaneDrawing.half
  let dir (a : Dart E) := circleRay (tip a-centre a)
  have reach (a : Dart E) : rayLength (tip a-centre a) = ρ := onCircle a _
  have direction (a : Dart E) : tip a-centre a = ρ • dir a := by
    have nonzero : tip a-centre a ≠ 0 := by
      intro zero
      have impossible := reach a
      rw [zero,show rayLength (0 : Plane) = 0 by norm_num [rayLength]] at impossible
      exact positive.ne' impossible.symm
    change tip a-centre a = ρ • circleRay (tip a-centre a)
    rw [← reach a,rayLength_smul_circleRay nonzero]
  have unit (a : Dart E) : rayLength (dir a) = 1 := by
    have measured := reach a
    rw [direction,rayLength_smul,abs_of_pos positive] at measured
    exact (mul_left_cancel₀ positive.ne' (measured.trans (mul_one ρ).symm))
  let lead (a : Dart E) : Path (centre a) (tip a) := {
    toFun := fun t => centre a + ((t : ℝ)*ρ) • dir a
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by
      change centre a + ((1 : ℝ)*ρ) • dir a = tip a
      rw [one_mul,← direction,add_sub_cancel] }
  have radius (a : Dart E) (t : I) : rayLength (lead a t-centre a) = (t : ℝ)*ρ := by
    change rayLength (centre a + ((t : ℝ)*ρ) • dir a-centre a) = _
    rw [add_sub_cancel_left,rayLength_smul,abs_of_nonneg (mul_nonneg t.property.1 positive.le),
      unit,mul_one]
  have readRay (a : Dart E) {t : I} (live : 0 < (t : ℝ)) : circleRay (lead a t-centre a) = dir a := by
    change circleRay (centre a + ((t : ℝ)*ρ) • dir a-centre a) = _
    rw [add_sub_cancel_left,circleRay_smul_of_unit _ (mul_pos live positive) (unit a)]
  have tipDistinct : Function.Injective tip := by
    intro a b same
    exact congrArg Prod.fst (A.interior_injective (a,true) (b,true) _ _
      PlaneDrawing.half_inside PlaneDrawing.half_inside same).1
  have lower (t : I) : (t : ℝ)*ρ ≤ ρ := mul_le_of_le_one_left positive.le t.property.2
  have inDisk (a : Dart E) (t : I) : lead a t ∈ Metric.closedBall (centre a) δ := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    refine (norm_le_rayLength _).trans ?_
    rw [radius]
    exact (lower t).trans room.le
  have tipRead (a : Dart E) : tip a = centre a + ρ • dir a :=
    (sub_eq_iff_eq_add.mp (direction a)).trans (add_comm _ _)
  have coreClear (a : Dart E) (t : I) (live : 0 < (t : ℝ)) : lead a t ∉ M.drawing.support := by
    intro onOld
    have near : rayLength (lead a t-centre a) < δ := (radius a t).trans_lt ((lower t).trans_lt room)
    rcases (localRay (vertex a) (lead a t) near).mp onOld with onCentre | ⟨b,owner,ray⟩
    · have value := radius a t
      change lead a t = centre a at onCentre
      rw [onCentre,sub_self,show rayLength (0 : Plane) = 0 by norm_num [rayLength]] at value
      exact (mul_pos live positive).ne' value.symm
    · change circleRay (lead a t-centre a) = M.ray b at ray
      rw [readRay a live] at ray
      exact oldRay a PlaneDrawing.half ⟨b,owner⟩ ray
  have boundaryClear (a : Dart E) (t : I) (inside : Inside t) : lead a t ∉ A.support := by
    have short : rayLength (lead a t-centre a) < ρ :=
      (radius a t).trans_lt (mul_lt_of_lt_one_left positive inside.2)
    have noCurve (b : Dart E × Bool) (u : I) : A.curve b u ≠ lead a t := by
      intro same
      rcases b with ⟨b,bit⟩
      have boundaryDisk (c : V) (rad : rayLength (lead a t-M.drawing.point c) = ρ) : False := by
        have on : lead a t ∈ Metric.closedBall (M.drawing.point c) δ := by
          apply Metric.mem_closedBall.mpr
          rw [dist_eq_norm]
          exact (norm_le_rayLength _).trans (rad.trans_le room.le)
        have equal : c = vertex a := by
          by_contra apart
          exact Set.disjoint_left.mp (disks apart) on (inDisk a t)
        subst c
        exact short.ne rad
      cases bit
      · by_cases first : u = 0
        · subst u
          have incidence := A.curve_one ((R.rotation * reversePerm E).symm b,true)
          have start := A.curve_zero (b,false)
          change A.curve (_,true) 1 = A.point (faceBoundarySteps R (_,true)) at incidence
          rw [alternatingBoundaryStep_corner,Equiv.apply_symm_apply] at incidence
          change A.curve (b,false) 0 = A.point (b,false) at start
          have hit := (incidence.trans start.symm).trans same
          have rad := onCircle ((R.rotation * reversePerm E).symm b) 1
          rw [hit] at rad
          exact boundaryDisk _ rad
        · by_cases last : u = 1
          · subst u
            have arrives := A.curve_one (b,false)
            have leaves := A.curve_zero (b,true)
            change A.curve (b,false) 1 = A.point (b,true) at arrives
            change A.curve (b,true) 0 = A.point (b,true) at leaves
            have hit := (leaves.trans arrives.symm).trans same
            have rad := onCircle b 0
            rw [hit] at rad
            exact boundaryDisk _ rad
          · have large := stripOutside b u (vertex a) (PlaneDrawing.inside_of_ne_endpoints first last)
            rw [same] at large
            exact (lt_asymm short large)
      · have rad := onCircle b u
        rw [same] at rad
        exact boundaryDisk _ rad
    rintro (⟨b,atPoint⟩ | inCurve)
    · exact noCurve b 0 ((A.curve_zero b).trans atPoint)
    · obtain ⟨b,u,equal⟩ := Set.mem_iUnion.mp inCurve
      exact noCurve b u equal
  refine ⟨lead,fun a t inside => ?_,?_,?_,?_⟩
  · rintro (old | boundary)
    · exact coreClear a t inside.1 old
    · exact boundaryClear a t inside boundary
  · intro a s t same
    have measure := congrArg (fun p : Plane => rayLength (p-centre a)) same
    rw [radius a s,radius a t] at measure
    exact Subtype.ext (mul_right_cancel₀ positive.ne' measure)
  · intro a b different
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,samePoint⟩
    have sameVertex : vertex a = vertex b := by
      by_contra sep
      exact Set.disjoint_left.mp (disks sep) (inDisk a s) (samePoint ▸ inDisk b t)
    have sameCentre : centre a = centre b := congrArg M.drawing.point sameVertex
    have sameDirection : dir a = dir b := by
      rw [← readRay a hs.1,← readRay b ht.1,← samePoint,sameCentre]
    exact different (tipDistinct (by rw [tipRead a,tipRead b,sameCentre,sameDirection]))

  · intro a t
    change centre a + ((t : ℝ)*ρ) • dir a = centre a + (t : ℝ) • (tip a-centre a)
    rw [direction,smul_smul]

/-- The actual sector leads, fixed on the original vertices and ending
at distinct named corners on the very same displaced boundary. -/
theorem exists_displacedFaceBoundary_withAccessAndAffine (M : MeasuredPlaneDrawing R)
    (d : PolygonalDrawing G) (same : d.drawing = M.drawing)
    (forward : ∀ v, (M.row v).Forward) :
    ∃ A : PlaneDrawing (permutationArrows (faceBoundarySteps R)),
      Disjoint A.support M.drawing.support ∧
      let arrive (a : Dart E) := M.drawing.point (G.dartPair ((reversePerm E) a)).1
      ∃ lead : ∀ a : Dart E, Path (arrive a) (A.curve (a,true) PlaneDrawing.half),
        (∀ a t, Inside t → lead a t ∉ (M.drawing.support ∪ A.support)) ∧
        (∀ a, Function.Injective (lead a)) ∧
        Pairwise (fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) ∧
        ∀ a (t : I), lead a t = arrive a + (t : ℝ) • (A.curve (a,true) PlaneDrawing.half-arrive a) := by
  obtain ⟨ρ,positive,A,offSource,stripOutside,onCircle,oldRay,δ,room,disks,localRay⟩ :=
    M.exists_displacedFaceBoundary d same forward
  obtain ⟨lead,clear,simple,separate,affine⟩ :=
    M.exists_displacedFaceAccess A positive room stripOutside onCircle oldRay disks localRay
  exact ⟨A,offSource,lead,clear,simple,separate,affine⟩

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
