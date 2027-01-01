module

public import SymPlGH.Problem.Rooted.RootedConeDrawing
public import PlanarHom.PolygonalFaceAccess

/-!
# A free cone at a polygonal vertex

A finite polygonal drawing excludes finitely many slopes through a
vertex. The other segments and vertices have a positive distance
from it. This gives room for attaching a rooted drawing.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open scoped Convex

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing

/-- Translate the apex and shear the vertical cone to a chosen slope. -/
def rootConeShift (centre : Plane) (slope : ℝ) : C(Plane,Plane) :=
  ⟨fun z => (centre.1 + z.1 + slope*z.2, centre.2 + z.2),by fun_prop⟩

/-- The root cone shift by zero is the centre. -/
@[simp] theorem rootConeShift_zero (centre : Plane) (slope : ℝ) :
    rootConeShift centre slope 0 = centre := by
  ext <;> simp [rootConeShift]

/-- The root cone shift is injective. -/
theorem rootConeShift_injective (centre : Plane) (slope : ℝ) :
    Function.Injective (rootConeShift centre slope) := by
  intro x y eq
  have yy := congrArg Prod.snd eq
  have xx := congrArg Prod.fst eq
  change centre.2 + x.2 = centre.2 + y.2 at yy
  change centre.1 + x.1 + slope*x.2 = centre.1 + y.1 + slope*y.2 at xx
  have vertical := add_left_cancel yy
  rw [vertical] at xx
  exact Prod.ext (add_left_cancel (add_right_cancel xx)) vertical

/-- For a centre in the closed upper half-plane, the root cone shift of a point of positive height
    has positive height. -/
theorem rootConeShift_height_pos (centre : Plane) (slope : ℝ) (upper : 0 ≤ centre.2)
    {z : Plane} (positive : 0 < z.2) : 0 < (rootConeShift centre slope z).2 :=
  add_pos_of_nonneg_of_pos upper positive

private def slopeFrom (centre z : Plane) : ℝ := (z.1-centre.1)/(z.2-centre.2)

private theorem slopeFrom_eq_of_segment {centre endpoint z : Plane}
    (inSegment : z ∈ [centre -[ℝ] endpoint]) (positive : 0 < z.2 - centre.2) :
    slopeFrom centre z = slopeFrom centre endpoint := by
  rw [segment_eq_image_lineMap] at inSegment
  obtain ⟨t,_,rfl⟩ := inSegment
  have left : (AffineMap.lineMap centre endpoint t).1 - centre.1 = t*(endpoint.1-centre.1) := by
    simp [AffineMap.lineMap_apply_module]; ring
  have right : (AffineMap.lineMap centre endpoint t).2 - centre.2 = t*(endpoint.2-centre.2) := by
    simp [AffineMap.lineMap_apply_module]; ring
  have live : t ≠ 0 := by
    intro hz
    rw [right,hz,zero_mul] at positive
    exact (lt_irrefl _) positive
  unfold slopeFrom
  rw [left,right,mul_div_mul_left _ _ live]

private theorem dist_rootConeShift_bound (centre : Plane) (slope radius : ℝ) {z : Plane}
    (near : dist z 0 < radius) : dist (rootConeShift centre slope z) centre < (1+|slope|)*radius := by
  have coords : |z.1| < radius ∧ |z.2| < radius := by
    simpa only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_lt_iff] using near
  have positive : 0 < radius := lt_of_le_of_lt (abs_nonneg _) coords.2
  have first : |z.1+slope*z.2| < (1+|slope|)*radius := calc
    _ ≤ |z.1| + |slope*z.2| := abs_add_le _ _
    _ = |z.1| + |slope| * |z.2| := by rw [abs_mul]
    _ < radius + |slope| * radius :=
      add_lt_add_of_lt_of_le coords.1 (mul_le_mul_of_nonneg_left coords.2.le (abs_nonneg _))
    _ = _ := by ring
  have second : |z.2| < (1+|slope|)*radius := by
    apply coords.2.trans_le
    nlinarith [mul_nonneg (abs_nonneg slope) positive.le]
  have dx : (rootConeShift centre slope z).1-centre.1 = z.1+slope*z.2 := by
    change centre.1+z.1+slope*z.2-centre.1 = _
    ring
  have dy : (rootConeShift centre slope z).2-centre.2 = z.2 := by
    change centre.2+z.2-centre.2 = _
    ring
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,dx,dy]
  exact max_lt first second

/-- A sufficiently small, narrow cone can avoid the original support
at every point other than its apex. -/
theorem PolygonalDrawing.exists_freeRootCone {V E : Type} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : PolygonalDrawing G) (v : V) :
    ∃ slope width radius : ℝ, 0 < width ∧ 0 < radius ∧
      ∀ z, InRootCone width radius z → rootConeShift (D.drawing.point v) slope z ∉ D.drawing.support := by
  let centre := D.drawing.point v
  let Seg := {s : Plane × Plane // s ∈ D.segmentSet}
  let _ : Finite Seg := D.finite_segmentSet.to_subtype
  let endpoint (s : Seg) := if s.val.1 = centre then s.val.2 else s.val.1
  let angle (s : Seg) := slopeFrom centre (endpoint s)
  obtain ⟨slope,notAngle⟩ := (Set.finite_range angle).exists_notMem
  obtain ⟨width,widthPos,below⟩ := PlaneDrawing.finite_positive_lower_bound
    (fun s : Seg => |angle s - slope|)
    (fun s => abs_pos.mpr (sub_ne_zero.mpr (fun eq => notAngle ⟨s,eq⟩)))
  have segmentClearance (s : Seg) :
      ∃ distance : ℝ, 0 < distance ∧
        (centre ∉ [s.val.1 -[ℝ] s.val.2] →
          Metric.ball centre distance ⊆ [s.val.1 -[ℝ] s.val.2]ᶜ) := by
    by_cases member : centre ∈ [s.val.1 -[ℝ] s.val.2]
    · exact ⟨1,zero_lt_one,fun absent => False.elim (absent member)⟩
    · have closed : IsClosed [s.val.1 -[ℝ] s.val.2] := by
        rw [segment_eq_image_lineMap]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      obtain ⟨dist,positive,sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ member
      exact ⟨dist,positive,fun _ => sub⟩
  choose distSeg distSegPos avoidsSeg using segmentClearance
  obtain ⟨edgeRadius,edgePos,edgeBelow⟩ := PlaneDrawing.finite_positive_lower_bound distSeg distSegPos
  obtain ⟨vertexRadius,vertexPos,vertexSeparation⟩ := D.drawing.exists_vertex_radius
  let clearance := min edgeRadius vertexRadius
  have clearancePos : 0 < clearance := lt_min edgePos vertexPos
  let radius := clearance / (1+|slope|)
  have denominator : 0 < 1+|slope| := by positivity
  refine ⟨slope,width,radius,widthPos,div_pos clearancePos denominator,?_⟩
  intro z hz support
  let q := rootConeShift centre slope z
  have close : dist q centre < clearance := by
    have bound := dist_rootConeShift_bound centre slope radius hz.2.2
    have scale : (1+|slope|)*radius = clearance := by
      dsimp [radius]
      rw [mul_comm,div_mul_cancel₀ _ denominator.ne']
    exact scale ▸ bound
  have up : 0 < q.2 - centre.2 := by
    change 0 < centre.2 + z.2 - centre.2
    linarith [hz.1]
  have direction : |slopeFrom centre q - slope| < width := by
    have term : slopeFrom centre q - slope = z.1/z.2 := by
      change (centre.1+z.1+slope*z.2-centre.1)/(centre.2+z.2-centre.2)-slope = _
      rw [show centre.2+z.2-centre.2 = z.2 by ring]
      field_simp [hz.1.ne']
      ring
    rw [term,abs_div,abs_of_pos hz.1,div_lt_iff₀ hz.1]
    exact hz.2.1
  change q ∈ D.drawing.support at support
  rcases support with ⟨w,same⟩ | edge
  · by_cases equal : w = v
    · subst w
      rw [← same,sub_self] at up
      exact (lt_irrefl _) up
    · have far := D.drawing.radius_vertex_separation vertexSeparation equal
      rw [same] at far
      have bound : clearance ≤ vertexRadius := min_le_right _ _
      linarith
  · obtain ⟨e,t,read⟩ := Set.mem_iUnion.mp edge
    obtain ⟨a,b,pair,u,hu,_⟩ := (D.chain e).strictPath_joint_segment
      (D.chain_length_ne_zero e) id t
    let s : Seg := ⟨(a,b),⟨e,pair⟩⟩
    have onSegment : q ∈ [a -[ℝ] b] := by
      rw [← read,D.curve_eq]
      change (D.chain e).strictPath t ∈ [a -[ℝ] b]
      rw [hu,segment_eq_image_lineMap]
      exact ⟨(u : ℝ),u.property,rfl⟩
    by_cases centreOn : centre ∈ [a -[ℝ] b]
    · have endpoints := D.host_segment_contact ⟨e,pair⟩ ⟨v,rfl⟩ centreOn
      have ray : q ∈ [centre -[ℝ] endpoint s] := by
        rcases endpoints with first | second
        · have first' : a = centre := first
          have tip : endpoint s = b := ite_eq_left first'
          rw [tip,← first']
          exact onSegment
        · by_cases first : a = centre
          · have tip : endpoint s = b := ite_eq_left first
            rw [tip,← first]
            exact onSegment
          · have second' : b = centre := second
            have tip : endpoint s = a := ite_eq_right first
            rw [tip,← second',segment_symm]
            exact onSegment
      have equal := slopeFrom_eq_of_segment ray up
      change slopeFrom centre q = angle s at equal
      rw [equal] at direction
      exact (not_lt_of_ge (below s)) direction
    · have ball : q ∈ Metric.ball centre (distSeg s) :=
        close.trans_le ((min_le_left _ _).trans (edgeBelow s))
      exact (avoidsSeg s centreOn ball) onSegment

end SymPlGH
