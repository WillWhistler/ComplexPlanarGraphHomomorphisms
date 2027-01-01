module

public import SymPlGH.Problem.Measured.MeasuredFaceCornerDirections
public import SymPlGH.Problem.Measured.MeasuredSignedFaceFans
public import SymPlGH.Problem.CircularFaceGaps

/-!
# Signed ribbon ends joined in their literal original corner sectors

All corners at one vertex use a single circle in the original drawing.
Visits to a vertex keep their directed incidence names, and the wrap
corner joins the last and first actual ranks at the original pole.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open SymPlGH.Source.Permutation
open Set unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}
variable (M : MeasuredPlaneDrawing R) (v : V)
variable {d : PolygonalDrawing G} {strips : d.TwoSidedStripData}

private def cornerRank : HostDart G v ≃ Fin (R.row v).length :=
  (rowPort R v).symm.trans (M.row v).rank

/-- The position of an original host port after displacing to the
specified side of its same ribbon at a fixed radius. -/
def signedCircleEndpoint (fan : ∀ b a, strips.EndpointFan b a (M.ray a))
    (s : I) (ρ : ℝ) (b : Bool) (a : HostDart G v) : Plane :=
  M.drawing.point v + ρ • normalizedFan (fan b) a.val s

/-- The actual corners on a common vertex circle. The arcs avoid every old
heading. A displaced endpoint can belong only to the corner that names
that very endpoint, at that arc's corresponding endpoint parameter. -/
theorem exists_signedCornerArcs_atVertex_withGap
    (fan : ∀ b a, strips.EndpointFan b a (M.ray a)) {s : I}
    (offPole : ∀ b a, normalizedFan (fan b) a s ≠ M.pole (G.dartPair a).1)
    (bracket : ∀ a, M.signedEndpointHeight fan (!a.2) a s < M.dartHeight a ∧
      M.dartHeight a < M.signedEndpointHeight fan a.2 a s)
    (ordered : ∀ a b, M.dartHeight a < M.dartHeight b →
      M.signedEndpointHeight fan a.2 a s < M.signedEndpointHeight fan (!b.2) b s)
    {ρ : ℝ} (positive : 0 < ρ) :
    let start : HostDart G v → HostDart G v := M.faceCornerStart v
    let finish : HostDart G v → HostDart G v := M.faceCornerFinish v
    ∃ arc : HostDart G v → C(I,Plane),
      (∀ a, arc a 0 = M.signedCircleEndpoint v fan s ρ (start a).val.2 (start a)) ∧
      (∀ a, arc a 1 = M.signedCircleEndpoint v fan s ρ (!(finish a).val.2) (finish a)) ∧
      (∀ a, Function.Injective (arc a)) ∧
      Pairwise (fun a c => Disjoint (range (arc a)) (range (arc c))) ∧
      (∀ a t, rayLength (arc a t-M.drawing.point v) = ρ) ∧
      (∀ (a b : HostDart G v) (t : I), circleRay (arc a t-M.drawing.point v) ≠ M.ray b.val) ∧
      (∀ a b side t, arc a t = M.signedCircleEndpoint v fan s ρ side b →
        (b = start a ∧ side = b.val.2 ∧ t = 0) ∨ (b = finish a ∧ side = !b.val.2 ∧ t = 1)) ∧
      ∀ a t, (M.portRank v (start a)).val+1 < (R.row v).length →
        ∃ h ∈ Icc (M.signedEndpointHeight fan (start a).val.2 (start a).val s)
                  (M.signedEndpointHeight fan (!(finish a).val.2) (finish a).val s),
          arc a t = measuredCirclePoint (M.drawing.point v) ρ (M.pole v) h := by
  let rank := M.cornerRank v
  let start := M.faceCornerStart v
  let finish := M.faceCornerFinish v
  let low (b : HostDart G v) := M.signedEndpointHeight fan (!b.val.2) b.val s
  let high (b : HostDart G v) := M.signedEndpointHeight fan b.val.2 b.val s
  let point := measuredCirclePoint (M.drawing.point v) ρ (M.pole v)
  let lower (i : Fin (R.row v).length) := low (rank.symm i)
  let upper (i : Fin (R.row v).length) := high (rank.symm i)
  have width (i : Fin (R.row v).length) : lower i < upper i :=
    (bracket (rank.symm i).val).1.trans (bracket (rank.symm i).val).2
  have rankOrder {i j : Fin (R.row v).length} (lt : i < j) : upper i < lower j := by
    apply ordered
    have own (k : Fin (R.row v).length) : (M.row v).sorted k = M.dartHeight (rank.symm k).val := by
      have read := M.height_atRank v (rank.symm k)
      change (M.row v).sorted (rank (rank.symm k)) = height (M.pole v) (M.ray (rank.symm k).val) at read
      rw [Equiv.apply_symm_apply] at read
      simpa only [MeasuredPlaneDrawing.dartHeight,(rank.symm k).property] using read
    rw [← own i,← own j]
    exact (M.row v).increasing lt
  obtain ⟨atRank,first,last,simple,separate,extent⟩ :=
    exists_measuredFaceCircleGaps (M.drawing.point v) positive (M.poleCircle v) lower upper width rankOrder
  let arc (a : HostDart G v) := atRank (rank (start a))
  have next (a : HostDart G v) : rank (finish a) = finRotate _ (rank (start a)) := M.faceCorner_ranks v a
  have onEndpoint (b : HostDart G v) (side : Bool) :
      point (M.signedEndpointHeight fan side b.val s) = M.signedCircleEndpoint v fan s ρ side b := by
    change M.drawing.point v + ρ • poleAtHeight (M.pole v)
      (height (M.pole (G.dartPair b.val).1) (normalizedFan (fan side) b.val s)) = _
    rw [b.property,poleAtHeight_height (M.poleCircle v) (normalizedFan_circle (fan side) b.val s)
      (by simpa only [b.property] using offPole side b.val)]
    rfl
  have firstPoint (a : HostDart G v) :
      arc a 0 = M.signedCircleEndpoint v fan s ρ (start a).val.2 (start a) := by
    change atRank (rank (start a)) 0 = _
    rw [first]
    change point (high (rank.symm (rank (start a)))) = _
    rw [Equiv.symm_apply_apply]
    exact onEndpoint _ _
  have lastPoint (a : HostDart G v) :
      arc a 1 = M.signedCircleEndpoint v fan s ρ (!(finish a).val.2) (finish a) := by
    change atRank (rank (start a)) 1 = _
    rw [last,← next]
    change point (low (rank.symm (rank (finish a)))) = _
    rw [Equiv.symm_apply_apply]
    exact onEndpoint _ _
  have rangeName (a : HostDart G v) (t : I) :
      (∃ h ∈ faceGapHeights lower upper (rank (start a)), point h = arc a t) ∨
        arc a t = M.drawing.point v + ρ • M.pole v := by
    have on : arc a t ∈ range (atRank (rank (start a))) := ⟨t,rfl⟩
    rw [extent] at on
    rcases on with finite | wrapping
    · exact Or.inl finite
    · right
      split at wrapping
      · exact (Set.notMem_empty _ wrapping).elim
      · exact wrapping
  have rayFor (x : Plane) (unit : rayLength x = 1) :
      circleRay (M.drawing.point v + ρ • x - M.drawing.point v) = x := by
    rw [add_sub_cancel_left,circleRay_smul_of_unit _ positive unit]
  have pointRead (h : ℝ) : circleRay (point h-M.drawing.point v) = poleAtHeight (M.pole v) h :=
    rayFor _ (poleAtHeight_rayLength (M.poleCircle v) h)
  refine ⟨arc,firstPoint,lastPoint,fun a => simple _,?_,?_,?_,?_,?_⟩
  · intro a b different
    exact separate (fun same => different ((M.faceCornerStart_injective v) (rank.injective same)))
  · intro a t
    rcases rangeName a t with ⟨h,_,read⟩ | pole
    · rw [← read]
      exact measuredCirclePoint_radius _ positive (M.poleCircle v) _
    · rw [pole,add_sub_cancel_left,rayLength_smul,abs_of_pos positive,M.poleCircle,mul_one]
  · intro a b t oldRay
    rcases rangeName a t with ⟨h,inside,read⟩ | pole
    · rw [← read,pointRead] at oldRay
      have known := congrArg (height (M.pole v)) oldRay
      rw [height_poleAtHeight (M.poleCircle v),← M.height_atRank] at known
      have mid (k : HostDart G v) : lower (rank k) < (M.row v).sorted (rank k) ∧
          (M.row v).sorted (rank k) < upper (rank k) := by
        change low (rank.symm (rank k)) < _ ∧ _ < high (rank.symm (rank k))
        rw [Equiv.symm_apply_apply]
        change low k < (M.row v).sorted (M.portRank v k) ∧ (M.row v).sorted (M.portRank v k) < high k
        rw [M.height_atRank]
        simpa only [MeasuredPlaneDrawing.dartHeight,k.property] using bracket k.val
      have interval := mid b
      have inPort : h ∈ Icc (lower (rank b)) (upper (rank b)) := ⟨
        interval.1.le.trans_eq known.symm,known.trans_le interval.2.le⟩
      rcases mem_faceGapHeights_of_port width rankOrder inPort inside with Γ | Γ
      · exact interval.2.ne (known.symm.trans Γ.2)
      · exact interval.1.ne (Γ.2.symm.trans known)
    · rw [pole,rayFor _ (M.poleCircle v)] at oldRay
      have off : M.ray b.val ≠ M.pole v := by simpa only [b.property] using M.away b.val
      exact off oldRay.symm
  · intro a b side t atEnd
    let coord := M.signedEndpointHeight fan side b.val s
    have endpointChart : point coord = M.signedCircleEndpoint v fan s ρ side b := onEndpoint b side
    rcases rangeName a t with ⟨h,inside,read⟩ | pole
    · have heightEq : h = coord := measuredCirclePoint_injective _ positive (M.poleCircle v)
        (read.trans (atEnd.trans endpointChart.symm))
      have cornerPort : coord ∈ Icc (lower (rank b)) (upper (rank b)) := by
        change coord ∈ Icc (low (rank.symm (rank b))) (high (rank.symm (rank b)))
        rw [Equiv.symm_apply_apply]
        by_cases onHigh : side = b.val.2
        · subst side
          exact ⟨((bracket b.val).1.trans (bracket b.val).2).le,le_rfl⟩
        · have onLow : side = !b.val.2 := by cases side <;> cases h : b.val.2 <;> simp_all
          subst side
          exact ⟨le_rfl,((bracket b.val).1.trans (bracket b.val).2).le⟩
      rcases mem_faceGapHeights_of_port width rankOrder cornerPort (heightEq ▸ inside) with
        ⟨which,atHigh⟩ | ⟨which,atLow⟩
      · have named : b = start a := rank.injective which
        have atSide : side = b.val.2 := by
          by_contra wrong
          have onLow : side = !b.val.2 := by cases side <;> cases h : b.val.2 <;> simp_all
          have actual : coord = lower (rank b) := by
            change M.signedEndpointHeight fan side b.val s = low (rank.symm (rank b))
            rw [Equiv.symm_apply_apply,onLow]
          exact (width (rank b)).ne (actual.symm.trans atHigh)
        have startRead := firstPoint a
        rw [← named,← atSide] at startRead
        exact Or.inl ⟨named,atSide,simple _ (atEnd.trans startRead.symm)⟩
      · have named : b = finish a := rank.injective (which.trans (next a).symm)
        have atSide : side = !b.val.2 := by
          by_contra wrong
          have onHigh : side = b.val.2 := by cases side <;> cases h : b.val.2 <;> simp_all
          have actual : coord = upper (rank b) := by
            change M.signedEndpointHeight fan side b.val s = high (rank.symm (rank b))
            rw [Equiv.symm_apply_apply,onHigh]
          exact (width (rank b)).ne (atLow.symm.trans actual)
        have endRead := lastPoint a
        rw [← named,← atSide] at endRead
        exact Or.inr ⟨named,atSide,simple _ (atEnd.trans endRead.symm)⟩
    · have read := congrArg (fun p => circleRay (p-M.drawing.point v))
        (endpointChart.trans (atEnd.symm.trans pole))
      rw [pointRead,rayFor _ (M.poleCircle v)] at read
      exact (poleAtHeight_ne_pole (M.poleCircle v) _ read).elim

  · intro a t step
    have on : arc a t ∈ range (atRank (rank (start a))) := ⟨t,rfl⟩
    change (rank (start a)).val+1 < (R.row v).length at step
    rw [extent,ite_eq_left step,union_empty] at on
    obtain ⟨h,inHeights,read⟩ := on
    rw [faceGapHeights,ite_eq_left step,← next] at inHeights
    change h ∈ Icc (high (rank.symm (rank (start a)))) (low (rank.symm (rank (finish a)))) at inHeights
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at inHeights
    exact ⟨h,inHeights,read.symm⟩

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
