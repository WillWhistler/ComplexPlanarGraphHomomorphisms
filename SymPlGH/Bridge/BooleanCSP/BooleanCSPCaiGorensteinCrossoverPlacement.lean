module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageDrawingData
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinCrossoverBounds
public import PlanarHom.PlaneDrawingMap

/-!
# Place the signed crossover in a chord intersection

An injective triangular affine map sends the four ordered terminals of
the fixed signed cell to the two incoming and two outgoing chord points.
For an arbitrarily small positive half-width, its entire drawing lies
in the assigned crossing ball and horizontal strip.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open PlanarHom PlanarHom.MultiGraph

noncomputable section

private def triangularMap (cx cy sx shear sy : ℝ) (p : Plane) : Plane :=
  (cx + sx * p.1, cy + shear * p.1 + sy * p.2)

private theorem triangularMap_injective (cx cy sx shear sy : ℝ)
    (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    Function.Injective (triangularMap cx cy sx shear sy) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hu : u = u' := by
    apply mul_left_cancel₀ hsx
    exact add_left_cancel (congrArg Prod.fst h)
  subst u'
  have hv : sy * v = sy * v' := by
    have yy := congrArg Prod.snd h
    dsimp [triangularMap] at yy
    linarith
  exact Prod.ext rfl (mul_left_cancel₀ hsy hv)

private def triangularContinuous (cx cy sx shear sy : ℝ) : C(Plane, Plane) :=
  ⟨triangularMap cx cy sx shear sy, by
    unfold triangularMap
    fun_prop⟩

private theorem triangularContinuous_injective (cx cy sx shear sy : ℝ)
    (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    Function.Injective (triangularContinuous cx cy sx shear sy) :=
  triangularMap_injective cx cy sx shear sy hsx hsy

private def siteSlope {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) (which : Bool) : ℝ :=
  let edge := boundary.chord (if which then site.val.2 else site.val.1)
  edge.left + edge.right

private def siteMap {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) (δ : ℝ) : C(Plane, Plane) :=
  let center := boundary.crossingPoint site
  let m₁ := siteSlope (boundary := boundary) site false
  let m₂ := siteSlope (boundary := boundary) site true
  triangularContinuous center.1 center.2 ((5 / 3) * δ)
    ((5 / 6) * (m₁ + m₂) * δ) ((5 / 8) * (m₂ - m₁) * δ)

private theorem siteSlope_lt {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) :
    siteSlope (boundary := boundary) site false < siteSlope (boundary := boundary) site true := by
  have h₁ := boundary.position.strictMono site.property.1
  have h₂ := boundary.position.strictMono site.property.2.2
  dsimp [siteSlope, ParabolicBoundary.chord]
  linarith

private theorem siteMap_injective {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) {δ : ℝ} (hδ : 0 < δ) :
    Function.Injective (siteMap (boundary := boundary) site δ) := by
  apply triangularContinuous_injective
  · exact mul_ne_zero (by norm_num) hδ.ne'
  · have hSlope := siteSlope_lt (boundary := boundary) site
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact sub_ne_zero.mpr (ne_of_gt hSlope)
    · exact hδ.ne'

private theorem straightPoint_shift (edge : ParabolicChord) (x δ : ℝ) :
    edge.straightPoint (x + δ) =
      (x + δ, (edge.straightPoint x).2 + δ * (edge.left + edge.right)) := by
  apply Prod.ext
  · rfl
  · simp only [ParabolicChord.straightPoint, ParabolicChord.height]
    ring

private theorem siteChord_center {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) (which : Bool) :
    (boundary.chord (if which then site.val.2 else site.val.1)).straightPoint
      (boundary.crossingAbscissa site) = boundary.crossingPoint site := by
  apply Prod.ext
  · rfl
  · cases which with
    | false => rfl
    | true =>
        exact congrArg (fun y => (boundary.crossingAbscissa site) ^ 2 + y)
          (boundary.crossingAbscissa_meets site).2.2.symm

private theorem siteMap_ports {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) (δ : ℝ) (port : Fin 4) :
    siteMap (boundary := boundary) site δ (caiGorensteinCrossoverPoint (.inl port)) =
      (boundary.chord (if port = 1 ∨ port = 3 then site.val.2 else site.val.1)).straightPoint
        (boundary.crossingAbscissa site + if port = 0 ∨ port = 1 then -δ else δ) := by
  have hc₁ : ((boundary.chord site.val.1).straightPoint (boundary.crossingAbscissa site)).2 =
      (boundary.crossingPoint site).2 := by
    simpa using congrArg Prod.snd (siteChord_center (boundary := boundary) site false)
  have hc₂ : ((boundary.chord site.val.2).straightPoint (boundary.crossingAbscissa site)).2 =
      (boundary.crossingPoint site).2 := by
    simpa using congrArg Prod.snd (siteChord_center (boundary := boundary) site true)
  fin_cases port
  all_goals
    simp [siteMap, siteSlope, straightPoint_shift,
      caiGorensteinCrossoverPoint, triangularContinuous, triangularMap,
      Matrix.cons_val_two, Matrix.cons_val_three]
    try simp only [hc₁, hc₂]
    simp only [ParabolicBoundary.crossingPoint]
    constructor <;> ring

private def siteBound {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) : ℝ :=
  1 + |siteSlope (boundary := boundary) site false +
    siteSlope (boundary := boundary) site true| +
    |siteSlope (boundary := boundary) site true -
      siteSlope (boundary := boundary) site false|

private theorem siteBound_pos {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) : 0 < siteBound (boundary := boundary) site := by
  unfold siteBound
  positivity

private theorem siteBound_one_le {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) : 1 ≤ siteBound (boundary := boundary) site := by
  unfold siteBound
  have h₁ := abs_nonneg (siteSlope (boundary := boundary) site false +
    siteSlope (boundary := boundary) site true)
  have h₂ := abs_nonneg (siteSlope (boundary := boundary) site true -
    siteSlope (boundary := boundary) site false)
  linarith

private theorem siteMap_offsets {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) {δ : ℝ} (hδ : 0 ≤ δ) (p : Plane)
    (hu : |p.1| ≤ (3 : ℝ) / 5) (hv : |p.2| ≤ (4 : ℝ) / 5) :
    |(siteMap (boundary := boundary) site δ p).1 - (boundary.crossingPoint site).1| ≤ δ ∧
    |(siteMap (boundary := boundary) site δ p).2 - (boundary.crossingPoint site).2| ≤
      δ * siteBound (boundary := boundary) site := by
  let m₁ := siteSlope (boundary := boundary) site false
  let m₂ := siteSlope (boundary := boundary) site true
  have hx : |((5 / 3 : ℝ) * δ) * p.1| ≤ δ := by
    calc
      |((5 / 3 : ℝ) * δ) * p.1| = ((5 / 3 : ℝ) * δ) * |p.1| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (5 / 3 : ℝ) * δ)]
      _ ≤ ((5 / 3 : ℝ) * δ) * (3 / 5) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = δ := by ring
  have hy₁ : |((5 / 6 : ℝ) * (m₁ + m₂)) * p.1| ≤
      (5 / 6 : ℝ) * |m₁ + m₂| * (3 / 5) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (5 / 6 : ℝ))]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hy₂ : |((5 / 8 : ℝ) * (m₂ - m₁)) * p.2| ≤
      (5 / 8 : ℝ) * |m₂ - m₁| * (4 / 5) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (5 / 8 : ℝ))]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hsum : |((5 / 6 : ℝ) * (m₁ + m₂)) * p.1 +
      ((5 / 8 : ℝ) * (m₂ - m₁)) * p.2| ≤
      (5 / 6 : ℝ) * |m₁ + m₂| * (3 / 5) +
        (5 / 8 : ℝ) * |m₂ - m₁| * (4 / 5) :=
    (abs_add_le _ _).trans (add_le_add hy₁ hy₂)
  have hwide : |((5 / 6 : ℝ) * (m₁ + m₂)) * p.1 +
      ((5 / 8 : ℝ) * (m₂ - m₁)) * p.2| ≤
      1 + |m₁ + m₂| + |m₂ - m₁| := by
    have ha := abs_nonneg (m₁ + m₂)
    have hb := abs_nonneg (m₂ - m₁)
    nlinarith [hsum]
  constructor
  · simpa [siteMap, triangularContinuous, triangularMap] using hx
  · have hy := mul_le_mul_of_nonneg_left hwide hδ
    calc
      |(siteMap (boundary := boundary) site δ p).2 - (boundary.crossingPoint site).2| =
          |δ * (((5 / 6 : ℝ) * (m₁ + m₂)) * p.1 +
            ((5 / 8 : ℝ) * (m₂ - m₁)) * p.2)| := by
            congr 1
            dsimp [siteMap, triangularContinuous, triangularMap, m₁, m₂]
            ring
      _ = δ * |((5 / 6 : ℝ) * (m₁ + m₂)) * p.1 +
            ((5 / 8 : ℝ) * (m₂ - m₁)) * p.2| := by rw [abs_mul, abs_of_nonneg hδ]
      _ ≤ δ * siteBound (boundary := boundary) site := by
        simpa [siteBound, m₁, m₂] using hy

private theorem siteMap_dist_le {n : ℕ} {boundary : ParabolicBoundary n}
    (site : BoundaryCrossing n) {δ : ℝ} (hδ : 0 ≤ δ) (p : Plane)
    (hu : |p.1| ≤ (3 : ℝ) / 5) (hv : |p.2| ≤ (4 : ℝ) / 5) :
    dist (siteMap (boundary := boundary) site δ p) (boundary.crossingPoint site) ≤
      δ * siteBound (boundary := boundary) site := by
  have h := siteMap_offsets (boundary := boundary) site hδ p hu hv
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_le
  · exact h.1.trans (le_mul_of_one_le_right hδ (siteBound_one_le site))
  · exact h.2

/-- A crossing cell whose four port positions agree with the two
clipped chord segments. The complete drawing lies within the
assigned ball and horizontal interval. -/
structure CrossingCellPlacement {V E : Type} (G : MultiGraph V E) (ports : Fin 4 → V)
    {n : ℕ} {boundary : ParabolicBoundary n} (neighborhoods : boundary.CrossingNeighborhoods)
    (site : BoundaryCrossing n) (halfWidth : ℝ) where
  drawing : PlaneDrawing G
  portPoint : ∀ port,
    drawing.point (ports port) =
      (boundary.chord (if port = 1 ∨ port = 3 then site.val.2 else site.val.1)).straightPoint
        (boundary.crossingAbscissa site +
          if port = 0 ∨ port = 1 then -halfWidth else halfWidth)
  pointBall : ∀ v, drawing.point v ∈
    Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site)
  curveBall : ∀ e time, drawing.curve e time ∈
    Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site)
  pointExtent : ∀ v, (drawing.point v).1 ∈ Set.Icc
    (boundary.crossingAbscissa site - halfWidth) (boundary.crossingAbscissa site + halfWidth)
  curveExtent : ∀ e time, (drawing.curve e time).1 ∈ Set.Icc
    (boundary.crossingAbscissa site - halfWidth) (boundary.crossingAbscissa site + halfWidth)

/-- A drawing in the reference box with the four specified terminals
can be placed in a crossing ball at any positive upper width bound. -/
theorem exists_crossingCellPlacement_small
    {V E : Type} {G : MultiGraph V E} (ports : Fin 4 → V) (D : PlaneDrawing G)
    (referencePorts : ∀ port, D.point (ports port) = caiGorensteinCrossoverPoint (.inl port))
    (pointBounds : ∀ v, |(D.point v).1| ≤ (3 : ℝ) / 5 ∧ |(D.point v).2| ≤ (4 : ℝ) / 5)
    (curveBounds : ∀ e time, |(D.curve e time).1| ≤ (3 : ℝ) / 5 ∧
      |(D.curve e time).2| ≤ (4 : ℝ) / 5)
    {n : ℕ} {boundary : ParabolicBoundary n}
    (neighborhoods : boundary.CrossingNeighborhoods) (site : BoundaryCrossing n)
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ δ, 0 < δ ∧ δ ≤ bound ∧ Nonempty (CrossingCellPlacement G ports neighborhoods site δ) := by
  let C := siteBound (boundary := boundary) site
  have hC : 0 < C := siteBound_pos site
  let δ := min bound (neighborhoods.radius site / C) / 2
  have hmin : 0 < min bound (neighborhoods.radius site / C) :=
    lt_min_iff.mpr ⟨hbound, div_pos (neighborhoods.positive site) hC⟩
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδBound : δ ≤ bound := by
    dsimp [δ]
    have h := min_le_left bound (neighborhoods.radius site / C)
    linarith
  have hδBall : δ * C ≤ neighborhoods.radius site := by
    have hδle : δ ≤ neighborhoods.radius site / C := by
      dsimp [δ]
      have h := min_le_right bound (neighborhoods.radius site / C)
      linarith
    exact (le_div_iff₀ hC).mp hδle
  have ball (p : Plane) (hu : |p.1| ≤ (3 : ℝ) / 5)
      (hv : |p.2| ≤ (4 : ℝ) / 5) :
      siteMap (boundary := boundary) site δ p ∈
        Metric.closedBall (boundary.crossingPoint site) (neighborhoods.radius site) := by
    apply Metric.mem_closedBall.mpr
    exact (siteMap_dist_le site hδ.le p hu hv).trans hδBall
  have extent (p : Plane) (hu : |p.1| ≤ (3 : ℝ) / 5)
      (hv : |p.2| ≤ (4 : ℝ) / 5) :
      (siteMap (boundary := boundary) site δ p).1 ∈
        Set.Icc (boundary.crossingAbscissa site - δ) (boundary.crossingAbscissa site + δ) := by
    have hx := (siteMap_offsets (boundary := boundary) site hδ.le p hu hv).1
    have center : (boundary.crossingPoint site).1 = boundary.crossingAbscissa site := rfl
    rw [center] at hx
    exact Set.mem_Icc.mpr (by constructor <;> linarith [abs_le.mp hx])
  refine ⟨δ, hδ, hδBound, ⟨{
    drawing := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D
      (siteMap (boundary := boundary) site δ) (siteMap_injective site hδ)
    portPoint := ?_
    pointBall := fun v => ball _ (pointBounds v).1 (pointBounds v).2
    curveBall := fun e time => ball _ (curveBounds e time).1 (curveBounds e time).2
    pointExtent := fun v => extent _ (pointBounds v).1 (pointBounds v).2
    curveExtent := fun e time => extent _ (curveBounds e time).1 (curveBounds e time).2 }⟩⟩
  intro port
  change siteMap (boundary := boundary) site δ (D.point (ports port)) = _
  rw [referencePorts port]
  exact siteMap_ports site δ port

/-- The signed cell uses the same placement as any drawing with the
given four reference ports. -/
theorem exists_crossoverPlacement_small {n : ℕ} {boundary : ParabolicBoundary n}
    (neighborhoods : boundary.CrossingNeighborhoods) (site : BoundaryCrossing n)
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ δ, 0 < δ ∧ δ ≤ bound ∧ Nonempty (CrossoverPlacement neighborhoods site δ) := by
  obtain ⟨δ, positive, small, ⟨C⟩⟩ := exists_crossingCellPlacement_small Sum.inl
    (caiGorensteinCrossoverGraph_diskDrawing ℚ).disk.drawing
    (fun port => caiGorensteinCrossoverGraph_diskDrawing_point ℚ (.inl port))
    (caiGorensteinCrossoverGraph_diskDrawing_point_bounds ℚ)
    (caiGorensteinCrossoverGraph_diskDrawing_curve_bounds ℚ) neighborhoods site bound hbound
  refine ⟨δ, positive, small, ⟨{
    drawing := C.drawing
    firstArrival := ?_
    secondArrival := ?_
    firstDeparture := ?_
    secondDeparture := ?_
    pointBall := C.pointBall
    curveBall := C.curveBall
    pointExtent := C.pointExtent
    curveExtent := C.curveExtent }⟩⟩
  · simpa [sub_eq_add_neg] using C.portPoint 0
  · simpa [sub_eq_add_neg] using C.portPoint 1
  · simpa using C.portPoint 2
  · simpa using C.portPoint 3

end
end SymPlGH.Bridge.CaiGorenstein
