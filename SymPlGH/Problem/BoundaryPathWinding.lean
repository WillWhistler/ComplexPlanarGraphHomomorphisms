module

public import SymPlGH.Problem.OrientedRibbonCharts
public import SymPlGH.Problem.PlaneWindingAtBase
public import SymPlGH.Problem.BasedRimChart

/-!
# The winding of a literal boundary traversal inside its disk

The centre can move through the disk interior. For a based simple
rim, its traversal determines one orientation sign everywhere
inside the same actual disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval PlaneOrientation

def normalDirection {X : Type*} [TopologicalSpace X] (z : C(X,ℂ))
    (away : ∀ x, z x ≠ 0) : C(X,Circle) :=
  ⟨fun x => ⟨z x / (‖z x‖ : ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (away x))])⟩,
    continuous_induced_rng.mpr (z.continuous.div (Complex.continuous_ofReal.comp z.continuous.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (away x))))⟩

private theorem normalDirection_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {z : C(X,ℂ)} {w : C(Y,ℂ)} {za : ∀ x, z x ≠ 0} {wa : ∀ y, w y ≠ 0}
    {x : X} {y : Y} (same : z x = w y) : normalDirection z za x = normalDirection w wa y := by
  apply Circle.ext
  change z x / (‖z x‖ : ℂ) = w y / (‖w y‖ : ℂ)
  rw [same]

def boundaryDirection (P : C(I,Plane)) (z : Plane) (outside : z ∉ range P) : C(I,Circle) :=
  normalDirection ⟨fun t => complexPlane.symm (P t) - complexPlane.symm z,
    (complexPlane.symm.continuous.comp P.continuous).sub continuous_const⟩
    (fun t zero => outside ⟨t,complexPlane.symm.injective (sub_eq_zero.mp zero)⟩)

theorem boundaryDirection_closed (P : C(I,Plane)) (closed : P 1 = P 0)
    (z : Plane) (outside : z ∉ range P) : boundaryDirection P z outside 1 = boundaryDirection P z outside 0 := by
  apply normalDirection_eq
  exact congrArg (fun p => complexPlane.symm p - complexPlane.symm z) closed

/-- The winding of the original boundary loop about a point off it. -/
def boundaryPathWinding (P : C(I,Plane)) (closed : P 1 = P 0) (z : Plane) (outside : z ∉ range P) : ℤ :=
  circleWinding (boundaryDirection P z outside) (boundaryDirection_closed P closed z outside)

/-- Move the probe along a path avoiding the entire original rim. -/
theorem boundaryPathWinding_eq_of_pointPath (P : C(I,Plane)) (closed : P 1 = P 0)
    {x y : Plane} (probe : Path x y) (away : ∀ t, probe t ∉ range P)
    (awayX : x ∉ range P) (awayY : y ∉ range P) :
    boundaryPathWinding P closed x awayX = boundaryPathWinding P closed y awayY := by
  let vectors : C(I × I,ℂ) := ⟨fun p => complexPlane.symm (P p.2) - complexPlane.symm (probe p.1),
    (complexPlane.symm.continuous.comp (P.continuous.comp continuous_snd)).sub
      (complexPlane.symm.continuous.comp (probe.continuous.comp continuous_fst))⟩
  have nonzero (p : I × I) : vectors p ≠ 0 := fun hit =>
    away p.1 ⟨p.2,complexPlane.symm.injective (sub_eq_zero.mp hit)⟩
  apply circleWinding_eq_of_family _ _ _ _ (normalDirection vectors nonzero)
  · intro t
    apply normalDirection_eq
    change complexPlane.symm (P t) - complexPlane.symm (probe 0) = _
    rw [Path.source]
    rfl
  · intro t
    apply normalDirection_eq
    change complexPlane.symm (P t) - complexPlane.symm (probe 1) = _
    rw [Path.target]
    rfl
  · intro t
    apply normalDirection_eq
    change complexPlane.symm (P 1) - complexPlane.symm (probe t) = _
    rw [closed]
    rfl

/-- A continuous family of based or free loops avoiding the probe
preserves the winding at that point. -/
theorem boundaryPathWinding_eq_of_loopFamily (P Q : C(I,Plane))
    (closedP : P 1 = P 0) (closedQ : Q 1 = Q 0) (z : Plane)
    (awayP : z ∉ range P) (awayQ : z ∉ range Q) (family : C(I × I,Plane))
    (starts : ∀ t, family (0,t) = P t) (finishes : ∀ t, family (1,t) = Q t)
    (ends : ∀ s, family (s,1) = family (s,0)) (away : ∀ st, family st ≠ z) :
    boundaryPathWinding P closedP z awayP = boundaryPathWinding Q closedQ z awayQ := by
  let vectors : C(I × I,ℂ) := ⟨fun p => complexPlane.symm (family p) - complexPlane.symm z,
    (complexPlane.symm.continuous.comp family.continuous).sub continuous_const⟩
  have nonzero (p : I × I) : vectors p ≠ 0 := fun hit =>
    away p (complexPlane.symm.injective (sub_eq_zero.mp hit))
  apply circleWinding_eq_of_family _ _ _ _ (normalDirection vectors nonzero)
  · intro t
    apply normalDirection_eq
    exact congrArg (fun p => complexPlane.symm p - complexPlane.symm z) (starts t)
  · intro t
    apply normalDirection_eq
    exact congrArg (fun p => complexPlane.symm p - complexPlane.symm z) (finishes t)
  · intro t
    apply normalDirection_eq
    exact congrArg (fun p => complexPlane.symm p - complexPlane.symm z) (ends t)

/-- A parameter change fixing the two times at the marked base
keeps the winding. The whole homotopy stays on the old rim. -/
theorem boundaryPathWinding_eq_of_reparam (P Q : C(I,Plane))
    (closedP : P 1 = P 0) (closedQ : Q 1 = Q 0) (z : Plane)
    (awayP : z ∉ range P) (awayQ : z ∉ range Q)
    (speed : C(I,I)) (start : speed 0 = 0) (finish : speed 1 = 1)
    (reads : ∀ t, P (speed t) = Q t) :
    boundaryPathWinding P closedP z awayP = boundaryPathWinding Q closedQ z awayQ := by
  let time (p : I × I) : I := Icc.convexComb p.2 (speed p.2) p.1
  have atTime : Continuous time := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : I × I => Icc.convexComb p.2 (speed p.2) p.1 |>.val)
    simp only [Icc.coe_convexComb]
    fun_prop
  let family : C(I × I,Plane) := ⟨P ∘ time,P.continuous.comp atTime⟩
  apply boundaryPathWinding_eq_of_loopFamily P Q closedP closedQ z awayP awayQ family
  · intro t
    change P (Icc.convexComb t (speed t) 0) = P t
    rw [Icc.convexComb_zero]
  · intro t
    change P (Icc.convexComb t (speed t) 1) = Q t
    rw [Icc.convexComb_one]
    exact reads t
  · intro t
    change P (Icc.convexComb (1 : I) (speed 1) t) = P (Icc.convexComb (0 : I) (speed 0) t)
    have same (s u : I) : Icc.convexComb u u s = u := by
      apply Subtype.ext
      rw [Icc.coe_convexComb]
      ring
    rw [start,finish,same,same,closedP]
  · exact fun st hit => awayP ⟨time st,hit⟩

private theorem chartCentre_inside (H : Plane ≃ₜ Plane) :
    roundDiskChart H 0 ∈ interior (homeomorphicClosedDisk H) := by
  rw [homeomorphicClosedDisk_interior_eq]
  refine ⟨0,mem_ball_self zero_lt_one,?_⟩
  change H 0 = H (DiskSquareMap.squareMap 0)
  simp [DiskSquareMap.squareMap]

theorem roundRim_off_inside (H : Plane ≃ₜ Plane) (base : Circle) (z : Plane)
    (inside : z ∈ interior (homeomorphicClosedDisk H)) : z ∉ range (roundRimTraversal H base) := by
  rintro ⟨t,rfl⟩
  exact (roundRimTraversal_on_frontier H base t).2 inside

private theorem boundaryPathWinding_roundRim_centre (H : Plane ≃ₜ Plane) (base : Circle) :
    boundaryPathWinding (roundRimTraversal H base)
      ((roundRimTraversal_one H base).trans (roundRimTraversal_zero H base).symm) (roundDiskChart H 0)
      (roundRim_off_inside H base _ (chartCentre_inside H)) = planeSign H := by
  let F := complexRead (roundDiskChart H)
  rw [← planeSign_roundDiskChart H]
  change _ = windingAt F 0 1 (by norm_num)
  rw [windingAt_eq_mappedCircleAtBase F 0 1 (by norm_num) base]
  unfold boundaryPathWinding
  congr 1
  ext t
  rw [mappedCircleAtBase_coe]
  change (complexPlane.symm (roundRimTraversal H base t)-complexPlane.symm (roundDiskChart H 0)) /
      (‖complexPlane.symm (roundRimTraversal H base t)-complexPlane.symm (roundDiskChart H 0)‖ : ℂ) = _
  have exactRead : F (0+(1 : ℂ)*((base * Circle.exp (2*Real.pi*(t : ℝ)) : Circle) : ℂ)) - F 0 =
      complexPlane.symm (roundRimTraversal H base t)-complexPlane.symm (roundDiskChart H 0) := by
    simp only [one_mul,zero_add]
    rfl
  simp only [Complex.ofReal_one]
  rw [exactRead]

/-- A round traversal carries the chart's orientation sign at
any probe inside the actual closed disk. -/
theorem boundaryPathWinding_roundRim_inside (H : Plane ≃ₜ Plane) (base : Circle) (z : Plane)
    (inside : z ∈ interior (homeomorphicClosedDisk H)) :
    boundaryPathWinding (roundRimTraversal H base)
      ((roundRimTraversal_one H base).trans (roundRimTraversal_zero H base).symm) z
      (roundRim_off_inside H base z inside) = planeSign H := by
  have connected : IsPathConnected (interior (homeomorphicClosedDisk H)) := by
    rw [homeomorphicClosedDisk_interior_eq]
    exact ((convex_ball (0 : Plane) 1).isPathConnected ⟨0,mem_ball_self zero_lt_one⟩).image H.continuous
  have path := connected.joinedIn z inside _ (chartCentre_inside H)
  exact (boundaryPathWinding_eq_of_pointPath (roundRimTraversal H base) _ path.somePath
    (fun t => roundRim_off_inside H base _ (path.somePath_mem t)) _ _).trans
    (boundaryPathWinding_roundRim_centre H base)

namespace BasedRimWord

variable {A : Type} {point : A → Plane} {common : Set Plane} {base : Plane} {word : List A}

/-- Both interior probes read the same winding of the original
simple rim, including after a measured patch attachment. -/
theorem boundaryPathWinding_eq_at_interior {H : Plane ≃ₜ Plane}
    (W : BasedRimWord point common (frontier (homeomorphicClosedDisk H)) base word)
    {x y : Plane} (atX : x ∈ interior (homeomorphicClosedDisk H))
    (atY : y ∈ interior (homeomorphicClosedDisk H))
    (offX : x ∉ range W.path) (offY : y ∉ range W.path) :
    boundaryPathWinding W.path.toContinuousMap (W.path.target.trans W.path.source.symm) x offX =
    boundaryPathWinding W.path.toContinuousMap (W.path.target.trans W.path.source.symm) y offY := by
  have connected : IsPathConnected (interior (homeomorphicClosedDisk H)) := by
    rw [homeomorphicClosedDisk_interior_eq]
    exact ((convex_ball (0 : Plane) 1).isPathConnected ⟨0,mem_ball_self zero_lt_one⟩).image H.continuous
  have path := connected.joinedIn x atX y atY
  exact boundaryPathWinding_eq_of_pointPath W.path.toContinuousMap _ path.somePath
    (fun t hit => (W.boundary ▸ hit : _ ∈ frontier (homeomorphicClosedDisk H)).2 (path.somePath_mem t)) _ _

end BasedRimWord
end PlanarHom.MultiGraph
