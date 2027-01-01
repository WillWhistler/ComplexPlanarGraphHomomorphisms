module

public import SymPlGH.Problem.JordanModelCoordinates
public import PlanarHom.SeparatedPlaneCollapses
public import Schoenflies.Square

/-!
# Restore the boundary of a square after an ambient collapse

An injective image of the square boundary has a relative
Schoenflies chart with the original pointwise boundary values.
The exterior stays exterior when its fibres are singletons.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric
open scoped Classical

abbrev unitShell := sphere (0 : Plane) 1
abbrev ProperCollapseSquare.unitSquare := closedBall (0 : Plane) 1
open ProperCollapseSquare

/-- Extend the inverse of the collapsed boundary to the plane. -/
theorem exists_unitSquareBoundary_restoration (F : C(Plane,Plane))
    (injective : InjOn F unitShell) :
    ∃ H : Plane ≃ₜ Plane, ∀ p ∈ unitShell, H (F p) = p := by
  let model := euclideanCoordinates.toHomeomorph
  let f : Schoenflies.Plane → Schoenflies.Plane := model ∘ F ∘ model.symm
  have continuous : Continuous f := model.continuous.comp (F.continuous.comp model.symm.continuous)
  have localizes (p : Schoenflies.Plane) (member : p ∈ Schoenflies.modelCurve) :
      model.symm p ∈ unitShell := by
    rw [← image_unitSphere_euclideanCoordinates] at member
    obtain ⟨v,h,rfl⟩ := member
    exact model.symm_apply_apply v ▸ h
  have embedded : InjOn f Schoenflies.modelCurve := by
    intro p hp q hq same
    exact model.symm.injective (injective (localizes p hp) (localizes q hq) (model.injective same))
  have jordan : Schoenflies.IsJordanCurve (f '' Schoenflies.modelCurve) := by
    obtain ⟨g,loop,read⟩ := Schoenflies.isJordanCurve_modelCurve
    refine ⟨f ∘ g,⟨continuous.comp_continuousOn loop.continuousOn,congrArg f loop.closes,?_⟩,?_⟩
    · intro x hx y hy equal
      have on (u : ℝ) (h : u ∈ Ico (0 : ℝ) 1) : g u ∈ Schoenflies.modelCurve :=
        read ▸ ⟨u,⟨h.1,h.2.le⟩,rfl⟩
      exact loop.injOn hx hy (embedded (on x hx) (on y hy) equal)
    · exact (Set.image_image f g _).symm.trans (congrArg (Set.image f) read)
  let read (p : Schoenflies.modelCurve) : f '' Schoenflies.modelCurve := ⟨f p,⟨p,p.property,rfl⟩⟩
  have bijective : Function.Bijective read := by
    constructor
    · intro p q same
      exact Subtype.ext (embedded p.property q.property (congrArg Subtype.val same))
    · rintro ⟨_,p,member,rfl⟩
      exact ⟨⟨p,member⟩,rfl⟩
  let : CompactSpace Schoenflies.modelCurve := isCompact_iff_compactSpace.mp Schoenflies.isCompact_modelCurve
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective read bijective)
    ((continuous.comp continuous_subtypeVal).subtype_mk _)
  obtain ⟨J,agree⟩ := Schoenflies.jordan_schoenflies_of_homeomorph_unconditional
    Schoenflies.isJordanCurve_modelCurve jordan e
  let H := (model.trans J.symm).trans model.symm
  refine ⟨H,fun p member => ?_⟩
  have mapped : model p ∈ Schoenflies.modelCurve :=
    image_unitSphere_euclideanCoordinates ▸ ⟨p,member,rfl⟩
  have boundary := agree ⟨model p,mapped⟩
  change J (model p) = model (F (model.symm (model p))) at boundary
  rw [model.symm_apply_apply] at boundary
  change model.symm (J.symm (model (F p))) = p
  rw [← boundary,J.symm_apply_apply,model.symm_apply_apply]

private theorem unitSquareExterior_isPreconnected : IsPreconnected (unitSquareᶜ : Set Plane) := by
  let model := euclideanCoordinates.toHomeomorph
  have read : unitSquareᶜ = model ⁻¹' Schoenflies.Plane.beyondSquare 1 := by
    ext x
    change ¬dist x 0 ≤ 1 ↔ 1 < |x.1| ∨ 1 < |x.2|
    simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,not_le,lt_max_iff]
  rw [read]
  exact model.isPreconnected_preimage.mpr (Schoenflies.Plane.isConnected_beyondSquare 1).isPreconnected

/-- A proper surjection fixing the shell carries the closed
square into itself if no exterior point lies in a collapsed fibre. -/
theorem mapsTo_closedUnitSquare_of_fixedShell (F : Plane → Plane)
    (proper : IsProperMap F) (onto : Function.Surjective F)
    (fixed : ∀ p ∈ unitShell, F p = p)
    (outsideFiber : ∀ x ∉ unitSquare, ∀ y, F x = F y → x = y) :
    MapsTo F unitSquare unitSquare := by
  let exterior := unitSquareᶜ
  have preconnected : IsPreconnected exterior := unitSquareExterior_isPreconnected
  obtain ⟨R,above,bounded⟩ := (isCompact_closedBall (0 : Plane) 1).image
    proper.continuous |>.isBounded.subset_ball_lt 1 (0 : Plane)
  let z : Plane := (R+1,0)
  have far : R < dist z 0 := by
    rw [Prod.dist_eq]
    apply lt_of_lt_of_le _ (le_max_left _ _)
    change R < dist (R+1) 0
    rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)]
    linarith
  obtain ⟨p,hit⟩ := onto z
  have outside : p ∈ exterior := by
    intro inside
    exact (not_lt_of_ge far.le) (bounded ⟨p,inside,hit⟩)
  have openImage : IsOpen (F '' exterior) := by
    have complementary : F '' exterior = (F '' unitSquare)ᶜ := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩ ⟨v,hv,same⟩
        exact hx ((outsideFiber x hx v same.symm).symm ▸ hv)
      · intro outside
        obtain ⟨x,rfl⟩ := onto y
        exact ⟨x,fun h => outside ⟨x,h,rfl⟩,rfl⟩
    rw [complementary]
    exact (proper.isClosedMap _ isClosed_closedBall).isOpen_compl
  have relativelyClosed : closure (F '' exterior) ∩ exterior ⊆ F '' exterior := by
    rintro y ⟨near,hy⟩
    let rim := {x : Plane | 1 ≤ dist x 0}
    have closedRim : IsClosed rim := isClosed_le continuous_const (by fun_prop)
    have farSide : exterior ⊆ rim := by
      intro x member
      change ¬dist x 0 ≤ 1 at member
      exact (lt_of_not_ge member).le
    have contains : closure (F '' exterior) ⊆ F '' rim :=
      closure_minimal (image_mono farSide) (proper.isClosedMap _ closedRim)
    obtain ⟨x,hx,rfl⟩ := contains near
    by_cases outside : x ∈ exterior
    · exact ⟨x,outside,rfl⟩
    · have once : x ∈ unitShell := le_antisymm (not_not.mp outside) hx
      rw [fixed x once] at hy
      exact (hy (sphere_subset_closedBall once)).elim
  have allOut : exterior ⊆ F '' exterior := preconnected.subset_of_closure_inter_subset openImage
    ⟨z,by exact not_le.mpr (above.trans far),⟨p,outside,hit⟩⟩ relativelyClosed
  intro x hx
  by_contra! outside
  obtain ⟨y,hy,same⟩ := allOut outside
  exact hy ((outsideFiber y hy x same).symm ▸ hx)

/-- The same recovery applies to any positive square radius
and preserves the exact positions of its original shell. -/
theorem exists_squareBoundary_restoration (F : C(Plane,Plane))
    (proper : IsProperMap F) (onto : Function.Surjective F)
    (centre : Plane) {radius : ℝ} (positive : 0 < radius)
    (injective : InjOn F (sphere centre radius))
    (outsideFiber : ∀ x ∉ closedBall centre radius, ∀ y, F x = F y → x = y) :
    ∃ H : Plane ≃ₜ Plane, (∀ p ∈ sphere centre radius, H (F p) = p) ∧
      MapsTo (H ∘ F) (closedBall centre radius) (closedBall centre radius) := by
  let A : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero radius positive.ne').trans (Homeomorph.addRight centre)
  have distance (x : Plane) : dist (A x) centre = radius * dist x 0 := by
    change dist (radius • x + centre) centre = _
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos positive,dist_zero_right]
  have sphereRead (x : Plane) : A x ∈ sphere centre radius ↔ x ∈ unitShell := by
    rw [mem_sphere,mem_sphere,distance]
    constructor
    · intro h
      exact mul_left_cancel₀ positive.ne' (h.trans (mul_one _).symm)
    · intro h
      rw [h,mul_one]
  have ballRead (x : Plane) : A x ∈ closedBall centre radius ↔ x ∈ unitSquare := by
    rw [mem_closedBall,mem_closedBall,distance]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ positive (b := dist x 0) (c := 1))
  let U : C(Plane,Plane) := ⟨A.symm ∘ F ∘ A,
    A.symm.continuous.comp (F.continuous.comp A.continuous)⟩
  have shellInj : InjOn U unitShell := by
    intro x hx y hy same
    exact A.injective (injective ((sphereRead x).mpr hx) ((sphereRead y).mpr hy)
      (A.symm.injective same))
  obtain ⟨H0,fixed⟩ := exists_unitSquareBoundary_restoration U shellInj
  have Uproper : IsProperMap U := A.symm.isProperMap.comp (proper.comp A.isProperMap)
  have Uonto : Function.Surjective U := A.symm.surjective.comp (onto.comp A.surjective)
  have hproper : IsProperMap (H0 ∘ U) := H0.isProperMap.comp Uproper
  have honto : Function.Surjective (H0 ∘ U) := H0.surjective.comp Uonto
  have exterior (x : Plane) (outside : x ∉ unitSquare) (y : Plane)
      (same : (H0 ∘ U) x = (H0 ∘ U) y) : x = y :=
    A.injective (outsideFiber (A x) (fun h => outside ((ballRead x).mp h)) (A y)
      (A.symm.injective (H0.injective same)))
  have stay := mapsTo_closedUnitSquare_of_fixedShell (H0 ∘ U) hproper honto fixed exterior
  let H := (A.symm.trans H0).trans A
  refine ⟨H,?_,?_⟩
  · intro p shell
    obtain ⟨x,rfl⟩ := A.surjective p
    exact congrArg A (fixed x ((sphereRead x).mp shell))
  · intro p bound
    obtain ⟨x,rfl⟩ := A.surjective p
    exact (ballRead _).mpr (stay ((ballRead x).mp bound))

end PlanarHom.MultiGraph
