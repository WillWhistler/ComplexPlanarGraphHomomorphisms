module

public import PlanarHom.PlanarEmbedding
public import Schoenflies.UnconditionalSchoenflies
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compare the native plane and the Jordan model

The native product norm gives the square unit ball. Its boundary
maps to the licensed library's model curve in Euclidean coordinates.
The topological change of coordinates preserves the exact loop image.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Exact coordinate identification between the native product plane
and the Euclidean plane used by Jordan–Schoenflies. -/
def euclideanCoordinates : Plane ≃L[ℝ] Schoenflies.Plane :=
  ((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv

private theorem euclideanCoordinates_first (p : Plane) : euclideanCoordinates p 0 = p.1 := rfl

private theorem euclideanCoordinates_second (p : Plane) : euclideanCoordinates p 1 = p.2 := rfl

abbrev JordanModelCoordinates.model := euclideanCoordinates.toHomeomorph
open JordanModelCoordinates

/-- The first and second product coordinates are unchanged, so the
unit shell is exactly the model square boundary. -/
theorem image_unitSphere_euclideanCoordinates :
    model '' Metric.sphere (0 : Plane) 1 = Schoenflies.modelCurve := by
  ext q
  obtain ⟨p,rfl⟩ := model.surjective q
  rw [model.injective.mem_set_image]
  change dist p 0 = 1 ↔ Schoenflies.Plane.supNorm (euclideanCoordinates p) = 1
  rw [Schoenflies.Plane.supNorm,Prod.dist_eq,euclideanCoordinates_first,euclideanCoordinates_second]
  simp only [Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero]

/-- Move an exact closed trace to the imported unit-interval convention. -/
theorem jordanCurve_image_euclideanCoordinates {boundary : Set Plane}
    (loop : ∃ f : ℝ → Plane, ContinuousOn f unitInterval ∧ f 0 = f 1 ∧
      Set.InjOn f (Ico 0 1) ∧ f '' unitInterval = boundary) :
    Schoenflies.IsJordanCurve (model '' boundary) := by
  obtain ⟨f,continuous,closes,injective,rfl⟩ := loop
  refine ⟨model ∘ f,⟨model.continuous.comp_continuousOn continuous,congrArg model closes,
    model.injective.comp_injOn injective⟩,?_⟩
  rw [Set.image_image]
  rfl

/-- A simple loop in the native plane has an ambient chart whose
unit shell is exactly the loop's image. -/
theorem exists_ambientDiskChart_of_loop {boundary : Set Plane}
    (loop : ∃ f : ℝ → Plane, ContinuousOn f unitInterval ∧ f 0 = f 1 ∧
      Set.InjOn f (Ico 0 1) ∧ f '' unitInterval = boundary) :
    ∃ H : Plane ≃ₜ Plane, H '' Metric.sphere (0 : Plane) 1 = boundary := by
  have curve := jordanCurve_image_euclideanCoordinates loop
  obtain ⟨boundaryMap⟩ := curve.modelCurve_homeomorph
  obtain ⟨F,agrees⟩ := Schoenflies.jordan_schoenflies_of_homeomorph_unconditional
    Schoenflies.isJordanCurve_modelCurve curve boundaryMap
  have image : F '' Schoenflies.modelCurve = model '' boundary := by
    ext p
    constructor
    · rintro ⟨q,mem,rfl⟩
      rw [agrees ⟨q,mem⟩]
      exact (boundaryMap ⟨q,mem⟩).property
    · intro mem
      obtain ⟨q,read⟩ := boundaryMap.surjective ⟨p,mem⟩
      exact ⟨q,q.property,(agrees q).trans (congrArg Subtype.val read)⟩
  let H := (model.trans F).trans model.symm
  refine ⟨H,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,member,rfl⟩
    have modelPoint : model x ∈ Schoenflies.modelCurve :=
      image_unitSphere_euclideanCoordinates.subset ⟨x,member,rfl⟩
    have atImage : F (model x) ∈ model '' boundary :=
      image.subset ⟨model x,modelPoint,rfl⟩
    obtain ⟨p,pBoundary,exactPoint⟩ := atImage
    have read : p = H x := by
      change p = model.symm (F (model x))
      rw [← exactPoint,model.symm_apply_apply]
    exact read ▸ pBoundary
  · intro p pBoundary
    have atImage : model p ∈ F '' Schoenflies.modelCurve :=
      image.symm.subset ⟨p,pBoundary,rfl⟩
    obtain ⟨q,qBoundary,qMatch⟩ := atImage
    obtain ⟨x,xShell,xMatch⟩ := image_unitSphere_euclideanCoordinates.symm.subset qBoundary
    refine ⟨x,xShell,?_⟩
    change model.symm (F (model x)) = p
    rw [xMatch,qMatch,model.symm_apply_apply]

end PlanarHom.MultiGraph
