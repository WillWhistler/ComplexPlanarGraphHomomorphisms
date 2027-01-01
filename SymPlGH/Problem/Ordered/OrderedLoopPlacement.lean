module

public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
public import SymPlGH.Problem.ClosedFaceBoundaryExtension

/-!
# Attach an ordered graph to an actual simple loop

The boundary chart takes the round reference clock to the given loop
parameter for parameter and maps the whole closed disk. Every marked
point retains its original loop time.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Match a measured loop to the round chart with its original parameter. -/
theorem exists_roundRimChart_of_loop (H : Plane ≃ₜ Plane) (f : ℝ → Plane)
    (continuous : ContinuousOn f unitInterval) (closed : f 0 = f 1)
    (simple : InjOn f (Ico 0 1)) (rim : f '' unitInterval = frontier (homeomorphicClosedDisk H)) :
    ∃ J : Plane ≃ₜ Plane, homeomorphicClosedDisk J = homeomorphicClosedDisk H ∧
      ∀ t : I, roundRimTraversal J 1 t = f t := by
  let K := Homeomorph.refl Plane
  let coords := euclideanCoordinates.toHomeomorph
  let source := frontier (homeomorphicClosedDisk K)
  let target := frontier (homeomorphicClosedDisk H)
  let g (t : ℝ) := coords (roundRimPoint K ((1 : Circle) * Circle.exp (2*Real.pi*t)))
  let h := coords ∘ f
  have gRead (t : I) : g t = coords (roundRimTraversal K 1 t) := rfl
  have gLoop : Schoenflies.IsLoop g := by
    refine ⟨?_,?_,?_⟩
    · apply Continuous.continuousOn
      exact coords.continuous.comp ((roundRimPoint_continuous K).comp
        (continuous_const.mul (Circle.exp.continuous.comp (continuous_const.mul continuous_id))))
    · change g (↑(0 : I)) = g (↑(1 : I))
      rw [gRead,gRead,roundRimTraversal_zero,roundRimTraversal_one]
    · intro s hs t ht same
      let a : I := ⟨s,hs.1,hs.2.le⟩
      let b : I := ⟨t,ht.1,ht.2.le⟩
      have same' : g a = g b := same
      rw [gRead,gRead] at same'
      exact congrArg Subtype.val (roundRimTraversal_injOn_before_end K 1
        (show a < 1 from hs.2) (show b < 1 from ht.2) (coords.injective same'))
  have hLoop : Schoenflies.IsLoop h :=
    ⟨coords.continuous.comp_continuousOn continuous, congrArg coords closed,
      fun _ hs _ ht eq => simple hs ht (coords.injective eq)⟩
  have gImage : g '' unitInterval = coords '' source := by
    change g '' unitInterval = coords '' frontier (homeomorphicClosedDisk K)
    rw [← roundRimTraversal_range K 1]
    exact subset_antisymm
      (by rintro _ ⟨t,ht,rfl⟩; exact ⟨_,⟨⟨t,ht⟩,rfl⟩,(gRead ⟨t,ht⟩).symm⟩)
      (by rintro _ ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,t.prop,gRead t⟩)
  have hImage : h '' unitInterval = coords '' target := by
    change (coords ∘ f) '' unitInterval = coords '' frontier (homeomorphicClosedDisk H)
    rw [← rim,image_image]
    rfl
  obtain ⟨mark,read⟩ := gLoop.exists_homeomorph hLoop
  let before : source ≃ₜ g '' unitInterval :=
    (coords.image source).trans (Homeomorph.setCongr gImage.symm)
  let after : h '' unitInterval ≃ₜ target :=
    (Homeomorph.setCongr hImage).trans (coords.image target).symm
  obtain ⟨F,disk,boundary⟩ := exists_ambientFaceMap_of_boundaryHomeomorph K H
    (before.trans (mark.trans after))
  refine ⟨K.trans F,?_,fun t => ?_⟩
  · change (fun p => F (K p)) '' _ = _
    rw [← image_image]
    exact disk
  · let point : source := ⟨roundRimTraversal K 1 t,roundRimTraversal_on_frontier K 1 t⟩
    change F point.val = f t
    rw [boundary point]
    apply coords.injective
    change coords (coords.symm ((mark (before point)).val)) = h t
    rw [Homeomorph.apply_symm_apply]
    have old : before point = ⟨g t,mem_image_of_mem g t.prop⟩ := Subtype.ext (gRead t).symm
    rw [old]
    exact read t t.prop

end PlanarHom.MultiGraph

namespace SymPlGH.OrderedPortDrawing

open PlanarHom PlanarHom.MultiGraph Set unitInterval

variable {V E : Type} {n : ℕ} {G : MultiGraph V E} {ports : Fin n ↪ V}

/-- Put an ordered graph in the given disk at the exact named loop times. -/
theorem exists_placed_at_orderedLoopTimes (P : OrderedPortDrawing G ports)
    (H : Plane ≃ₜ Plane) (f : ℝ → Plane)
    (continuous : ContinuousOn f unitInterval) (closed : f 0 = f 1)
    (simple : InjOn f (Ico 0 1)) (rim : f '' unitInterval = frontier (homeomorphicClosedDisk H))
    (time : Fin n → ℝ) (ordered : StrictMono time) (inside : ∀ i, time i ∈ Ioo 0 1) :
    ∃ placed : PlaneDrawing G,
      (∀ i, placed.point (ports i) = f (time i)) ∧
      (∀ v, placed.point v ∈ homeomorphicClosedDisk H) ∧
      (∀ v ∉ range ports, placed.point v ∈ interior (homeomorphicClosedDisk H)) ∧
      (∀ e t, Inside t → placed.curve e t ∈ interior (homeomorphicClosedDisk H)) ∧
      placed.support ∩ frontier (homeomorphicClosedDisk H) = range (f ∘ time) := by
  obtain ⟨J,disk,read⟩ := exists_roundRimChart_of_loop H f continuous closed simple rim
  let clock (i : Fin n) : I := ⟨time i,Ioo_subset_Icc_self (inside i)⟩
  obtain ⟨placed,portsRead,vertices,privateVertices,curves,frontierRead⟩ :=
    P.exists_placed_at_roundRimTimes J 1 clock inside ordered
  rw [disk] at vertices privateVertices curves frontierRead
  exact ⟨placed,fun i => (portsRead i).trans (read (clock i)),vertices,privateVertices,curves,
    frontierRead.trans (congrArg range (funext (fun i => read (clock i))))⟩

end SymPlGH.OrderedPortDrawing
