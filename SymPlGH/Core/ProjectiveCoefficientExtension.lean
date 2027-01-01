module

public import SymPlGH.Core.ProjectiveFrame

/-!
# Reflecting projective rays under field extension

A scalar relation between two tables with entries in the original
field can be read at one nonzero coordinate.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

variable {X K L : Type} [Field K] [Field L]

private theorem projectiveRay_eq_of_coefficientMap (embed : K →+* L) (f g : X → K)
    (equal : projectiveRay L (embed ∘ f) = projectiveRay L (embed ∘ g)) :
    projectiveRay K f = projectiveRay K g := by
  obtain ⟨c,scaled⟩ := (projectiveRay_eq_iff L _ _).mp equal
  have value (x : X) : (c : L) * embed (f x) = embed (g x) := by
    simpa only [Units.smul_def,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using congrFun scaled x
  rcases eq_or_ne f 0 with rfl | nonzero
  · have zero : g = 0 := by
      funext x
      apply embed.injective
      simpa using (value x).symm
    rw [zero]
  · obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! allZero
      exact nonzero (funext allZero)
    have xImage : embed (f x) ≠ 0 := (map_ne_zero embed).mpr hx
    have gx : g x ≠ 0 := by
      intro zero
      have read := value x
      rw [zero,map_zero] at read
      exact mul_ne_zero c.ne_zero xImage read
    have coefficient : embed (g x / f x) = c := by
      rw [map_div₀ embed,← value x,mul_div_cancel_right₀ _ xImage]
    apply (projectiveRay_eq_iff K f g).mpr
    refine ⟨Units.mk0 (g x / f x) (div_ne_zero gx hx),?_⟩
    funext y
    apply embed.injective
    change embed ((g x / f x) * f y) = embed (g y)
    rw [map_mul,coefficient,value]

/-- The span over `L` of the image of the projective ray of `f` is the projective ray of the image
    of `f`. -/
theorem span_coefficientMap_ray (embed : K →+* L) (f : X → K) :
    Submodule.span L ((fun g : X → K => embed ∘ g) '' (projectiveRay K f : Set (X → K))) =
      projectiveRay L (embed ∘ f) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hg
    have mapped : embed ∘ (a • f) = embed a • (embed ∘ f) := by
      funext x
      exact map_mul embed a (f x)
    change embed ∘ (a • f) ∈ projectiveRay L (embed ∘ f)
    rw [mapped]
    exact (projectiveRay L (embed ∘ f)).smul_mem _
      (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact Submodule.subset_span ⟨f,Submodule.subset_span (Set.mem_singleton _),rfl⟩

/-- Finiteness of the extended rays implies finiteness of the
original rays, including the ray of the zero table. -/
theorem finite_projectiveRays_of_coefficientMap (embed : K →+* L) (values : Set (X → K))
    (finite : (projectiveRay L '' ((fun f : X → K => embed ∘ f) '' values)).Finite) :
    (projectiveRay K '' values).Finite := by
  let lift (ray : Submodule K (X → K)) :=
    Submodule.span L ((fun f : X → K => embed ∘ f) '' (ray : Set (X → K)))
  have image : (lift '' (projectiveRay K '' values)).Finite := by
    apply finite.subset
    rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨embed ∘ f,⟨f,hf,rfl⟩,(span_coefficientMap_ray embed f).symm⟩
  apply Set.Finite.of_finite_image image
  rintro _ ⟨f,_,rfl⟩ _ ⟨g,_,rfl⟩ equal
  change Submodule.span L _ = Submodule.span L _ at equal
  rw [span_coefficientMap_ray,span_coefficientMap_ray] at equal
  exact projectiveRay_eq_of_coefficientMap embed f g equal

end SymPlGH
