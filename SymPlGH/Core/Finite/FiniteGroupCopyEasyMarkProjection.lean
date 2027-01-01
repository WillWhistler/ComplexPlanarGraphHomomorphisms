module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseSurjectiveDescent
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset

/-!
# Projecting a quadratic-coset table through a finite fiber

An exact table factorization through an additive projection carries
the zero-or-quadratic-coset property to the projected table. The
factorization itself forces the phase to agree on projection fibers;
the generic surjective phase-descent theorem supplies the target
quadratic phase.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {L A : Type*} [AddCommGroup L] [AddCommGroup A]

/-- Lift the restriction of an additive projection to a support
subgroup into its exact image subgroup. -/
def groupCopySupportImageHom
    (K : AddSubgroup L) (π : L →+ A) :
    K →+ K.map π where
  toFun x := ⟨π x.val, ⟨x.val, x.property, rfl⟩⟩
  map_zero' := Subtype.ext π.map_zero
  map_add' x y := Subtype.ext (π.map_add x.val y.val)

/-- The support image map is surjective. -/
theorem groupCopySupportImageHom_surjective
    (K : AddSubgroup L) (π : L →+ A) :
    Function.Surjective (groupCopySupportImageHom K π) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := y.property
  refine ⟨⟨x, hx⟩, ?_⟩
  exact Subtype.ext hxy

/-- If a table is an exact scalar multiple of an easy mark on every
projected point and vanishes outside the projection range, it remains
an easy mark. The output support is the projected input support. -/
theorem groupCopyEasyMark_project
    (F : L → ℂ) (hF : GroupCopyEasyMark F)
    (π : L →+ A) (shift : A)
    (scalar : ℂ) (hscalar : scalar ≠ 0)
    (C : A → ℂ)
    (hfactor : ∀ x : L,
      C (shift + π x) = scalar * F x)
    (houtside : ∀ a : A,
      a - shift ∉ π.range → C a = 0) :
    GroupCopyEasyMark C := by
  classical
  rcases hF with hzero | hnonzero
  · left
    funext a
    by_cases ha : a - shift ∈ π.range
    · obtain ⟨x, hx⟩ := ha
      have hcoord : shift + π x = a := by
        rw [hx]
        abel
      rw [← hcoord, hfactor, hzero]
      simp
    · exact houtside a ha
  obtain ⟨hquad⟩ := hnonzero
  let K := hquad.subgroup
  let N : AddSubgroup A := K.map π
  let f : K →+ N := groupCopySupportImageHom K π
  have hsurj : Function.Surjective f :=
    groupCopySupportImageHom_surjective K π
  have hconstant (x y : K) (hxy : f x = f y) :
      hquad.phase x = hquad.phase y := by
    have hval := congrArg Subtype.val hxy
    change π x.val = π y.val at hval
    have hcoord : shift + π (hquad.shift + x.val) =
        shift + π (hquad.shift + y.val) := by
      simp only [map_add, hval]
    have hfactorx := hfactor (hquad.shift + x.val)
    have hfactory := hfactor (hquad.shift + y.val)
    rw [hcoord, hfactory] at hfactorx
    rw [hquad.on_coset x, hquad.on_coset y] at hfactorx
    apply mul_left_cancel₀ (mul_ne_zero hscalar hquad.scalar_ne_zero)
    calc
      (scalar * hquad.scalar) * hquad.phase x =
          scalar * (hquad.scalar * hquad.phase x) := by ring
      _ = scalar * (hquad.scalar * hquad.phase y) := hfactorx.symm
      _ = (scalar * hquad.scalar) * hquad.phase y := by ring
  obtain ⟨phaseN, hphaseN, hdesc⟩ :=
    hquad.phase_quadratic.exists_descend_of_fiber_constant
      f hsurj hconstant
  right
  refine ⟨{
    subgroup := N
    shift := shift + π hquad.shift
    scalar := scalar * hquad.scalar
    scalar_ne_zero := mul_ne_zero hscalar hquad.scalar_ne_zero
    phase := phaseN
    phase_quadratic := hphaseN
    on_coset := ?_
    outside_coset := ?_
  }⟩
  · intro z
    obtain ⟨x, hx⟩ := hsurj z
    have hz : z.val = π x.val := by
      have := congrArg Subtype.val hx
      exact this.symm
    have hcoord :
        (shift + π hquad.shift) + z.val =
          shift + π (hquad.shift + x.val) := by
      rw [hz, map_add]
      abel
    rw [hcoord, hfactor, hquad.on_coset]
    have hphase : phaseN z = hquad.phase x := by
      rw [← hx]
      exact hdesc x
    rw [hphase]
    ring
  · intro a ha
    by_cases hrange : a - shift ∈ π.range
    · obtain ⟨x, hx⟩ := hrange
      have hcoord : shift + π x = a := by
        rw [hx]
        abel
      have hxoutside : x - hquad.shift ∉ K := by
        intro hinside
        apply ha
        have heq : a - (shift + π hquad.shift) =
            π (x - hquad.shift) := by
          rw [← hcoord, map_sub]
          abel
        rw [heq]
        exact ⟨x - hquad.shift, hinside, rfl⟩
      rw [← hcoord, hfactor, hquad.outside_coset x hxoutside, mul_zero]
    · exact houtside a hrange

end SymPlGH.Core
