module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseShift
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
/-!
# Affine pullback of quadratic-coset marks

An additive substitution pulls the support of a quadratic-coset mark
back to an affine subgroup. If that support is empty, the pulled-back
mark is zero. This is the algebraic substitution step for the finite
group-copy evaluator. No physical gadget is asserted here.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The support map on the preimage of a subgroup under an additive
homomorphism. -/
def groupCopySupportComapHom
    (L : AddSubgroup A) (f : B →+ A) :
    L.comap f →+ L where
  toFun x := ⟨f x.val, x.property⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' := by
    intro x y
    apply Subtype.ext
    exact f.map_add x.val y.val

/-- Pull back a quadratic-coset mark through an additive map when a
point of the pulled-back support has been supplied. The new scalar
includes the phase at that point. -/
noncomputable def GroupCopyQuadraticOnCoset.compAddHomAt
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark)
    (f : B →+ A) (b₀ : B)
    (hb₀ : f b₀ - hmark.shift ∈ hmark.subgroup) :
    GroupCopyQuadraticOnCoset (fun b => mark (f b)) := by
  let M : AddSubgroup B := hmark.subgroup.comap f
  let g : M →+ hmark.subgroup :=
    groupCopySupportComapHom hmark.subgroup f
  let a₀ : hmark.subgroup := ⟨f b₀ - hmark.shift, hb₀⟩
  refine {
    subgroup := M
    shift := b₀
    scalar := hmark.scalar * hmark.phase a₀
    scalar_ne_zero := mul_ne_zero hmark.scalar_ne_zero
      (hmark.phase_quadratic.ne_zero a₀)
    phase := fun x => groupCopyShiftPhase hmark.phase a₀ (g x)
    phase_quadratic := (hmark.phase_quadratic.shift a₀).comp g
    on_coset := ?_
    outside_coset := ?_
  }
  · intro x
    have hcoordinate :
        f (b₀ + x.val) = hmark.shift + (a₀ + g x).val := by
      change f (b₀ + x.val) =
        hmark.shift + (f b₀ - hmark.shift + f x.val)
      rw [map_add]
      abel
    rw [hcoordinate, hmark.on_coset (a₀ + g x)]
    change hmark.scalar * hmark.phase (a₀ + g x) =
      (hmark.scalar * hmark.phase a₀) *
        groupCopyShiftPhase hmark.phase a₀ (g x)
    unfold groupCopyShiftPhase
    field_simp [hmark.phase_quadratic.ne_zero a₀]
  · intro b houtside
    apply hmark.outside_coset
    intro hinside
    apply houtside
    change f (b - b₀) ∈ hmark.subgroup
    rw [map_sub]
    have hsub : f b - f b₀ =
        (f b - hmark.shift) - (f b₀ - hmark.shift) := by
      abel
    rw [hsub]
    exact hmark.subgroup.sub_mem hinside hb₀

/-- The zero-inclusive easy class is closed under arbitrary additive
pullback. Empty inverse-image support gives exactly the zero mark. -/
theorem groupCopyEasyMark_compAddHom
    {mark : A → ℂ}
    (hmark : GroupCopyEasyMark mark)
    (f : B →+ A) :
    GroupCopyEasyMark (fun b => mark (f b)) := by
  classical
  rcases hmark with hzero | hnonzero
  · left
    funext b
    simp [hzero]
  obtain ⟨hquad⟩ := hnonzero
  by_cases hex : ∃ b : B,
      f b - hquad.shift ∈ hquad.subgroup
  · obtain ⟨b₀, hb₀⟩ := hex
    exact Or.inr ⟨hquad.compAddHomAt f b₀ hb₀⟩
  · left
    funext b
    apply hquad.outside_coset
    intro hb
    exact hex ⟨b, hb⟩

/-- Translating the argument merely translates the support coset;
the phase and scalar retain their exact values. -/
def GroupCopyQuadraticOnCoset.translate
    {mark : A → ℂ}
    (hmark : GroupCopyQuadraticOnCoset mark)
    (a : A) :
    GroupCopyQuadraticOnCoset (fun x => mark (a + x)) where
  subgroup := hmark.subgroup
  shift := hmark.shift - a
  scalar := hmark.scalar
  scalar_ne_zero := hmark.scalar_ne_zero
  phase := hmark.phase
  phase_quadratic := hmark.phase_quadratic
  on_coset := by
    intro x
    have hcoordinate :
        a + (hmark.shift - a + x.val) =
          hmark.shift + x.val := by abel
    rw [hcoordinate]
    exact hmark.on_coset x
  outside_coset := by
    intro x hx
    apply hmark.outside_coset
    have hcoordinate :
        (a + x) - hmark.shift =
          x - (hmark.shift - a) := by abel
    rw [hcoordinate]
    exact hx

end SymPlGH.Core
