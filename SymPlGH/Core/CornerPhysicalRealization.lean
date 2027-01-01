module

public import SymPlGH.Core.ConcreteMatrixCategorySemisimple
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Realization on the ranges of the diagram idempotents
-/

@[expose] public section

namespace SymPlGH

open CategoryTheory CategoryTheory.Category CategoryTheory.Idempotents

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C] (H : C ⥤ ModuleCat.{0} ℂ)

/-- The range of the realized idempotent of an object of the Karoubi envelope. -/
def physicalCornerRange (P : Karoubi C) : Submodule ℂ (H.obj P.X) :=
  (H.map P.p).hom.range

/-- The projection onto the range of the realized idempotent. -/
def physicalCornerProjection (P : Karoubi C) : H.obj P.X →ₗ[ℂ] physicalCornerRange H P :=
  (H.map P.p).hom.rangeRestrict

/-- Elements of the physical corner range are fixed by the idempotent. -/
theorem physicalCornerRange_fixed (P : Karoubi C) (x : physicalCornerRange H P) :
    H.map P.p (x : H.obj P.X) = x := by
  obtain ⟨y, read⟩ := x.property
  change H.map P.p y = (x : H.obj P.X) at read
  rw [← read]
  have idempotent := congrArg (fun f : P.X ⟶ P.X => H.map f y) P.idem
  simpa only [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply] using idempotent

def physicalCornerMap {P Q : Karoubi C} (f : P ⟶ Q) :
    physicalCornerRange H P →ₗ[ℂ] physicalCornerRange H Q :=
  ((H.map f.f).hom.comp (physicalCornerRange H P).subtype).codRestrict
    (physicalCornerRange H Q) (fun x => by
      refine ⟨H.map f.f (x : H.obj P.X), ?_⟩
      have shape := congrArg (fun g : P.X ⟶ Q.X => H.map g (x : H.obj P.X)) (Karoubi.comp_p f)
      change H.map Q.p (H.map f.f (x : H.obj P.X)) = H.map f.f (x : H.obj P.X)
      simpa only [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply] using shape)

/-- Apply the original physical map and take its value in the
target idempotent range. -/
def physicalCornerRealization : Karoubi C ⥤ ModuleCat.{0} ℂ where
  obj P := ModuleCat.of ℂ (physicalCornerRange H P)
  map f := ModuleCat.ofHom (physicalCornerMap H f)
  map_id P := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact physicalCornerRange_fixed H P x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change H.map (f.f ≫ g.f) (x : H.obj _) = H.map g.f (H.map f.f (x : H.obj _))
    rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply]

instance [H.Faithful] : (physicalCornerRealization H).Faithful where
  map_injective := by
    intro P Q f g h
    apply Karoubi.hom_ext
    apply H.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have same := congrArg (fun L : (physicalCornerRealization H).obj P ⟶
          (physicalCornerRealization H).obj Q =>
        Subtype.val (L (physicalCornerProjection H P x) : physicalCornerRange H Q)) h
    change H.map f.f (H.map P.p x) = H.map g.f (H.map P.p x) at same
    have recover (k : P ⟶ Q) : H.map k.f (H.map P.p x) = H.map k.f x := by
      have hit := congrArg (fun a : P.X ⟶ Q.X => H.map a x) (Karoubi.p_comp k)
      simpa only [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply] using hit
    rwa [recover f, recover g] at same

instance [Preadditive C] [H.Additive] : (physicalCornerRealization H).Additive where
  map_add := by
    intro P Q f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let v : H.obj P.X := Subtype.val (x : physicalCornerRange H P)
    change H.map (f.f + g.f) v = H.map f.f v + H.map g.f v
    rw [H.map_add]
    rfl

/-- The realisation on the ranges of the idempotents is complex linear. -/
theorem physicalCornerRealization_linear [Preadditive C] [Linear ℂ C] [H.Linear ℂ] :
    letI := karoubiLinear (C := C) ℂ
    (physicalCornerRealization H).Linear ℂ := by
  let : Linear ℂ (Karoubi C) := karoubiLinear ℂ
  constructor
  intro P Q f r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let v : H.obj P.X := Subtype.val (x : physicalCornerRange H P)
  change H.map (r • f.f) v = r • H.map f.f v
  rw [H.map_smul]
  rfl

end

end SymPlGH
