module

public import SymPlGH.Core.IdempotentCompletionMonoidal
public import SymPlGH.Literature.CompactOpeningPointedCorners

/-!
# The groupoid of invertible point cuts

The left and right unit points of an invertible cut are related by unit
transport. The label action groupoid presents these cuts, and the quotient
identifies parallel cuts exactly by their isomorphisms in the idempotent
completion. Its composition is represented by actual tensor products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents
open scoped Classical

universe u v a p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A : Type a} [Group A]

/-- The invertible representative family used in the compact orbit construction. -/
structure PointCutLabels (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (A : Type a) [Group A] where
  obj : A → C
  inverse : ∀ a, TensorInverse (obj a)
  unitIso : obj 1 ≅ 𝟙_ C
  tensorIso : ∀ a b, obj a ⊗ obj b ≅ obj (a * b)

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type p}

omit [MonoidalCategory C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An isomorphism of a live corner has a nonzero underlying arrow. -/
theorem karoubiIso_hom_ne_zero {X Y : Karoubi C} (i : X ≅ Y) (live : X.p ≠ 0) : i.hom.f ≠ 0 := by
  intro zero
  have split := congrArg Karoubi.Hom.f i.hom_inv_id
  rw [Karoubi.comp_f, Karoubi.id_f, zero, Limits.zero_comp] at split
  exact live split.symm

namespace UnitPointChart

variable (chart : UnitPointChart (C := C) P)

/-- The actual right cut in the idempotent completion. -/
def cutObject (X : C) (x : P) : Karoubi C := ⟨X, chart.cut X x, chart.cut_idempotent X x⟩

/-- An explicit corner isomorphism gives an isomorphism in the idempotent completion. -/
def cutObjectIso {X Y : C} {x y : P} (i : IdempotentCornerIso (chart.cut X x) (chart.cut Y y)) :
    chart.cutObject X x ≅ chart.cutObject Y y where
  hom := ⟨i.hom, i.hom_corner⟩
  inv := ⟨i.inv, i.inv_corner⟩
  hom_inv_id := Karoubi.hom_ext _ _ i.hom_inv_id
  inv_hom_id := Karoubi.hom_ext _ _ i.inv_hom_id

/-- Restrict an ambient isomorphism to any right point. -/
def cutObjectMapIso {X Y : C} (i : X ≅ Y) (x : P) : chart.cutObject X x ≅ chart.cutObject Y x :=
  IdempotentCompletion.cornerIso i (rightUnitEnd_natural i.hom (chart.point x))

end UnitPointChart

namespace PointCutLabels

variable (L : PointCutLabels C A)
variable (chart : UnitPointChart (C := C) P)

/-- Transport along the inverse of the unit label is the identity. -/
@[simp] theorem transport_unit (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear (L.inverse 1) u = u := by
  rw [unitTransportLinear_iso (L.inverse 1) TensorInverse.unit L.unitIso]
  apply (rightUnitEnd_bijective (TensorInverse.unit (C := C))).injective
  rw [rightUnitEnd_unitTransport, leftUnitEnd_unit, rightUnitEnd_unit]

/-- Transport along the inverse of a product label is the composite of the transports. -/
theorem transport_mul (b c : A) (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear (L.inverse (b * c)) u =
      unitTransportLinear (L.inverse c) (unitTransportLinear (L.inverse b) u) := by
  rw [← unitTransportLinear_tensor,
    unitTransportLinear_iso ((L.inverse b).tensor (L.inverse c)) (L.inverse (b * c)) (L.tensorIso b c)]

/-- An invertible label cut with the specified left and right unit point. -/
@[ext] structure Arrow (chart : UnitPointChart (C := C) P) (L : PointCutLabels C A) (x y : P) where
  label : A
  matching : unitTransportLinear (L.inverse label) (chart.point x) = chart.point y

/-- The unit chart points viewed as vertices of the label action groupoid. -/
@[ext] structure Point (_chart : UnitPointChart (C := C) P) (_L : PointCutLabels C A) where
  val : P

instance [Finite P] : Finite (Point chart L) :=
  Finite.of_injective Point.val (fun _ _ e => Point.ext e)

namespace Arrow

variable {L chart} {x y z : P}

/-- The cut object of an arrow in the label action groupoid. -/
def cut (f : Arrow chart L x y) : Karoubi C := chart.cutObject (L.obj f.label) y

/-- An arrow of the point-cut groupoid carries the left unit point at its source to the cut at its
    target. -/
theorem passes (f : Arrow chart L x y) :
    leftUnitEnd (L.obj f.label) (chart.point x) = chart.cut (L.obj f.label) y := by
  first | rw [UnitPointChart.cut, ← rightUnitEnd_unitTransport (L.inverse f.label), f.matching] | (rw [UnitPointChart.cut]; dsimp only; rw [← rightUnitEnd_unitTransport (L.inverse f.label), f.matching])

/-- The identity label at a point. -/
def id (x : P) : Arrow chart L x x := ⟨1, L.transport_unit (chart.point x)⟩

/-- The group product gives composition in the label action groupoid. -/
def comp (f : Arrow chart L x y) (g : Arrow chart L y z) : Arrow chart L x z :=
  ⟨f.label * g.label, by rw [L.transport_mul, f.matching, g.matching]⟩

/-- The inverse label reverses the two points of an arrow. -/
def inv (f : Arrow chart L x y) : Arrow chart L y x :=
  ⟨f.label⁻¹, by rw [← f.matching, ← L.transport_mul, mul_inv_cancel, L.transport_unit]⟩

/-- The tensor projection of a matching pair is its product right cut. -/
theorem tensor_cut_eq (f : Arrow chart L x y) (g : Arrow chart L y z) :
    IdempotentCompletion.tensorObj f.cut g.cut =
      chart.cutObject (L.obj f.label ⊗ L.obj g.label) z := by
  refine Karoubi.ext (P := IdempotentCompletion.tensorObj f.cut g.cut)
    (Q := chart.cutObject (L.obj f.label ⊗ L.obj g.label) z) rfl ?_
  change (chart.cut (L.obj f.label) y ⊗ₘ chart.cut (L.obj g.label) z) ≫
      𝟙 (L.obj f.label ⊗ L.obj g.label) =
    𝟙 (L.obj f.label ⊗ L.obj g.label) ≫ chart.cut (L.obj f.label ⊗ L.obj g.label) z
  rw [Category.id_comp, Category.comp_id]
  exact chart.cut_tensor (L.obj f.label) (L.obj g.label) y z g.passes

/-- A matching tensor product is the cut of the product label. -/
def compIso (f : Arrow chart L x y) (g : Arrow chart L y z) :
    IdempotentCompletion.tensorObj f.cut g.cut ≅ (f.comp g).cut :=
  IdempotentCompletion.cornerIso (L.tensorIso f.label g.label) (by
    change (chart.cut (L.obj f.label) y ⊗ₘ chart.cut (L.obj g.label) z) ≫ _ =
      _ ≫ chart.cut (L.obj (f.label * g.label)) z
    rw [chart.cut_tensor (L.obj f.label) (L.obj g.label) y z g.passes,
      UnitPointChart.cut, rightUnitEnd_natural]
    rfl)

/-- The identity arrow is represented by the indicated unit projection. -/
def idIso (x : P) : (id (chart := chart) (L := L) x).cut ≅ chart.cutObject (𝟙_ C) x :=
  chart.cutObjectMapIso L.unitIso x

end Arrow

/-- The action groupoid before identifying isomorphic cuts. -/
instance : Groupoid.{a} (Point chart L) where
  Hom x y := Arrow chart L x.val y.val
  id x := Arrow.id x.val
  comp f g := Arrow.comp f g
  inv f := Arrow.inv f
  id_comp f := Arrow.ext (one_mul f.label)
  comp_id f := Arrow.ext (mul_one f.label)
  assoc f g h := Arrow.ext (mul_assoc f.label g.label h.label)
  inv_comp f := Arrow.ext (inv_mul_cancel f.label)
  comp_inv f := Arrow.ext (mul_inv_cancel f.label)

instance [Finite A] (x y : Point chart L) : Finite (x ⟶ y) :=
  Finite.of_injective Arrow.label (fun _ _ e => Arrow.ext e)

/-- The cut isomorphism relation on parallel labelled arrows. -/
def cutIsoRel : HomRel (Point chart L) := fun _ _ f g => Nonempty (Arrow.cut f ≅ Arrow.cut g)

/-- The monoidal structure on `Karoubi C`. -/
local instance pointCutGroupoidMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal

instance : Congruence (L.cutIsoRel chart) where
  equivalence := ⟨fun f => ⟨Iso.refl (Arrow.cut f)⟩, fun ⟨i⟩ => ⟨i.symm⟩,
    fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩
  comp_left f := by
    rintro g h ⟨i⟩
    exact ⟨(Arrow.compIso f g).symm ≪≫ (Iso.refl (Arrow.cut f) ⊗ᵢ i) ≪≫ Arrow.compIso f h⟩
  comp_right := by
    rintro _ _ _ f h g ⟨i⟩
    exact ⟨(Arrow.compIso f g).symm ≪≫ (i ⊗ᵢ Iso.refl (Arrow.cut g)) ≪≫ Arrow.compIso h g⟩

/-- The actual groupoid whose arrows are isomorphism classes of invertible cuts. -/
abbrev CutGroupoid := CategoryTheory.Quotient (L.cutIsoRel chart)

/-- The cut class of a labelled arrow. -/
abbrev classFunctor : Point chart L ⥤ L.CutGroupoid chart :=
  CategoryTheory.Quotient.functor (L.cutIsoRel chart)

instance [Finite P] : Finite (L.CutGroupoid chart) :=
  Finite.of_injective CategoryTheory.Quotient.as (fun _ _ e => CategoryTheory.Quotient.ext e)

instance [Finite A] (x y : L.CutGroupoid chart) : Finite (x ⟶ y) :=
  Finite.of_surjective (fun f : x.as ⟶ y.as => (L.classFunctor chart).map f)
    (L.classFunctor chart).map_surjective

/-- Cut representatives of parallel arrows are identified exactly by isomorphism. -/
theorem class_eq_iff {x y : Point chart L} (f g : x ⟶ y) :
    (L.classFunctor chart).map f = (L.classFunctor chart).map g ↔
      Nonempty (Arrow.cut f ≅ Arrow.cut g) :=
  CategoryTheory.Quotient.functor_map_eq_iff (L.cutIsoRel chart) f g

/-- Choose an actual labelled representative of a groupoid arrow. -/
def representative {x y : L.CutGroupoid chart} (f : x ⟶ y) : x.as ⟶ y.as :=
  ((L.classFunctor chart).map_surjective f).choose

/-- The class functor sends the representative of a morphism of the cut groupoid back to that
    morphism. -/
@[simp]
theorem class_representative {x y : L.CutGroupoid chart} (f : x ⟶ y) :
    (L.classFunctor chart).map (L.representative chart f) = f :=
  ((L.classFunctor chart).map_surjective f).choose_spec

/-- The tensor product of chosen cuts represents the composite groupoid arrow. -/
def representativeCompIso {x y z : L.CutGroupoid chart} (f : x ⟶ y) (g : y ⟶ z) :
    Arrow.cut (L.representative chart f) ⊗ Arrow.cut (L.representative chart g) ≅
      Arrow.cut (L.representative chart (f ≫ g)) :=
  Arrow.compIso (L.representative chart f) (L.representative chart g) ≪≫
    ((L.class_eq_iff chart _ _).mp (by
      change (L.classFunctor chart).map (L.representative chart f ≫ L.representative chart g) = _
      simp only [Functor.map_comp, class_representative])).some

/-- The chosen identity cut represents the corresponding summand of the tensor unit. -/
def representativeUnitIso (x : L.CutGroupoid chart) :
    Arrow.cut (L.representative chart (𝟙 x)) ≅ chart.cutObject (𝟙_ C) x.as.val :=
  ((L.class_eq_iff chart _ (𝟙 x.as)).mp (by rw [class_representative]; rfl)).some ≪≫
    Arrow.idIso x.as.val

/-- The chosen inverse arrow has a two-sided local inverse isomorphism. -/
def representativeInverseIso {x y : L.CutGroupoid chart} (f : x ⟶ y) :
    (Arrow.cut (L.representative chart f) ⊗ Arrow.cut (L.representative chart (Groupoid.inv f)) ≅
      chart.cutObject (𝟙_ C) x.as.val) ×
    (Arrow.cut (L.representative chart (Groupoid.inv f)) ⊗ Arrow.cut (L.representative chart f) ≅
      chart.cutObject (𝟙_ C) y.as.val) :=
  ⟨L.representativeCompIso chart f (Groupoid.inv f) ≪≫
    eqToIso (congrArg (fun g => Arrow.cut (L.representative chart g)) (Groupoid.comp_inv f)) ≪≫
    L.representativeUnitIso chart x,
   L.representativeCompIso chart (Groupoid.inv f) f ≪≫
    eqToIso (congrArg (fun g => Arrow.cut (L.representative chart g)) (Groupoid.inv_comp f)) ≪≫
    L.representativeUnitIso chart y⟩

/-- The roster of all arrows of the quotient groupoid, with their endpoints. -/
abbrev ArrowRoster := Σ x : L.CutGroupoid chart, Σ y : L.CutGroupoid chart, x ⟶ y

instance [Finite P] [Finite A] : Finite (L.ArrowRoster chart) := inferInstance

/-- The cut object chosen in each isomorphism class. -/
def rosterObj (r : L.ArrowRoster chart) : Karoubi C := Arrow.cut (L.representative chart r.2.2)

/-- The class of a given label at a right point. -/
def rosterAt [Fintype P] (b : A) (y : P) : L.ArrowRoster chart :=
  let h := chart.exists_matching_point (L.inverse b) y
  ⟨(L.classFunctor chart).obj ⟨h.choose⟩, (L.classFunctor chart).obj ⟨y⟩,
    (L.classFunctor chart).map (show (⟨h.choose⟩ : Point chart L) ⟶ ⟨y⟩ from
      ⟨b, h.choose_spec.1⟩)⟩

/-- Each original cut is isomorphic to the selected representative of its class. -/
def rosterAtIso [Fintype P] (b : A) (y : P) :
    chart.cutObject (L.obj b) y ≅ L.rosterObj chart (L.rosterAt chart b y) := by
  let h := chart.exists_matching_point (L.inverse b) y
  let x : Point chart L := ⟨h.choose⟩
  let z : Point chart L := ⟨y⟩
  let f : x ⟶ z := ⟨b, h.choose_spec.1⟩
  change Arrow.cut f ≅ Arrow.cut (L.representative chart ((L.classFunctor chart).map f))
  exact ((L.class_eq_iff chart f _).mp (L.class_representative chart ((L.classFunctor chart).map f)).symm).some

private theorem leftUnitPoint_orthogonal (W : C) {x y : P} (ne : x ≠ y) :
    leftUnitEnd W (chart.point x) ≫ leftUnitEnd W (chart.point y) = 0 := by
  have comp := congrArg End.asHom
    (map_mul (leftUnitEndAlgHom W) (End.of (chart.point y)) (End.of (chart.point x)))
  change leftUnitEnd W (chart.point x ≫ chart.point y) =
    leftUnitEnd W (chart.point x) ≫ leftUnitEnd W (chart.point y) at comp
  rw [chart.point_comp, ite_eq_right ne] at comp
  exact comp.symm.trans (congrArg End.asHom (map_zero (leftUnitEndAlgHom W)))

/-- A nonzero arrow of cuts preserves both of their unit points. -/
theorem Arrow.endpoints_of_nonzero {x y x' y' : P} (f : Arrow chart L x y) (g : Arrow chart L x' y')
    (i : f.cut ⟶ g.cut) (live : i.f ≠ 0) : x = x' ∧ y = y' := by
  let h : L.obj f.label ⟶ L.obj g.label := i.f
  have hLive : h ≠ 0 := live
  have support : chart.cut (L.obj f.label) y ≫ h ≫ chart.cut (L.obj g.label) y' = h := i.comm
  constructor
  · by_contra ne
    apply hLive
    have balances : chart.cut (L.obj f.label) y ≫ h =
        h ≫ leftUnitEnd (L.obj g.label) (chart.point x) := by
      rw [← f.passes, leftUnitEnd_natural]
    calc
      h = chart.cut (L.obj f.label) y ≫ h ≫ chart.cut (L.obj g.label) y' := support.symm
      _ = h ≫ (leftUnitEnd (L.obj g.label) (chart.point x) ≫
          leftUnitEnd (L.obj g.label) (chart.point x')) := by
        rw [← Category.assoc, balances, ← g.passes, Category.assoc]
      _ = 0 := by rw [leftUnitPoint_orthogonal chart _ ne, Limits.comp_zero]
  · by_contra ne
    apply hLive
    have balances : chart.cut (L.obj f.label) y ≫ h = h ≫ chart.cut (L.obj g.label) y :=
      rightUnitEnd_natural h (chart.point y)
    calc
      h = chart.cut (L.obj f.label) y ≫ h ≫ chart.cut (L.obj g.label) y' := support.symm
      _ = h ≫ (chart.cut (L.obj g.label) y ≫ chart.cut (L.obj g.label) y') := by
        rw [← Category.assoc, balances, Category.assoc]
      _ = 0 := by rw [chart.cut_comp, ite_eq_right ne, Limits.comp_zero]

end PointCutLabels
end SymPlGH.CompactOpening
