module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Retract
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The passage on a central retract

A splitting of a projection that commutes with every passage
inherits the half-braiding by compression.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable (Z : Center C) {E : C} (r : Retract E Z.1)

local notation "p" => (r.r ≫ r.i)
local notation "pass" U => (HalfBraiding.β (Sigma.snd Z) U)

def retractPassageIso
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p))
    (U : C) : E ⊗ U ≅ U ⊗ E where
  hom := (r.i ▷ U) ≫ (pass U).hom ≫ U ◁ r.r
  inv := (U ◁ r.i) ≫ (pass U).inv ≫ r.r ▷ U
  hom_inv_id := by
    calc
      _ = (r.i ▷ U) ≫ (pass U).hom ≫ (U ◁ p) ≫ (pass U).inv ≫ r.r ▷ U := by
        simp [Category.assoc, whiskerLeft_comp]
      _ = 𝟙 _ := by
        erw [← Category.assoc (pass U).hom, ← comm U]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        simp [← comp_whiskerRight, Category.assoc]
  inv_hom_id := by
    calc
      _ = (U ◁ r.i) ≫ (pass U).inv ≫ (p ▷ U) ≫ (pass U).hom ≫ U ◁ r.r := by
        simp [Category.assoc, comp_whiskerRight]
      _ = 𝟙 _ := by
        erw [← Category.assoc (p ▷ U), comm U]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        simp [← whiskerLeft_comp, Category.assoc]

/-- The compression of a central passage to a commuting retract. -/
def retractHalfBraiding
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p)) :
    HalfBraiding E where
  β := retractPassageIso Z r comm
  naturality := by
    intro U V f
    dsimp only [retractPassageIso]
    simp only [Category.assoc]
    erw [whisker_exchange_assoc, HalfBraiding.naturality_assoc, ← whisker_exchange]
  monoidal := by
    intro U V
    change (r.i ▷ (U ⊗ V)) ≫ (pass (U ⊗ V)).hom ≫ ((U ⊗ V) ◁ r.r) =
      (α_ E U V).inv ≫ (((r.i ▷ U) ≫ (pass U).hom ≫ U ◁ r.r) ▷ V) ≫
      (α_ U E V).hom ≫ (U ◁ ((r.i ▷ V) ≫ (pass V).hom ≫ V ◁ r.r)) ≫ (α_ U V E).inv
    rw [HalfBraiding.monoidal]
    calc
      _ = 𝟙 _ ⊗≫ (r.i ▷ U) ▷ V ⊗≫ (pass U).hom ▷ V ⊗≫
          U ◁ ((pass V).hom ≫ V ◁ r.r) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (r.i ▷ U) ▷ V ⊗≫ (pass U).hom ▷ V ⊗≫
          U ◁ ((p ▷ V) ≫ (pass V).hom ≫ V ◁ r.r) ⊗≫ 𝟙 _ := by
        erw [← Category.assoc (p ▷ V), comm V]
        simp [Category.assoc, ← whiskerLeft_comp]
      _ = _ := by
        simp only [comp_whiskerRight, whiskerLeft_comp]
        monoidal

/-- The selected object inherits its central structure with the
original half-braiding on the supported summand. -/
def centralRetractObject
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p)) :
    Center C := ⟨E, retractHalfBraiding Z r comm⟩

theorem inclusion_passage
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p))
    (U : C) :
    (r.i ▷ U) ≫ (pass U).hom =
      ((r.i ▷ U) ≫ (pass U).hom ≫ U ◁ r.r) ≫ U ◁ r.i := by
  simp only [Category.assoc, ← whiskerLeft_comp]
  erw [← comm U, ← Category.assoc, ← comp_whiskerRight]
  simp

/-- The splitting inclusion is a central morphism. -/
def centralRetractInclusion
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p)) :
    centralRetractObject Z r comm ⟶ Z where
  f := r.i
  comm := fun U => inclusion_passage Z r comm U

theorem retraction_passage
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p))
    (U : C) :
    (r.r ▷ U) ≫ (r.i ▷ U) ≫ (pass U).hom ≫ U ◁ r.r =
      (pass U).hom ≫ U ◁ r.r := by
  erw [← Category.assoc (r.r ▷ U), ← comp_whiskerRight,
    ← Category.assoc, comm U, Category.assoc, ← whiskerLeft_comp]
  simp

/-- The splitting retraction is a central morphism. -/
def centralRetractRetraction
    (comm : ∀ U : C, (p ▷ U) ≫ (pass U).hom = (pass U).hom ≫ (U ◁ p)) :
    Z ⟶ centralRetractObject Z r comm where
  f := r.r
  comm := fun U => retraction_passage Z r comm U

end SymPlGH
