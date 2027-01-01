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
# Checking a passage equation on generating host objects

For natural monoidal half-braidings, a morphism that passes the
generating host objects also passes their ordered tensor words and
retracts of those words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The centrality equation at a single host object. -/
def PassageEquation (X Y : Center C) (f : X.1 ⟶ Y.1) (U : C) : Prop :=
  (f ▷ U) ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ (U ◁ f)

/-- The half braiding of `X` with the unit object is the right unitor of `X` followed by the
    inverse left unitor. -/
theorem halfBraiding_unit_hom {X : C} (b : HalfBraiding X) :
    (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  let e : X ≅ X := (ρ_ X).symm ≪≫ b.β (𝟙_ C) ≪≫ λ_ X
  have idem : e.hom = e.hom ≫ e.hom := by
    have read := b.naturality (λ_ (𝟙_ C)).hom
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (X ◁ (λ_ (𝟙_ C)).hom ≫ (b.β (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((b.β (𝟙_ C)).hom ▷ (𝟙_ C)) ⊗≫ ((𝟙_ C) ◁ (b.β (𝟙_ C)).hom) ⊗≫ 𝟙 _ := by
        rw [read, b.monoidal]
        monoidal
      _ = _ := by monoidal
  have unit : e.hom = 𝟙 X := by
    apply (cancel_epi e.hom).mp
    exact idem.symm.trans (Category.comp_id _).symm
  have read := congrArg (fun f : X ⟶ X => (ρ_ X).hom ≫ f ≫ (λ_ X).inv) unit
  simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using read

/-- The passage equation descends along a retract. -/
theorem passageEquation_retract {X Y : Center C} {f : X.1 ⟶ Y.1} {U V : C}
    (r : Retract U V) (atV : PassageEquation X Y f V) :
    PassageEquation X Y f U := by
  unfold PassageEquation at *
  have read :
      ((f ▷ U) ≫ (Y.2.β U).hom) ≫ (r.i ▷ Y.1) =
        ((X.2.β U).hom ≫ (U ◁ f)) ≫ (r.i ▷ Y.1) := by
    calc
      _ = (f ▷ U) ≫ (Y.1 ◁ r.i) ≫ (Y.2.β V).hom := by
        rw [Category.assoc, ← HalfBraiding.naturality]
      _ = (X.1 ◁ r.i) ≫ (f ▷ V) ≫ (Y.2.β V).hom := by
        rw [whisker_exchange_assoc]
      _ = (X.1 ◁ r.i) ≫ (X.2.β V).hom ≫ (V ◁ f) := by rw [atV]
      _ = _ := by
        erw [HalfBraiding.naturality_assoc, ← whisker_exchange, Category.assoc]
  have cancel := congrArg (· ≫ r.r ▷ Y.1) read
  simpa only [Category.assoc, ← comp_whiskerRight, r.retract, id_whiskerRight,
    Category.comp_id] using cancel

end SymPlGH
