module

public import SymPlGH.Paper.OddMomentWholeCut
public import SymPlGH.Paper.OddMomentSquaresReduce

/-!
# Lemma 43.6 (b) for every wire of the family

Section 43: every wire of the family is the range of a projection on an orthogonal sum of strings of the generating
wires `P` (`GeneratedByWires`), so (b) for the strings of the wires `P` gives (b) for every wire. In the symmetric
ranges of a unit projection `e` in which every range is symmetric:

* the maps of the family between ranges of identities, carried into the symmetric ranges (`liftM`), with their
  compositions, adjoints and sums, and the orthogonal sums carried along (`liftDecomp`);
* a wire is the range of a projection on the range of the identity of its underlying wire (`wireι`), and the range
  of the identity of a string of wires `P` is carried isometrically into the string of their ranges (`strι`);
* an isometry into an orthogonal sum of wires with isometric lists of blocks has one (`exists_isometryList_decomp`),
  and so has every wire of the symmetric ranges (`exists_isometryList_wire`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Fibres

universe u v

/-! ### Isometric lists of blocks through orthogonal sums -/

section Generic

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dd : MonoidalDagger K}
variable {κ Λ : Type} {R : κ → K} {D : Λ → K}

theorem blocks_comp_sum {A B : K} (f : A ⟶ B) (bl : List (Block R D B)) :
    ((bl.map fun b => (⟨b.1, b.2.1, f ≫ b.2.2⟩ : Block R D A)).map fun p => p.2.2 ≫ dd.adjoint p.2.2).sum =
      f ≫ (bl.map fun p => p.2.2 ≫ dd.adjoint p.2.2).sum ≫ dd.adjoint f := by
  induction bl with
  | nil => simp
  | cons b bl ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, dd.adjoint_comp, Preadditive.add_comp, Preadditive.comp_add]
    simp only [Category.assoc]

/-- **An isometry into an orthogonal sum of wires with isometric lists of blocks gives an isometric list.** -/
theorem exists_isometryList_decomp {X S : K} {n : ℕ} {A : Fin n → K} (Dc : OrthDecomp dd S n A) (ι : X ⟶ S)
    (hι : ι ≫ dd.adjoint ι = 𝟙 X) (hA : ∀ j, ∃ bl : List (Block R D (A j)), IsIsometryList dd bl) :
    ∃ bl : List (Block R D X), IsIsometryList dd bl := by
  choose bl hbl using hA
  refine ⟨(List.ofFn fun j => (bl j).map fun b => (⟨b.1, b.2.1, (ι ≫ dd.adjoint (Dc.ι j)) ≫ b.2.2⟩ : Block R D X)).flatten,
    ?_⟩
  unfold IsIsometryList at hbl ⊢
  simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [Finset.sum_congr rfl fun j _ => blocks_comp_sum (dd := dd) (ι ≫ dd.adjoint (Dc.ι j)) (bl j)]
  simp only [hbl, Category.id_comp, dd.adjoint_comp, dd.adjoint_adjoint, Category.assoc]
  rw [← Preadditive.comp_sum]
  have e : ∑ j, dd.adjoint (Dc.ι j) ≫ Dc.ι j ≫ dd.adjoint ι = 𝟙 S ≫ dd.adjoint ι := by
    rw [← Dc.total, Preadditive.sum_comp]
    simp only [Category.assoc]
  rw [e, Category.id_comp, hι]

end Generic

/-! ### Maps of the family carried into the symmetric ranges -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section Lift

variable {e : 𝟙_ C ⟶ 𝟙_ C} (hall : ∀ X : TargetRanges d, SymRange d e X)

local notation "dE" => DaggerKaroubi.monoidalDagger (symDagger d e)

/-- Maps of ranges of the symmetric ranges are equal when their underlying maps are. -/
theorem symC_ext {X Y : TargetRanges (symDagger d e)} {f g : X ⟶ Y} (h : f.hom.f.hom.hom.f = g.hom.f.hom.hom.f) :
    f = g :=
  symRange_hom_ext (ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ h))

/-- **The range of the identity of a wire, in the symmetric ranges.** -/
abbrev liftW (A : C) : TargetRanges (symDagger d e) := incl (symDagger d e) ⟨incl d A, hall _⟩

/-- **A map of the family, in the symmetric ranges.** -/
def liftM {A B : C} (g : A ⟶ B) : liftW hall A ⟶ liftW hall B :=
  fullMap (d := symDagger d e) rfl rfl (ObjectProperty.homMk (fullMap (d := d) rfl rfl g))

variable {hall}

theorem liftM_comp {A B E : C} (f : A ⟶ B) (g : B ⟶ E) : liftM hall (f ≫ g) = liftM hall f ≫ liftM hall g :=
  symC_ext rfl

theorem liftM_adjoint {A B : C} (f : A ⟶ B) : (dE).adjoint (liftM hall f) = liftM hall (d.adjoint f) :=
  symC_ext rfl

theorem liftM_id (A : C) : liftM hall (𝟙 A) = 𝟙 _ := symC_ext rfl

theorem liftM_zero {A B : C} : liftM hall (0 : A ⟶ B) = 0 := symC_ext rfl

theorem liftM_add {A B : C} (f g : A ⟶ B) : liftM hall (f + g) = liftM hall f + liftM hall g := symC_ext rfl

theorem liftM_sum {A B : C} {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    liftM hall (∑ j ∈ s, f j) = ∑ j ∈ s, liftM hall (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact liftM_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, liftM_add, ih]

variable (hall)

/-- **An orthogonal sum of the family, in the symmetric ranges.** -/
def liftDecomp {S : C} {n : ℕ} {A : Fin n → C} (Dc : OrthDecomp d S n A) :
    OrthDecomp dE (liftW hall S) n (fun j => liftW hall (A j)) where
  ι j := liftM hall (Dc.ι j)
  iso j := by rw [liftM_adjoint, ← liftM_comp, Dc.iso, liftM_id]
  orth j k h := by rw [liftM_adjoint, ← liftM_comp, Dc.orth j k h, liftM_zero]
  total := by
    simp only [liftM_adjoint, ← liftM_comp]
    rw [← liftM_sum, Dc.total, liftM_id]

/-- **A wire is the range of a projection on the range of the identity of its underlying wire.** -/
def wireι (X : TargetRanges (symDagger d e)) : X ⟶ liftW hall X.obj.X.obj.obj.X :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨X.obj.p.hom.hom.f, by
      change X.obj.X.obj.obj.p ≫ X.obj.p.hom.hom.f ≫ 𝟙 _ = _
      rw [Category.comp_id, Karoubi.p_comp]⟩), by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change X.obj.p.hom.hom.f ≫ X.obj.p.hom.hom.f ≫ 𝟙 _ = X.obj.p.hom.hom.f
    rw [Category.comp_id]
    exact congrArg (fun k => k.hom.hom.f) X.obj.idem⟩

theorem wireι_iso (X : TargetRanges (symDagger d e)) : wireι hall X ≫ (dE).adjoint (wireι hall X) = 𝟙 X := by
  apply symC_ext
  change X.obj.p.hom.hom.f ≫ d.adjoint X.obj.p.hom.hom.f = X.obj.p.hom.hom.f
  rw [show d.adjoint X.obj.p.hom.hom.f = X.obj.p.hom.hom.f from congrArg (fun k => k.hom.hom.f) X.property]
  exact congrArg (fun k => k.hom.hom.f) X.obj.idem

/-- The range of the identity of the unit. -/
def unitι' : liftW hall (𝟙_ C) ⟶ 𝟙_ (TargetRanges (symDagger d e)) :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨𝟙 (𝟙_ C), by
      change 𝟙 _ ≫ 𝟙 (𝟙_ C) ≫ 𝟙 _ = _
      simp⟩), by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change 𝟙 _ ≫ 𝟙 (𝟙_ C) ≫ 𝟙 _ = _
    simp⟩

/-- The range of the identity of a product, into the product of the ranges. -/
def tensorι' (A B : C) : liftW hall (A ⊗ B) ⟶ liftW hall A ⊗ liftW hall B :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨𝟙 (A ⊗ B), by
      change 𝟙 _ ≫ 𝟙 (A ⊗ B) ≫ (𝟙 A ⊗ₘ 𝟙 B) = _
      simp⟩), by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    change 𝟙 _ ≫ 𝟙 (A ⊗ B) ≫ (𝟙 A ⊗ₘ 𝟙 B) = _
    simp⟩

theorem unitι'_iso : unitι' hall ≫ (dE).adjoint (unitι' hall) = 𝟙 _ := by
  apply symC_ext
  change 𝟙 (𝟙_ C) ≫ d.adjoint (𝟙 (𝟙_ C)) = 𝟙 _
  rw [d.adjoint_id, Category.comp_id]

theorem tensorι'_iso (A B : C) : tensorι' hall A B ≫ (dE).adjoint (tensorι' hall A B) = 𝟙 _ := by
  apply symC_ext
  change 𝟙 (A ⊗ B) ≫ d.adjoint (𝟙 (A ⊗ B)) = 𝟙 _
  rw [d.adjoint_id, Category.comp_id]

/-- **The range of the identity of a string, into the string of the ranges.** -/
def strι {Γ : Type} (Pc : Γ → C) : ∀ w : List Γ, liftW hall (listObj Pc w) ⟶ listObj (fun p => liftW hall (Pc p)) w
  | [] => unitι' hall
  | p :: w => tensorι' hall (Pc p) (listObj Pc w) ≫ liftW hall (Pc p) ◁ strι Pc w

theorem strι_iso {Γ : Type} (Pc : Γ → C) :
    ∀ w : List Γ, IsIsometry dE (strι hall Pc w)
  | [] => unitι'_iso hall
  | p :: w => by
    unfold IsIsometry
    rw [strι, (dE).adjoint_comp, Category.assoc, ← Category.assoc (liftW hall (Pc p) ◁ strι hall Pc w),
      (dE).adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, strι_iso Pc w, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, tensorι'_iso]

/-- **(b) for every wire**: if every string of the wires `P` has an isometric list of blocks, so has every wire of
the symmetric ranges of a family generated, as to its wires, by the wires `P`. -/
theorem exists_isometryList_wire {Γ : Type} {Pc : Γ → C} (hgen : GeneratedByWires d Pc) {κ Λ : Type}
    {R : κ → TargetRanges (symDagger d e)} {D : Λ → TargetRanges (symDagger d e)}
    (hstr : ∀ w : List Γ, ∃ bl : List (Block R D (listObj (fun p => liftW hall (Pc p)) w)), IsIsometryList dE bl)
    (X : TargetRanges (symDagger d e)) : ∃ bl : List (Block R D X), IsIsometryList dE bl := by
  obtain ⟨n, w, S, Dc, ι, hι⟩ := hgen X.obj.X.obj.obj.X
  refine exists_isometryList_decomp (liftDecomp hall Dc) (wireι hall X ≫ liftM hall ι) ?_ fun j => ?_
  · rw [(dE).adjoint_comp, Category.assoc, ← Category.assoc (liftM hall ι), liftM_adjoint, ← liftM_comp, hι,
      liftM_id, Category.id_comp, wireι_iso]
  · obtain ⟨bl, hbl⟩ := hstr (w j)
    exact ⟨_, isIsometryList_comp dE (strι_iso hall Pc (w j)) bl hbl⟩

end Lift

end SymPlGH.Paper.OddMoment
