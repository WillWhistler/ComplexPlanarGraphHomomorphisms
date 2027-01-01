module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Commutation laws transferred along a faithful reading through isometries (Lemma 15.17)

Lemma 15.17 (the realized words of the record), Lemma 15.17.

The words of the cell read uncut: the reading `Φ.obj ZW` of the cell word of a pair word contains the cut pair word
`Z'` of the opened category through a map `u : Z' ⟶ Φ.obj ZW` with a left inverse `ud` (`u ≫ ud = 𝟙`), and likewise
`uH : Z' ⊗ H' ⟶ Φ.obj (ZW ⊗ HW)`. If `Φ` reads the reader as `ud ≫ T ≫ u`, the reader beside the host as
`uHd ≫ (T ▷ H') ≫ uH` and the host action as `uHd ≫ M' ≫ u`, the commutation `(T ▷ H') M' = M' T` gives the
commutation of the cell maps, hence of the record maps (`HostReadingsI.reader_right`); the same holds for left actions
(`HostReadingsLI.reader_left`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

universe u v uA vA u' v'

/-- **The readings through isometries of a reader and a right host action of the record in the cell**
(Lemma 15.17). -/
structure HostReadingsI {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type uA} [Category.{vA} A]
    [MonoidalCategory A] {K : Type u'} [Category.{v'} K] [MonoidalCategory K] (Φ : A ⥤ K) {Z H : C}
    (Pc : Z ⟶ Z) (MR : Z ⊗ H ⟶ Z) {Z' H' : K} (T : Z' ⟶ Z') (M' : Z' ⊗ H' ⟶ Z') where
  /-- The cell word of the pair word. -/
  ZW : A
  /-- The cell word of the host. -/
  HW : A
  /-- The cell map realizing the reader. -/
  gP : ZW ⟶ ZW
  /-- The cell map realizing the host action. -/
  gM : ZW ⊗ HW ⟶ ZW
  /-- The realization of the cell maps carries their commutation to the record. -/
  hrec : (gP ▷ HW) ≫ gM = gM ≫ gP → (Pc ▷ H) ≫ MR = MR ≫ Pc
  /-- The cut pair word inside the reading of the cell word, with its left inverse. -/
  u : Z' ⟶ Φ.obj ZW
  ud : Φ.obj ZW ⟶ Z'
  hu : u ≫ ud = 𝟙 Z'
  /-- The cut pair word with the host inside the reading of the cell words, with its left inverse. -/
  uH : Z' ⊗ H' ⟶ Φ.obj (ZW ⊗ HW)
  uHd : Φ.obj (ZW ⊗ HW) ⟶ Z' ⊗ H'
  huH : uH ≫ uHd = 𝟙 (Z' ⊗ H')
  /-- The reader reads as the point `T`. -/
  hP : Φ.map gP = ud ≫ T ≫ u
  /-- The reader beside the host reads as `T ▷ H'`. -/
  hPH : Φ.map (gP ▷ HW) = uHd ≫ (T ▷ H') ≫ uH
  /-- The host action reads as `M'`. -/
  hM : Φ.map gM = uHd ≫ M' ≫ u

/-- **The right reader law of the record from the commutation in the opened category, through isometries**
(Lemma 15.17). -/
theorem HostReadingsI.reader_right {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type uA}
    [Category.{vA} A] [MonoidalCategory A] {K : Type u'} [Category.{v'} K] [MonoidalCategory K] {Φ : A ⥤ K}
    [Φ.Faithful] {Z H : C} {Pc : Z ⟶ Z} {MR : Z ⊗ H ⟶ Z} {Z' H' : K} {T : Z' ⟶ Z'} {M' : Z' ⊗ H' ⟶ Z'}
    (R : HostReadingsI Φ Pc MR T M') (h : (T ▷ H') ≫ M' = M' ≫ T) : (Pc ▷ H) ≫ MR = MR ≫ Pc := by
  apply R.hrec
  apply Φ.map_injective
  rw [Φ.map_comp, Φ.map_comp, R.hP, R.hPH, R.hM]
  simp only [Category.assoc]
  rw [reassoc_of% R.huH, reassoc_of% h, reassoc_of% R.hu]

/-- **The readings through isometries of a reader and a left host action of the record in the cell**
(Lemma 15.17). -/
structure HostReadingsLI {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type uA} [Category.{vA} A]
    [MonoidalCategory A] {K : Type u'} [Category.{v'} K] [MonoidalCategory K] (Φ : A ⥤ K) {Z H : C}
    (Pc : Z ⟶ Z) (ML : H ⊗ Z ⟶ Z) {Z' H' : K} (T : Z' ⟶ Z') (M' : H' ⊗ Z' ⟶ Z') where
  /-- The cell word of the pair word. -/
  ZW : A
  /-- The cell word of the host. -/
  HW : A
  /-- The cell map realizing the reader. -/
  gP : ZW ⟶ ZW
  /-- The cell map realizing the host action. -/
  gM : HW ⊗ ZW ⟶ ZW
  /-- The realization of the cell maps carries their commutation to the record. -/
  hrec : (HW ◁ gP) ≫ gM = gM ≫ gP → (H ◁ Pc) ≫ ML = ML ≫ Pc
  /-- The cut pair word inside the reading of the cell word, with its left inverse. -/
  u : Z' ⟶ Φ.obj ZW
  ud : Φ.obj ZW ⟶ Z'
  hu : u ≫ ud = 𝟙 Z'
  /-- The host with the cut pair word inside the reading of the cell words, with its left inverse. -/
  uH : H' ⊗ Z' ⟶ Φ.obj (HW ⊗ ZW)
  uHd : Φ.obj (HW ⊗ ZW) ⟶ H' ⊗ Z'
  huH : uH ≫ uHd = 𝟙 (H' ⊗ Z')
  /-- The reader reads as the point `T`. -/
  hP : Φ.map gP = ud ≫ T ≫ u
  /-- The reader beside the host reads as `H' ◁ T`. -/
  hHP : Φ.map (HW ◁ gP) = uHd ≫ (H' ◁ T) ≫ uH
  /-- The host action reads as `M'`. -/
  hM : Φ.map gM = uHd ≫ M' ≫ u

/-- **The left reader law of the record from the commutation in the opened category, through isometries**
(Lemma 15.17). -/
theorem HostReadingsLI.reader_left {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type uA}
    [Category.{vA} A] [MonoidalCategory A] {K : Type u'} [Category.{v'} K] [MonoidalCategory K] {Φ : A ⥤ K}
    [Φ.Faithful] {Z H : C} {Pc : Z ⟶ Z} {ML : H ⊗ Z ⟶ Z} {Z' H' : K} {T : Z' ⟶ Z'} {M' : H' ⊗ Z' ⟶ Z'}
    (R : HostReadingsLI Φ Pc ML T M') (h : (H' ◁ T) ≫ M' = M' ≫ T) : (H ◁ Pc) ≫ ML = ML ≫ Pc := by
  apply R.hrec
  apply Φ.map_injective
  rw [Φ.map_comp, Φ.map_comp, R.hP, R.hHP, R.hM]
  simp only [Category.assoc]
  rw [reassoc_of% R.huH, reassoc_of% h, reassoc_of% R.hu]

end SymPlGH.Evaluation.Odd.Record
