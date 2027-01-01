module

public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import SymPlGH.Evaluation.Odd.Fine.CutCornerCategory

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the opened words at a component of the reference

Lemmas 15.16 and 15.17 (on every simple component of the endomorphisms of the unit the symmetric family has a
simple unit; one common unit component), Lemma 43.6 (the corner of a projection of the unit).

* `RecordDatum.wordCat_eq_zero_of_comp_adjoint`: the opened words are positive, `f f^* = 0` forces `f = 0`.
* `RecordDatum.WordComponent`: a central self-adjoint idempotent `o` of the reference acting equally on both sides
  of every letter; its endomorphism `oW` of the empty word is a projection of the unit (`WordComponent.unitProj`),
  acting equally on both sides of every opened word (`WordComponent.unitCommutes_word`).
* `WordComponent.cutObj`, `WordComponent.K`: the opened word `w` cut by the component, an object of the corner
  `Corner (wordDagger laws) oW`; `WordComponent.IsCut`: objects whose projection is the action of the component,
  closed under tensor products; `WordComponent.cMk`: the arrow of the corner with a given underlying arrow absorbing
  the action of the component, with that arrow as representative (`WordComponent.rep_cMk`).
* `WordComponent.wordHom_supp`: the reading of an opened map cut by the component absorbs its action.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open Chains (BimCat)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

open scoped ComplexOrder in
/-- **The opened words are positive**: `f f^* = 0` forces `f = 0`. -/
theorem wordCat_eq_zero_of_comp_adjoint {u v : WordCat laws} (f : u ⟶ v)
    (h : f ≫ (wordDagger laws).adjoint f = 0) : f = 0 := by
  have h' := congrArg (fun g : R.openedObj laws u.word ⟶ R.openedObj laws u.word => BimCat.mat g) h
  change Matrix.conjTranspose (BimCat.mat (M := R.openedObj laws u.word) (N := R.openedObj laws v.word) f) *
    BimCat.mat (M := R.openedObj laws u.word) (N := R.openedObj laws v.word) f = 0 at h'
  apply BimCat.mat_injective (M := R.openedObj laws u.word) (N := R.openedObj laws v.word)
  rw [Matrix.conjTranspose_mul_self_eq_zero.1 h']
  rfl

/-- The right unit insertion of a central word element is the central unit. -/
theorem unitRight_wordCentral {z : R.Reg → L.K} (hz : R.IsCentral z) (u : List (Fin R.letters)) :
    Chains.unitRight (wordCentral laws hz) (⟨u⟩ : WordCat laws) =
      Chains.unitRight (Chains.BimCat.centralUnit (R.refCentral laws z) (refCentral_comm hz))
        (R.openedObj laws u) := by
  have h := R.openedTensorIso_rightUnitor laws u
  have hp : (⟨u⟩ : WordCat laws) ⊗ 𝟙_ (WordCat laws) = ⟨u⟩ := WordCat.ext (List.append_nil u)
  have hinv : (ρ_ (R.openedObj laws u)).inv = eqToHom (congrArg (R.openedObj laws) (List.append_nil u)).symm ≫
      (R.openedTensorIso laws u []).inv ≫ (R.openedObj laws u ◁ (R.openedUnitIso laws).inv) := by
    rw [← cancel_mono (ρ_ (R.openedObj laws u)).hom, Iso.inv_hom_id, ← h]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]
  change (wordFunctor laws).map (eqToHom hp.symm) ≫ ptmap laws (𝟙 (R.openedObj laws u)) (wordCentral laws hz) ≫
    (wordFunctor laws).map (eqToHom hp) = _
  rw [eqToHom_map, eqToHom_map]
  simp only [wordFunctor_obj, tensorObj_word, tensorUnit_word]
  unfold Chains.unitRight ptmap wordCentral
  rw [hinv, ← h, MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

/-- **A component of the reference**: a central self-adjoint idempotent of the reference acting equally on both
sides of every letter. -/
structure WordComponent where
  /-- The central idempotent. -/
  o : R.Reg → L.K
  central : R.IsCentral o
  star_eq : R.star o = o
  idem : R.prod o o = o
  letter : ∀ c, ocut R o (oid laws [c]) = rcut laws o (oid laws [c])

namespace WordComponent

variable {laws} (O : WordComponent laws)

/-- **The component as an endomorphism of the empty opened word.** -/
def oW : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws) := wordCentral laws O.central

/-- The reference central element of the component is idempotent. -/
theorem refCentral_idem : R.refCentral laws O.o * R.refCentral laws O.o = R.refCentral laws O.o := by
  rw [refCentral_mul, O.idem]

/-- The reference central element of the component is self-adjoint. -/
theorem refCentral_star : Star.star (R.refCentral laws O.o) = R.refCentral laws O.o :=
  Subtype.ext ((leftMulC_conjTranspose laws O.o).trans (by rw [O.star_eq]; rfl))

/-- The word unit of the component is idempotent. -/
theorem oW_idem : O.oW ≫ O.oW = O.oW := by
  change ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws O.o) (refCentral_comm O.central) ≫
      (R.openedUnitIso laws).hom) ≫ ((R.openedUnitIso laws).inv ≫
      Chains.BimCat.centralUnit (R.refCentral laws O.o) (refCentral_comm O.central) ≫ (R.openedUnitIso laws).hom) =
    (R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws O.o) (refCentral_comm O.central) ≫
      (R.openedUnitIso laws).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (Chains.BimCat.centralUnit _ _), Chains.BimCat.centralUnit_idem _ _ O.refCentral_idem]

/-- The word unit of the component is self-adjoint. -/
theorem oW_adj : (wordDagger laws).adjoint O.oW = O.oW := by
  change BimCat.adj ((R.openedUnitIso laws).inv ≫
      Chains.BimCat.centralUnit (R.refCentral laws O.o) (refCentral_comm O.central) ≫ (R.openedUnitIso laws).hom) =
    (R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws O.o) (refCentral_comm O.central) ≫
      (R.openedUnitIso laws).hom
  have e : BimCat.adj (R.openedUnitIso laws).hom = (R.openedUnitIso laws).inv := rfl
  have e' : BimCat.adj (R.openedUnitIso laws).inv = (R.openedUnitIso laws).hom := by
    rw [← e]; exact Chains.BimCat.adj_adj_host _
  rw [Chains.BimCat.adj_comp_bim', Chains.BimCat.adj_comp_bim', e, e',
    Chains.BimCat.adj_centralUnit _ _ O.refCentral_star, Category.assoc]

/-- The word unit of the component is a unit projection. -/
theorem unitProj : UnitProj (wordDagger laws) O.oW := ⟨O.oW_idem, O.oW_adj⟩

instance : Fact (UnitProj (wordDagger laws) O.oW) := ⟨O.unitProj⟩

/-- Every endomorphism of the unit commutes with the unit. -/
theorem unitCommutes_unit {C : Type*} [Category C] [MonoidalCategory C] (z : 𝟙_ C ⟶ 𝟙_ C) :
    Chains.UnitCommutes z (𝟙_ C) := by
  change lact z (𝟙_ C) = ract z (𝟙_ C)
  rw [lact_unit, ract_unit]

/-- Commuting with a unit endomorphism is preserved by tensor products. -/
theorem unitCommutes_tensor {C : Type*} [Category C] [MonoidalCategory C] {z : 𝟙_ C ⟶ 𝟙_ C} {X Y : C}
    (hX : Chains.UnitCommutes z X) (hY : Chains.UnitCommutes z Y) : Chains.UnitCommutes z (X ⊗ Y) := by
  change lact z (X ⊗ Y) = ract z (X ⊗ Y)
  have hX' : lact z X = ract z X := hX
  have hY' : lact z Y = ract z Y := hY
  rw [lact_tensor, ract_tensor, hX', ← whiskerLeft_lact, hY']

/-- The word unit of the component commutes with every letter. -/
theorem unitCommutes_letter (c : Fin R.letters) : Chains.UnitCommutes O.oW (⟨[c]⟩ : WordCat laws) := by
  have hl := openedHom_ocut_oid (laws := laws) O.central [c]
  have hr := openedHom_rcut_oid (laws := laws) O.central [c]
  have e : R.openedHom laws (ocut R O.o (oid laws [c])) (obimod_ocut O.central (obimod_oid laws [c])) =
      R.openedHom laws (rcut laws O.o (oid laws [c])) (obimod_rcut O.central (obimod_oid laws [c])) := by
    congr 1
    exact O.letter c
  change Chains.unitLeft (wordCentral laws O.central) (⟨[c]⟩ : WordCat laws) =
    Chains.unitRight (wordCentral laws O.central) (⟨[c]⟩ : WordCat laws)
  rw [unitLeft_wordCentral, unitRight_wordCentral, ← hl, ← hr, e]

/-- **The component acts equally on both sides of every opened word.** -/
theorem unitCommutes_word : ∀ w : List (Fin R.letters), Chains.UnitCommutes O.oW (⟨w⟩ : WordCat laws)
  | [] => unitCommutes_unit O.oW
  | c :: w => unitCommutes_tensor (O.unitCommutes_letter c) (unitCommutes_word w)

/-- **An object on which the component acts equally on both sides, cut by the component**, as an object of the
corner. -/
def cutObj (X : WordCat laws) (hX : Chains.UnitCommutes O.oW X) : Corner (wordDagger laws) O.oW where
  obj := ⟨⟨X, lact O.oW X, Fine.lact_idem_of O.oW_idem X⟩, Fine.adjoint_lact_of (D := wordDagger laws) O.oW_adj X⟩
  property := by
    constructor
    · change (O.oW ⊗ₘ lact O.oW X) ≫ (λ_ X).hom = (λ_ X).hom ≫ lact O.oW X
      have h1 : (O.oW ▷ X) ≫ (λ_ X).hom = (λ_ X).hom ≫ lact O.oW X := by
        unfold lact; simp only [Iso.hom_inv_id_assoc]
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, h1,
        Category.assoc, Fine.lact_idem_of O.oW_idem X]
    · change (lact O.oW X ⊗ₘ O.oW) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ lact O.oW X
      have hX' : lact O.oW X = ract O.oW X := hX
      have h1 : (X ◁ O.oW) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ ract O.oW X := by
        unfold ract; simp only [Iso.hom_inv_id_assoc]
      rw [MonoidalCategory.tensorHom_def', Category.assoc, rightUnitor_naturality, ← Category.assoc, h1,
        Category.assoc, ← hX', Fine.lact_idem_of O.oW_idem X]

/-- **The opened word cut by the component.** -/
def K (w : List (Fin R.letters)) : Corner (wordDagger laws) O.oW := O.cutObj ⟨w⟩ (O.unitCommutes_word w)

/-- **An object of the corner cut by the component**: its projection is the action of the component, which acts
equally on both sides of its underlying object. -/
def IsCut (X : Corner (wordDagger laws) O.oW) : Prop :=
  X.obj.obj.p = lact O.oW X.obj.obj.X ∧ Chains.UnitCommutes O.oW X.obj.obj.X

/-- Every cut object is cut. -/
theorem isCut_cutObj (X : WordCat laws) (hX : Chains.UnitCommutes O.oW X) : O.IsCut (O.cutObj X hX) := ⟨rfl, hX⟩

/-- The cut object of every word is cut. -/
theorem isCut_K (w : List (Fin R.letters)) : O.IsCut (O.K w) := O.isCut_cutObj _ _

/-- Cut objects are closed under tensor products. -/
theorem isCut_tensor {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) (hY : O.IsCut Y) : O.IsCut (X ⊗ Y) := by
  refine ⟨?_, unitCommutes_tensor hX.2 hY.2⟩
  change X.obj.obj.p ⊗ₘ Y.obj.obj.p = lact O.oW (X.obj.obj.X ⊗ Y.obj.obj.X)
  rw [hX.1, hY.1]
  exact Fine.lact_tensorHom_of O.oW_idem hX.2 _

/-- The unit is cut. -/
theorem isCut_unit : O.IsCut (𝟙_ (Corner (wordDagger laws) O.oW)) := by
  refine ⟨?_, unitCommutes_unit O.oW⟩
  change O.oW = lact O.oW (𝟙_ (WordCat laws))
  rw [lact_unit]

/-- An arrow absorbing the action of the component absorbs the projections of two objects cut by it. -/
theorem absorb {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) (hY : O.IsCut Y)
    (F : X.obj.obj.X ⟶ Y.obj.obj.X) (hF : lact O.oW X.obj.obj.X ≫ F = F) :
    X.obj.obj.p ≫ F ≫ Y.obj.obj.p = F := by
  rw [hX.1, hY.1, ← lact_natural, hF, hF]

/-- **The arrow of the corner with a given underlying arrow absorbing the action of the component.** -/
def cMk {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) (hY : O.IsCut Y)
    (F : X.obj.obj.X ⟶ Y.obj.obj.X) (hF : lact O.oW X.obj.obj.X ≫ F = F) : X ⟶ Y :=
  Corner.homMk F (O.absorb hX hY F hF)

/-- The underlying map of a corner morphism is its map. -/
theorem und_cMk {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) (hY : O.IsCut Y)
    (F : X.obj.obj.X ⟶ Y.obj.obj.X) (hF : lact O.oW X.obj.obj.X ≫ F = F) : Corner.und (O.cMk hX hY F hF) = F := rfl

/-- A corner morphism represents its map. -/
theorem rep_cMk {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) (hY : O.IsCut Y)
    (F : X.obj.obj.X ⟶ Y.obj.obj.X) (hF : lact O.oW X.obj.obj.X ≫ F = F) : Corner.Rep (O.cMk hX hY F hF) F := by
  unfold Corner.Rep
  rw [und_cMk, hX.1, hF]

/-- A representative absorbing the action of the component is the underlying arrow. -/
theorem und_eq_of_rep {X Y : Corner (wordDagger laws) O.oW} (hX : O.IsCut X) {φ : X ⟶ Y}
    {F : X.obj.obj.X ⟶ Y.obj.obj.X} (hφ : Corner.Rep φ F) (hF : lact O.oW X.obj.obj.X ≫ F = F) :
    Corner.und φ = F := by
  rw [hφ, hX.1, hF]

/-- **The reading of an opened map cut by the component absorbs its action.** -/
theorem wordHom_supp {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f)
    (h : ocut R O.o f = f) : lact O.oW (⟨u⟩ : WordCat laws) ≫ wordHom laws f hf = wordHom laws f hf := by
  have e := wordHom_ocut laws O.central hf
  have e' : wordHom laws (ocut R O.o f) (obimod_ocut O.central hf) = wordHom laws f hf := by
    congr 1
  rw [e'] at e
  exact e.symm

/-- The word reading absorbs the left action of the word unit. -/
theorem wordRd_supp {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f)
    (h : ocut R O.o f = f) : lact O.oW (⟨u⟩ : WordCat laws) ≫ wordRd laws f = wordRd laws f := by
  rw [wordRd_eq laws hf]
  exact O.wordHom_supp hf h

end WordComponent

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
