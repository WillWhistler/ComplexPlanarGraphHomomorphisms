module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPassageHat
public import SymPlGH.Evaluation.Odd.Record.RealizeTensor
public import SymPlGH.Evaluation.Odd.Detectors.Lifts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifts of the neutral ranges realised from the chains at the corner

Lemmas 15.16 and 15.17 (the passage `r_T` of a lift through a word),
Lemma 15.17.

A passage of an object through a carrier is carried along a unitary map of carriers (`Passage.alongCarrier`); a
passage of an object `X` read through an isometric inclusion `ι : X → Y` is `(ι^* ⊗ 1) c (1 ⊗ ι)`, unitary from the
range of `ι^* ι ⊗ 1` onto the range of `1 ⊗ ι^* ι` and fixed by `ι^* ι ⊗ 1` on its input (`Passage.readAlong`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- **A passage read through an isometric inclusion**: `(ι^* ⊗ 1) c (1 ⊗ ι)`. -/
def readAlong {X Y Z : C} (c : Passage d X Z) (ι : X ⟶ Y) : Y ⊗ Z ⟶ Z ⊗ Y :=
  (d.adjoint ι ▷ Z) ≫ c.map ≫ (Z ◁ ι)

variable {X Y Z : C} (c : Passage d X Z) {ι : X ⟶ Y} (hι : ι ≫ d.adjoint ι = 𝟙 X)
include hι

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open PlanarCounting.Statement (ExactFieldPresentation)

section Support

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- An endomorphism of the unit commuting with an object commutes with every isomorphic object. -/
theorem unitCommutes_of_iso {z : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (e : X ≅ Y) (h : UnitCommutes z Y) : UnitCommutes z X := by
  change unitLeft z X = unitRight z X
  have h' : unitLeft z Y = unitRight z Y := h
  have hl : unitLeft z X = e.hom ≫ unitLeft z Y ≫ e.inv := by
    rw [← Category.assoc, ← unitLeft_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hr : unitRight z X = e.hom ≫ unitRight z Y ≫ e.inv := by
    rw [← Category.assoc, ← unitRight_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hl, hr, h']

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The unit object commutes with every endomorphism of the unit. -/
theorem unitCommutes_unitObj (z : 𝟙_ C ⟶ 𝟙_ C) : UnitCommutes z (𝟙_ C) := by
  change unitLeft z (𝟙_ C) = unitRight z (𝟙_ C)
  have h1 : unitLeft z (𝟙_ C) = z := by
    unfold unitLeft
    rw [MonoidalCategory.unitors_equal, MonoidalCategory.unitors_inv_equal,
      MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h2 : unitRight z (𝟙_ C) = z := by
    unfold unitRight
    rw [← MonoidalCategory.unitors_equal, ← MonoidalCategory.unitors_inv_equal,
      MonoidalCategory.leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1, h2]

/-- **A map fixed by the right action of `z` tensored with the left action of `z`** is tensored with the identity:
`f ⊗ z = f z ⊗ 1 = f ⊗ 1`. -/
theorem tensorHom_unitLeft_right {z : 𝟙_ C ⟶ 𝟙_ C} {X X' : C} (f : X ⟶ X') (hf : f ≫ unitRight z X' = f) (M : C) :
    f ⊗ₘ unitLeft z M = f ⊗ₘ 𝟙 M := by
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_unitLeft, ← MonoidalCategory.comp_whiskerRight, hf,
    MonoidalCategory.tensorHom_id]

end Support

/-- A tensor product of bimodules commuting with `z` commutes with `z`. -/
theorem unitCommutes_tensor_bim {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    {z : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)} {A B : BimCat F} (hA : UnitCommutes z A) (hB : UnitCommutes z B) :
    UnitCommutes z (A ⊗ B) := by
  have hA' : unitLeft z A = unitRight z A := hA
  have hB' : unitLeft z B = unitRight z B := hB
  change unitLeft z (A ⊗ B) = unitRight z (A ⊗ B)
  rw [← unitLeft_whiskerRight, hA', ← whiskerLeft_unitLeft, hB', ← unitRight_tensor_bim]

namespace RecordDatum.OpeningWireFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)

/-- **The support commutes with the opened words of the wires.** -/
theorem unitCommutes_word : ∀ l : List Wf.ι,
    UnitCommutes (supportUnit laws P) (R.openedObj laws (Wf.letterWord l))
  | [] => unitCommutes_of_iso (R.openedUnitIso laws).symm (unitCommutes_unitObj _)
  | i :: l => unitCommutes_of_iso (R.openedTensorIso laws [Wf.letter i] (Wf.letterWord l)).symm
      (unitCommutes_tensor_bim (Wf.unit_commutes i) (unitCommutes_word l))

variable (hπ : Function.Surjective π) (hpp : P.p * P.p = P.p)

include hpp in
/-- A reading is fixed by the left action of the support on its target. -/
theorem realize_unitLeft {l l' : List Wf.ι} (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.realize hπ f ≫ unitLeft (supportUnit laws P) (R.openedObj laws (Wf.letterWord l')) = Wf.realize hπ f := by
  rw [← Wf.realize_id hπ hpp, ← Wf.realize_comp hπ, Category.comp_id]

include hpp in
/-- A reading is fixed by the right action of the support on its target. -/
theorem realize_unitRight {l l' : List Wf.ι} (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.realize hπ f ≫ unitRight (supportUnit laws P) (R.openedObj laws (Wf.letterWord l')) = Wf.realize hπ f := by
  rw [← unitLeft_eq_unitRight (Wf.unitCommutes_word l'), Wf.realize_unitLeft hπ hpp]

/-- Transport along equal words composes. -/
theorem ocastHom_comp {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    (f : R.openedObj laws u ⟶ R.openedObj laws v) (g : R.openedObj laws v ⟶ R.openedObj laws w) :
    ocastHom laws hu hv f ≫ ocastHom laws hv hw g = ocastHom laws hu hw (f ≫ g) := by
  subst hu hv hw
  simp [ocastHom]

/-- Transport along equal words commutes with adjoints. -/
theorem adj_ocastHom {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (f : R.openedObj laws u ⟶ R.openedObj laws v) :
    BimCat.adj (ocastHom laws hu hv f) = ocastHom laws hv hu (BimCat.adj f) := by
  subst hu hv
  simp [ocastHom]

/-- Transport along equal words keeps the left action of the support. -/
theorem ocastHom_unitLeft {u u' : List (Fin R.letters)} (hu : u = u') :
    ocastHom laws hu hu (unitLeft (supportUnit laws P) (R.openedObj laws u)) =
      unitLeft (supportUnit laws P) (R.openedObj laws u') := by
  subst hu
  simp [ocastHom]

/-- **Reading carries tensor products**, on equal words. -/
theorem ptmap_ocastHom_realize {l₁ l₁' l₂ l₂' : List Wf.ι} {u₁ v₁ u₂ v₂ : List (Fin R.letters)}
    (h₁ : Wf.letterWord l₁ = u₁) (k₁ : Wf.letterWord l₁' = v₁) (h₂ : Wf.letterWord l₂ = u₂)
    (k₂ : Wf.letterWord l₂' = v₂) (f : Wf.chainWord l₁ ⟶ Wf.chainWord l₁') (g : Wf.chainWord l₂ ⟶ Wf.chainWord l₂') :
    ptmap laws (ocastHom laws h₁ k₁ (Wf.realize hπ f)) (ocastHom laws h₂ k₂ (Wf.realize hπ g)) =
      ocastHom laws (by rw [Wf.letterWord_append, h₁, h₂]) (by rw [Wf.letterWord_append, k₁, k₂])
        (Wf.realize hπ ((Wf.chainWordAppend l₁ l₂).hom ≫ (f ⊗ₘ g) ≫ (Wf.chainWordAppend l₁' l₂').inv)) := by
  subst h₁ k₁ h₂ k₂
  rw [Wf.realize_tensor hπ]
  simp [ocastHom, ptmap]

section Lifts

variable {p : ℕ} {base : Fin p → Fin R.letters} (ic : Fin R.letters → Wf.ι) (hic : ∀ c, Wf.letter (ic c) = c)
  (Xc : Fin p → BimCat Fo) (ιc : ∀ a, Xc a ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))])
  (hιc : ∀ a, ιc a ≫ BimCat.adj (ιc a) = 𝟙 (Xc a))
  (pc : ∀ (a : Fin p) (c : Fin R.letters), Structure.Passage bimMonoidalDagger (Xc a) (Wf.chainWord [ic c]))

include hic in
/-- The letter word of the chain of two letters is the two letters. -/
theorem letterWord_ic_pair (x y : Fin R.letters) : Wf.letterWord [ic x, ic y] = [x, y] := by
  simp [OpeningWireFamily.letterWord, hic]

include hic in
/-- The letter word of the chain of two letters followed by a third is the concatenation. -/
theorem letterWord_ic_in (x y c : Fin R.letters) : Wf.letterWord ([ic x, ic y] ++ [ic c]) = [x, y] ++ [c] := by
  simp [OpeningWireFamily.letterWord, hic]

include hic in
/-- The letter word of the chain of one letter followed by two more is the concatenation. -/
theorem letterWord_ic_out (x y c : Fin R.letters) : Wf.letterWord ([ic c] ++ [ic x, ic y]) = [c] ++ [x, y] := by
  simp [OpeningWireFamily.letterWord, hic]

/-- The range projection of a chain lift on the chain word of its pair. -/
def chainProj (a : Fin p) :
    Wf.chainWord [ic (base a), ic (R.dual (base a))] ⟶ Wf.chainWord [ic (base a), ic (R.dual (base a))] :=
  BimCat.adj (ιc a) ≫ ιc a

/-- **The passage of a chain lift read on chain words**: `(ι^* ⊗ 1) c (1 ⊗ ι)` between the joined words. -/
def chainHat (a : Fin p) (c : Fin R.letters) :
    Wf.chainWord ([ic (base a), ic (R.dual (base a))] ++ [ic c]) ⟶
      Wf.chainWord ([ic c] ++ [ic (base a), ic (R.dual (base a))]) :=
  (Wf.chainWordAppend _ _).hom ≫ Structure.Passage.readAlong (pc a c) (ιc a) ≫ (Wf.chainWordAppend _ _).inv

/-- **The realised neutral projection** of the piece `a`: the reading of the range projection of its chain lift. -/
def realPhat (a : Fin p) : R.openedObj laws [base a, R.dual (base a)] ⟶ R.openedObj laws [base a, R.dual (base a)] :=
  ocastHom laws (Wf.letterWord_ic_pair ic hic _ _) (Wf.letterWord_ic_pair ic hic _ _)
    (Wf.realize hπ (Wf.chainProj ic Xc ιc a))

/-- **The realised passage** of the piece `a` through the letter `c`: the reading of the passage of its chain lift
through the chain word of `c`. -/
def realρhat (a : Fin p) (c : Fin R.letters) :
    R.openedObj laws ([base a, R.dual (base a)] ++ [c]) ⟶ R.openedObj laws ([c] ++ [base a, R.dual (base a)]) :=
  ocastHom laws (Wf.letterWord_ic_in ic hic _ _ _) (Wf.letterWord_ic_out ic hic _ _ _)
    (Wf.realize hπ (Wf.chainHat ic Xc ιc pc a c))

end Lifts

end RecordDatum.OpeningWireFamily

end SymPlGH.Evaluation.Odd.Record
