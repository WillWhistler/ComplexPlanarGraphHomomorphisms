module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMats
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSource
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundle
public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCupCore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the codes of the cell through the letters `W`, `Wᵛ` (Section 15)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`; the passage of a bundle through an original word; the passages
through `V^v` are the transposes of those through `V`), Lemma 15.16 (every probe is realized inside an independent
word on `W` and `W^v` by an actual isometric inclusion).

A code of the cell is given on a word `U` over the alphabet of the cell with its passages through the letters `W` and
`Wᵛ` (`LetterPasses`): unitary passages, actual, natural for the projection, the range, the product and the unit of the
code, the passage through `Wᵛ` the genuine mate of the passage through `W` (`CupPasses`). On the realization word of
`U`, the passage of the realization is `(ιᴴ ▷ L) ≫ p ≫ (L ◁ ι)` (`realPass`); its reading at the pair of slots of the
cell, followed by the passage of the points of the pair past the letter (`letterMat`), is the half-passage of the opened
word of the code through the letter (`RNatCell.letterT`). It keeps the projection of the code, is isometric and
coisometric on it, and passes the product through the multiplication map and the unit read on the unit of the COPY
algebra of the points.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe u v

/-! ### The passage of a realization through a letter -/

section RealizedPassage

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {A X L : C} (ι : A ⟶ X)

/-- **The passage of a realization through a letter** (Section 15): the passage `p` of an object `A`
through `L`, read on the word `X` realizing `A` by the isometry `ι`: `(ιᴴ ▷ L) ≫ p ≫ (L ◁ ι)`. -/
def realPass (p : A ⊗ L ⟶ L ⊗ A) : X ⊗ L ⟶ L ⊗ X :=
  (d.adjoint ι ▷ L) ≫ p ≫ (L ◁ ι)

/-- The cable of a passage through `L` over two copies of the object. -/
def pairPass {Z : C} (p : Z ⊗ L ⟶ L ⊗ Z) : (Z ⊗ Z) ⊗ L ⟶ L ⊗ (Z ⊗ Z) :=
  (α_ Z Z L).hom ≫ (Z ◁ p) ≫ (α_ Z L Z).inv ≫ (p ▷ Z) ≫ (α_ L Z Z).hom

variable {d ι}

/-- An isometry whiskered on the right cancels against its whiskered adjoint. -/
theorem whiskerRight_iso_cancel (hι : ι ≫ d.adjoint ι = 𝟙 A) (L : C) :
    (ι ▷ L) ≫ (d.adjoint ι ▷ L) = 𝟙 (A ⊗ L) := by
  rw [← comp_whiskerRight, hι, id_whiskerRight]

/-- An isometry whiskered on the left cancels against its whiskered adjoint. -/
theorem whiskerLeft_iso_cancel (hι : ι ≫ d.adjoint ι = 𝟙 A) (L : C) :
    (L ◁ ι) ≫ (L ◁ d.adjoint ι) = 𝟙 (L ⊗ A) := by
  rw [← whiskerLeft_comp, hι, whiskerLeft_id]

/-- The realized passage is natural for the realization of a map natural for the passage. -/
theorem realPass_natural (hι : ι ≫ d.adjoint ι = 𝟙 A) {p : A ⊗ L ⟶ L ⊗ A} {f : A ⟶ A}
    (h : (f ▷ L) ≫ p = p ≫ (L ◁ f)) :
    ((d.adjoint ι ≫ f ≫ ι) ▷ L) ≫ realPass d ι p = realPass d ι p ≫ (L ◁ (d.adjoint ι ≫ f ≫ ι)) := by
  unfold realPass
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (whiskerRight_iso_cancel hι L), reassoc_of% (whiskerLeft_iso_cancel hι L), reassoc_of% h]

/-- If `p ≫ p† = 𝟙`, then the realized passage followed by its adjoint is the range projection `ι†
    ≫ ι` beside `L`. -/
theorem realPass_iso (hι : ι ≫ d.adjoint ι = 𝟙 A) {p : A ⊗ L ⟶ L ⊗ A} (hp : p ≫ d.adjoint p = 𝟙 _) :
    realPass d ι p ≫ d.adjoint (realPass d ι p) = (d.adjoint ι ≫ ι) ▷ L := by
  unfold realPass
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [reassoc_of% (whiskerLeft_iso_cancel hι L), reassoc_of% hp, comp_whiskerRight]

/-- If `p† ≫ p = 𝟙`, then the adjoint of the realized passage followed by the passage is the range
    projection `ι† ≫ ι` beside `L` on the other side. -/
theorem realPass_coiso (hι : ι ≫ d.adjoint ι = 𝟙 A) {p : A ⊗ L ⟶ L ⊗ A} (hp : d.adjoint p ≫ p = 𝟙 _) :
    d.adjoint (realPass d ι p) ≫ realPass d ι p = L ◁ (d.adjoint ι ≫ ι) := by
  unfold realPass
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [reassoc_of% (whiskerRight_iso_cancel hι L), reassoc_of% hp, whiskerLeft_comp]

/-- **The cable of the realized passage over two copies, followed by the adjoint of the realization, is the realized
cable**: `pairPass (realPass p) ≫ (L ◁ (ιᴴ ⊗ ιᴴ)) = ((ιᴴ ⊗ ιᴴ) ▷ L) ≫ pairPass p`. -/
theorem pairPass_realPass (hι : ι ≫ d.adjoint ι = 𝟙 A) (p : A ⊗ L ⟶ L ⊗ A) :
    pairPass (realPass d ι p) ≫ (L ◁ (d.adjoint ι ⊗ₘ d.adjoint ι)) =
      ((d.adjoint ι ⊗ₘ d.adjoint ι) ▷ L) ≫ pairPass p := by
  have t0 : (ι ▷ X) ≫ (d.adjoint ι ⊗ₘ d.adjoint ι) = A ◁ d.adjoint ι := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, hι, Category.id_comp, id_tensorHom]
  have t1 : ((L ◁ ι) ▷ X) ≫ (α_ L X X).hom ≫ (L ◁ (d.adjoint ι ⊗ₘ d.adjoint ι)) =
      (α_ L A X).hom ≫ (L ◁ (A ◁ d.adjoint ι)) := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, t0]
  have x1 : (X ◁ (L ◁ ι)) ≫ (α_ X L X).inv ≫ ((d.adjoint ι ▷ L) ▷ X) =
      (α_ X L A).inv ≫ ((d.adjoint ι ▷ L) ▷ A) ≫ ((A ⊗ L) ◁ ι) := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  have x2 : ((A ⊗ L) ◁ ι) ≫ (p ▷ X) = (p ▷ A) ≫ ((L ⊗ A) ◁ ι) := whisker_exchange _ _
  have x3 : ((L ⊗ A) ◁ ι) ≫ (α_ L A X).hom ≫ (L ◁ (A ◁ d.adjoint ι)) = (α_ L A A).hom := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, hι, whiskerLeft_id,
      whiskerLeft_id, Category.comp_id]
  have x4 : (X ◁ p) ≫ (α_ X L A).inv ≫ ((d.adjoint ι ▷ L) ▷ A) =
      (d.adjoint ι ▷ (A ⊗ L)) ≫ (A ◁ p) ≫ (α_ A L A).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc]
  calc pairPass (realPass d ι p) ≫ (L ◁ (d.adjoint ι ⊗ₘ d.adjoint ι))
      = (α_ X X L).hom ≫ (X ◁ (d.adjoint ι ▷ L)) ≫ (X ◁ p) ≫
          ((X ◁ (L ◁ ι)) ≫ (α_ X L X).inv ≫ ((d.adjoint ι ▷ L) ▷ X)) ≫ (p ▷ X) ≫
            (((L ◁ ι) ▷ X) ≫ (α_ L X X).hom ≫ (L ◁ (d.adjoint ι ⊗ₘ d.adjoint ι))) := by
        unfold pairPass realPass
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (α_ X X L).hom ≫ (X ◁ (d.adjoint ι ▷ L)) ≫ (X ◁ p) ≫ (α_ X L A).inv ≫ ((d.adjoint ι ▷ L) ▷ A) ≫
          (p ▷ A) ≫ (((L ⊗ A) ◁ ι) ≫ (α_ L A X).hom ≫ (L ◁ (A ◁ d.adjoint ι))) := by
        rw [x1, t1]
        simp only [Category.assoc]
        rw [reassoc_of% x2]
    _ = (α_ X X L).hom ≫ (X ◁ (d.adjoint ι ▷ L)) ≫ ((X ◁ p) ≫ (α_ X L A).inv ≫ ((d.adjoint ι ▷ L) ▷ A)) ≫
          (p ▷ A) ≫ (α_ L A A).hom := by
        rw [x3]
        simp only [Category.assoc]
    _ = ((d.adjoint ι ⊗ₘ d.adjoint ι) ▷ L) ≫ pairPass p := by
        rw [x4, tensorHom_def']
        unfold pairPass
        monoidal

/-- The realized passage passes the multiplication when the passage does. -/
theorem realPass_mul (hι : ι ≫ d.adjoint ι = 𝟙 A) {p : A ⊗ L ⟶ L ⊗ A} {μ : A ⊗ A ⟶ A}
    (h : (μ ▷ L) ≫ p = pairPass p ≫ (L ◁ μ)) :
    (((d.adjoint ι ⊗ₘ d.adjoint ι) ≫ μ ≫ ι) ▷ L) ≫ realPass d ι p =
      pairPass (realPass d ι p) ≫ (L ◁ ((d.adjoint ι ⊗ₘ d.adjoint ι) ≫ μ ≫ ι)) := by
  rw [whiskerLeft_comp, reassoc_of% (pairPass_realPass hι p)]
  unfold realPass
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (whiskerRight_iso_cancel hι L), reassoc_of% h]

/-- The realized passage passes the unit when the passage does. -/
theorem realPass_unit (hι : ι ≫ d.adjoint ι = 𝟙 A) {p : A ⊗ L ⟶ L ⊗ A} {u : 𝟙_ C ⟶ A}
    (h : (u ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ u)) :
    ((u ≫ ι) ▷ L) ≫ realPass d ι p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ (u ≫ ι)) := by
  unfold realPass
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (whiskerRight_iso_cancel hι L), reassoc_of% h]

/-- **The realized passages through the dual letter are the mates of the realized passages through the letter**
(the cup law `CupPasses` read on the realizations): the cup passes the two realized passages to the realization
projection followed by the cup. -/
theorem realPass_cup (hι : ι ≫ d.adjoint ι = 𝟙 A) {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) {r : Passage d A W}
    {rd : Passage d A Wd} (h : CupPasses cup r rd) :
    (ρ_ X).inv ≫ (X ◁ cup) ≫ (α_ X Wd W).inv ≫ (realPass d ι rd.map ▷ W) ≫ (α_ Wd X W).hom ≫
        (Wd ◁ realPass d ι r.map) ≫ (α_ Wd W X).inv =
      (d.adjoint ι ≫ ι) ≫ (λ_ X).inv ≫ (cup ▷ X) := by
  have c1 : (ρ_ X).inv ≫ (X ◁ cup) ≫ (α_ X Wd W).inv ≫ ((d.adjoint ι ▷ Wd) ▷ W) =
      d.adjoint ι ≫ (ρ_ A).inv ≫ (A ◁ cup) ≫ (α_ A Wd W).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  have c2 : ((Wd ◁ ι) ▷ W) ≫ (α_ Wd X W).hom ≫ (Wd ◁ (d.adjoint ι ▷ W)) = (α_ Wd A W).hom := by
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, whiskerRight_iso_cancel hι W, whiskerLeft_id,
      Category.comp_id]
  have c3 : (Wd ◁ (W ◁ ι)) ≫ (α_ Wd W X).inv = (α_ Wd W A).inv ≫ ((Wd ⊗ W) ◁ ι) :=
    associator_inv_naturality_right _ _ _
  have c4 : (λ_ A).inv ≫ (cup ▷ A) ≫ ((Wd ⊗ W) ◁ ι) = ι ≫ (λ_ X).inv ≫ (cup ▷ X) := by
    rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
  unfold CupPasses at h
  calc (ρ_ X).inv ≫ (X ◁ cup) ≫ (α_ X Wd W).inv ≫ (realPass d ι rd.map ▷ W) ≫ (α_ Wd X W).hom ≫
        (Wd ◁ realPass d ι r.map) ≫ (α_ Wd W X).inv
      = ((ρ_ X).inv ≫ (X ◁ cup) ≫ (α_ X Wd W).inv ≫ ((d.adjoint ι ▷ Wd) ▷ W)) ≫ (rd.map ▷ W) ≫
          (((Wd ◁ ι) ▷ W) ≫ (α_ Wd X W).hom ≫ (Wd ◁ (d.adjoint ι ▷ W))) ≫ (Wd ◁ r.map) ≫
            ((Wd ◁ (W ◁ ι)) ≫ (α_ Wd W X).inv) := by
        unfold realPass
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = d.adjoint ι ≫ ((ρ_ A).inv ≫ (A ◁ cup) ≫ (α_ A Wd W).inv ≫ (rd.map ▷ W) ≫ (α_ Wd A W).hom ≫
          (Wd ◁ r.map) ≫ (α_ Wd W A).inv) ≫ ((Wd ⊗ W) ◁ ι) := by
        rw [c1, c2, c3]
        simp only [Category.assoc]
    _ = (d.adjoint ι ≫ ι) ≫ (λ_ X).inv ≫ (cup ▷ X) := by
        rw [h, Category.assoc, c4]
        simp only [Category.assoc]

/-- **The realization of a cup in the one-letter words** (Lemma 15.17): the realized identity of the unit, the cup, the
inverse right unitors on the two letters and the comparison of the words are the cup followed by the inverse right
unitor on the second letter. -/
theorem realize_cup_eq {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) :
    d.adjoint (𝟙 (𝟙_ C)) ≫ cup ≫ (((ρ_ Wd).inv ⊗ₘ (ρ_ W).inv) ≫
      ((α_ Wd (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ Wd ◁ (λ_ (W ⊗ 𝟙_ C)).hom)) = cup ≫ (Wd ◁ (ρ_ W).inv) := by
  have e1 : ((ρ_ Wd).inv ⊗ₘ (ρ_ W).inv) ≫ ((α_ Wd (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ Wd ◁ (λ_ (W ⊗ 𝟙_ C)).hom) =
      Wd ◁ (ρ_ W).inv := by
    monoidal
  rw [e1, d.adjoint_id, Category.id_comp]

end RealizedPassage

/-! ### The passages of a realized word through the letters -/

section LetterPasses

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (Ar : Realized D L)

/-- **The passages of a word through the letters `W` and `Wᵛ`** (for Lemma 15.17): on a word `U` of a realized
alphabet with a projection `e`, a range `Π`, a product `μ` and a unit `u` of its reading, unitary actual passages
through the two letters, natural for `e`, `Π`, `μ` (passing the two factors in turn) and `u` (the unit flip), the
passage through `Wᵛ` the genuine mate of the passage through `W` across the cup of the wire. -/
structure LetterPasses (U : FreeMonoidalCategory L) (e Pi : aread Ar.obj U ⟶ aread Ar.obj U)
    (mu : aread Ar.obj U ⊗ aread Ar.obj U ⟶ aread Ar.obj U) (u : 𝟙_ C ⟶ aread Ar.obj U) where
  /-- The passage through the letter `W` (`false`) or `Wᵛ` (`true`). -/
  pass : ∀ b : Bool, Passage d (aread Ar.obj U) (D.letter b)
  pass_actual : ∀ b, (pass b).map ∈ act.actual
  natE : ∀ b, (e ▷ D.letter b) ≫ (pass b).map = (pass b).map ≫ (D.letter b ◁ e)
  natPi : ∀ b, (Pi ▷ D.letter b) ≫ (pass b).map = (pass b).map ≫ (D.letter b ◁ Pi)
  natMul : ∀ b, (mu ▷ D.letter b) ≫ (pass b).map = pairPass (pass b).map ≫ (D.letter b ◁ mu)
  natUnit : ∀ b, (u ▷ D.letter b) ≫ (pass b).map =
    (λ_ (D.letter b)).hom ≫ (ρ_ (D.letter b)).inv ≫ (D.letter b ◁ u)
  mate : CupPasses D.cup (pass false) (pass true)

namespace LetterPasses

variable {Ar} {U : FreeMonoidalCategory L} {e Pi : aread Ar.obj U ⟶ aread Ar.obj U}
  {mu : aread Ar.obj U ⊗ aread Ar.obj U ⟶ aread Ar.obj U} {u : 𝟙_ C ⟶ aread Ar.obj U}
  (P : LetterPasses Ar U e Pi mu u)

/-- **The passage of the realization of the word through a letter** (for Lemma 15.17): `(ιᴴ ▷ L) ≫ p ≫ (L ◁ ι)` for the
realization `ι` of the word. -/
def real (b : Bool) : D.wordObj (Ar.rword U) ⊗ D.letter b ⟶ D.letter b ⊗ D.wordObj (Ar.rword U) :=
  realPass d (Ar.rincl U) (P.pass b).map

/-- The realized passages of a code are actual. -/
theorem real_actual (b : Bool) : P.real b ∈ act.actual :=
  act.comp_mem (act.whiskerRight_mem _ (act.adjoint_mem (Ar.rincl_actual U)))
    (act.comp_mem (P.pass_actual b) (act.whiskerLeft_mem _ (Ar.rincl_actual U)))

/-- The realized passages commute with the realized projection. -/
theorem real_natE (b : Bool) : (Ar.realize e ▷ D.letter b) ≫ P.real b = P.real b ≫ (D.letter b ◁ Ar.realize e) :=
  realPass_natural (Ar.rincl_iso U) (P.natE b)

/-- The realized passage times its adjoint is the range projection beside the letter. -/
theorem real_iso (b : Bool) : P.real b ≫ d.adjoint (P.real b) = (d.adjoint (Ar.rincl U) ≫ Ar.rincl U) ▷ D.letter b :=
  realPass_iso (Ar.rincl_iso U) (P.pass b).unitary_left

/-- The adjoint realized passage times the passage is the range projection beside the letter. -/
theorem real_coiso (b : Bool) : d.adjoint (P.real b) ≫ P.real b = D.letter b ◁ (d.adjoint (Ar.rincl U) ≫ Ar.rincl U) :=
  realPass_coiso (Ar.rincl_iso U) (P.pass b).unitary_right

/-- The realized passages pass the realized multiplication. -/
theorem real_natMul (b : Bool) :
    (((d.adjoint (Ar.rincl U) ⊗ₘ d.adjoint (Ar.rincl U)) ≫ mu ≫ Ar.rincl U) ▷ D.letter b) ≫ P.real b =
      pairPass (P.real b) ≫ (D.letter b ◁ ((d.adjoint (Ar.rincl U) ⊗ₘ d.adjoint (Ar.rincl U)) ≫ mu ≫ Ar.rincl U)) :=
  realPass_mul (Ar.rincl_iso U) (P.natMul b)

/-- **The realized product passes the letter as the cable of the realized passage**, the cable written out. -/
theorem real_rmul (b : Bool) :
    (Ar.rmul mu ▷ D.letter b) ≫ P.real b =
      (α_ _ _ _).hom ≫ (D.wordObj (Ar.rword U) ◁ P.real b) ≫ (α_ _ _ _).inv ≫ (P.real b ▷ D.wordObj (Ar.rword U)) ≫
        (α_ _ _ _).hom ≫ (D.letter b ◁ Ar.rmul mu) := by
  rw [Realized.rmul_eq, P.real_natMul b, pairPass]
  simp only [Category.assoc]

/-- The realized passages pass the realized unit. -/
theorem real_natUnit (b : Bool) :
    ((u ≫ Ar.rincl U) ▷ D.letter b) ≫ P.real b =
      (λ_ (D.letter b)).hom ≫ (ρ_ (D.letter b)).inv ≫ (D.letter b ◁ (u ≫ Ar.rincl U)) :=
  realPass_unit (Ar.rincl_iso U) (P.natUnit b)

/-- **The realized unit passes the letter by the unit flip**, after the inverse left unitor. -/
theorem real_runit (b : Bool) :
    (λ_ (D.letter b)).inv ≫ ((Ar.runit u ▷ D.letter b) ≫ P.real b) =
      (ρ_ (D.letter b)).inv ≫ (D.letter b ◁ Ar.runit u) := by
  show (λ_ (D.letter b)).inv ≫ (((d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ Ar.rincl U) ▷ D.letter b) ≫ P.real b) =
    (ρ_ (D.letter b)).inv ≫ (D.letter b ◁ (d.adjoint (𝟙 (𝟙_ C)) ≫ u ≫ Ar.rincl U))
  rw [d.adjoint_id, Category.id_comp, P.real_natUnit b, Iso.inv_hom_id_assoc]

/-- The realized passages pass the cup. -/
theorem real_cup :
    (ρ_ (D.wordObj (Ar.rword U))).inv ≫ (D.wordObj (Ar.rword U) ◁ D.cup) ≫ (α_ _ D.Wd D.W).inv ≫
        (P.real true ▷ D.W) ≫ (α_ D.Wd _ D.W).hom ≫ (D.Wd ◁ P.real false) ≫ (α_ D.Wd D.W _).inv =
      (d.adjoint (Ar.rincl U) ≫ Ar.rincl U) ≫ (λ_ (D.wordObj (Ar.rword U))).inv ≫ (D.cup ▷ D.wordObj (Ar.rword U)) :=
  realPass_cup (Ar.rincl_iso U) D.cup P.mate

end LetterPasses

/-- The realization of a map of a word is supported on the realization: it absorbs the range projection. -/
theorem realize_comp_rproj {U V : FreeMonoidalCategory L} (f : aread Ar.obj U ⟶ aread Ar.obj V) :
    Ar.realize f ≫ (d.adjoint (Ar.rincl V) ≫ Ar.rincl V) = Ar.realize f := by
  show (d.adjoint (Ar.rincl U) ≫ f ≫ Ar.rincl V) ≫ (d.adjoint (Ar.rincl V) ≫ Ar.rincl V) =
    d.adjoint (Ar.rincl U) ≫ f ≫ Ar.rincl V
  simp only [Category.assoc]
  rw [reassoc_of% (Ar.rincl_iso V)]

/-- The realization of a map of a word absorbs the range projection of its source. -/
theorem rproj_comp_realize {U V : FreeMonoidalCategory L} (f : aread Ar.obj U ⟶ aread Ar.obj V) :
    (d.adjoint (Ar.rincl U) ≫ Ar.rincl U) ≫ Ar.realize f = Ar.realize f := by
  show (d.adjoint (Ar.rincl U) ≫ Ar.rincl U) ≫ (d.adjoint (Ar.rincl U) ≫ f ≫ Ar.rincl V) =
    d.adjoint (Ar.rincl U) ≫ f ≫ Ar.rincl V
  simp only [Category.assoc]
  rw [reassoc_of% (Ar.rincl_iso U)]

end LetterPasses

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso

/-- **The passage of the points of the pair past the base word of a word with projection letters is unitary.** -/
theorem cellFrame_unitary (X : EWY) : (FRY X) * (FRY X)ᴴ = 1 ∧ (FRY X)ᴴ * (FRY X) = 1 :=
  CodeFamily.cablePass_unitary _ fun i => (wordCar (PBY) ((BWY) X)).magic (Fine.lastTwo Y.O.sort i)

/-- **A map whiskered on the right by a word with a unitary isometry reads as the map tensored with the identity.** -/
theorem cellRead_whiskerRight_wire {Z : EWY} (hZ : (JCY) Z) {X₁ X₂ : EWY} {g : X₁ ⟶ X₂}
    (hg : g ∈ (EActY).actual) : (CRY) (g ▷ Z) = rtensorMat ((CRY) g) (WTY Z) :=
  (congrArg (CRY) (tensorHom_id g Z).symm).trans
    (((CRtens) hg ((EActY).id_mem Z)).trans
      (ltensorMat_one_mul_rtensorMat (cellFrame_unitary Y X₂).2 ((CRid) hZ) _))

/-- **The reading of a passage through a letter**, on the coordinates of the letter and of the word. -/
def cellLetterRead (b : Bool) {X : EWY} (p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X) :
    Matrix (TUPY × ((WTY ((ExtCY).letter b)) × (WTY X))) (TUPY × ((WTY X) × (WTY ((ExtCY).letter b)))) ℂ :=
  (CRY) p

/-- **The reading of a passage through a letter natural for a map**: the passage read after the map tensored with the
letter is the map carried past the letter by the points of the pair read after the passage. -/
theorem cellRead_letter_natural (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    (hp : p ∈ (EActY).actual) {g : X ⟶ X} (hg : g ∈ (EActY).actual)
    (h : (g ▷ (ExtCY).letter b) ≫ p = p ≫ ((ExtCY).letter b ◁ g)) :
    cellLetterRead Y b p * rtensorMat ((CRY) g) (WTY ((ExtCY).letter b)) =
      ltensorMat (FRY ((ExtCY).letter b)) ((CRY) g) * cellLetterRead Y b p :=
  (congrArg ((CRY) p * ·) (cellRead_whiskerRight_wire Y ((CLcoiso) b) hg).symm).trans
    (((CRcomp) ((EActY).whiskerRight_mem _ hg) hp).symm.trans
    ((congrArg (CRY) h).trans
    (((CRcomp) hp ((EActY).whiskerLeft_mem _ hg)).trans
    (congrArg (· * (CRY) p) ((CRwl) ((CLcoiso) b) hg)))))

/-- **The reading of the inverse passage through a letter**, on the coordinates of the word and of the letter. -/
def cellLetterReadAdj (b : Bool) {X : EWY} (q : (ExtCY).letter b ⊗ X ⟶ X ⊗ (ExtCY).letter b) :
    Matrix (TUPY × ((WTY X) × (WTY ((ExtCY).letter b)))) (TUPY × ((WTY ((ExtCY).letter b)) × (WTY X))) ℂ :=
  (CRY) q

/-- The adjoint reading of a passage through a letter is the dagger of its reading. -/
theorem cellLetterReadAdj_adjoint (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    (hp : p ∈ (EActY).actual) : (cellLetterRead Y b p)ᴴ = cellLetterReadAdj Y b ((EDagY).adjoint p) :=
  ((CRadj) hp).symm

/-- The adjoint reading of `q` times the reading of `p` is the reading of `p ≫ q`. -/
theorem cellLetterRead_comp_adj (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    {q : (ExtCY).letter b ⊗ X ⟶ X ⊗ (ExtCY).letter b} (hp : p ∈ (EActY).actual) (hq : q ∈ (EActY).actual) :
    cellLetterReadAdj Y b q * cellLetterRead Y b p = (CRY) (p ≫ q) :=
  ((CRcomp) hp hq).symm

/-- The reading of `p` times the adjoint reading of `q` is the reading of `q ≫ p`. -/
theorem cellLetterRead_adj_comp (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    {q : (ExtCY).letter b ⊗ X ⟶ X ⊗ (ExtCY).letter b} (hq : q ∈ (EActY).actual) (hp : p ∈ (EActY).actual) :
    cellLetterRead Y b p * cellLetterReadAdj Y b q = (CRY) (q ≫ p) :=
  ((CRcomp) hq hp).symm

/-- **The reading of a passage through a letter commutes with the left multiplications of the points** (Lemma 13.19,
the product law). -/
theorem cellLetterRead_frameLeft (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    (hp : p ∈ (EActY).actual) (s : TUPY) :
    cellLetterRead Y b p * (leftMulR (copyReg TUPY) (Pi.single s 1) ⊗ₖ
        (1 : Matrix ((WTY X) × (WTY ((ExtCY).letter b))) ((WTY X) × (WTY ((ExtCY).letter b))) ℂ)) =
      (leftMulR (copyReg TUPY) (Pi.single s 1) ⊗ₖ
        (1 : Matrix ((WTY ((ExtCY).letter b)) × (WTY X)) ((WTY ((ExtCY).letter b)) × (WTY X)) ℂ)) *
        cellLetterRead Y b p :=
  (CRfl) hp s

set_option maxHeartbeats 400000 in
/-- **The reading of a passage through a letter commutes with the right actions of the points** through the cables of
the passages of the points past the word and the letter, in the two orders Lemma 13.19. -/
theorem cellLetterRead_frameRight (b : Bool) {X : EWY} {p : X ⊗ (ExtCY).letter b ⟶ (ExtCY).letter b ⊗ X}
    (hp : p ∈ (EActY).actual) (z : TUPY → ℂ) :
    cellLetterRead Y b p * passRightAct (copyReg TUPY)
        ((unitaryPass (FRY X) (cellFrame_unitary Y X).1 (cellFrame_unitary Y X).2).cable
          (unitaryPass (FRY ((ExtCY).letter b)) (cellFrame_unitary Y ((ExtCY).letter b)).1
            (cellFrame_unitary Y ((ExtCY).letter b)).2)) z =
      passRightAct (copyReg TUPY)
        ((unitaryPass (FRY ((ExtCY).letter b)) (cellFrame_unitary Y ((ExtCY).letter b)).1
            (cellFrame_unitary Y ((ExtCY).letter b)).2).cable
          (unitaryPass (FRY X) (cellFrame_unitary Y X).1 (cellFrame_unitary Y X).2)) z * cellLetterRead Y b p :=
  (congrArg (fun x : Matrix (TUPY × ((WTY X) × (WTY ((ExtCY).letter b))))
      (TUPY × ((WTY X) × (WTY ((ExtCY).letter b)))) ℂ => cellLetterRead Y b p * x)
      (passRightAct_congr (Q := (PPY) (X ⊗ (ExtCY).letter b)) ((CPcable) X ((ExtCY).letter b)) z)).trans
    (((CRfr) hp z).trans (congrArg (fun x : Matrix (TUPY × ((WTY ((ExtCY).letter b)) × (WTY X)))
      (TUPY × ((WTY ((ExtCY).letter b)) × (WTY X))) ℂ => x * cellLetterRead Y b p)
      (passRightAct_congr (Q := (PPY) ((ExtCY).letter b ⊗ X)) ((CPcable) ((ExtCY).letter b) X) z).symm))

/-- **The passage of the points of the pair past `Wᵛ` is the mate of their passage past `W`** (Section 15): the
blocks of the charged carriers of grades `1` and `N − 1` are transposes of each other, and the two slots of the pair
belong to the two outer codes, whose blocks commute. -/
theorem cellFrame_mate (y : Fin q) (a₁ a₀ : TUPY) (y' : Fin q) :
    (FRY ((ExtCY).letter true)) (y, a₁) (a₀, y') = (FRY ((ExtCY).letter false)) (y', a₀) (a₁, y) := by
  have hsum : (1 + (period - 1)) % period = 0 := by
    rw [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr (NeZero.ne period)), Nat.mod_self]
  have hm := (old_mates S C finite).2 1 (period - 1) hsum
  have key : ∀ (s t : Bool), s ≠ t → ∀ (j l : S.outer.X s) (j' l' : S.outer.X t),
      passageBlock ((S.W 1).pass s) j l * passageBlock ((S.W 1).pass t) j' l' =
        passageBlock ((S.W 1).pass t) j' l' * passageBlock ((S.W 1).pass s) j l := by
    intro s t hst
    cases s <;> cases t
    · exact absurd rfl hst
    · exact outer_blocks_commute (S.W 1)
    · intro j l j' l'
      exact (outer_blocks_commute (S.W 1) j' l' j l).symm
    · exact absurd rfl hst
  have hc := key _ _ (cellLastTwo_ne Y) (a₀ 0) (a₁ 0) (a₀ 1) (a₁ 1)
  show S.outer.framePassage Y.M.Lv (Fine.lastTwo Y.O.sort) (y, a₁) (a₀, y') =
    S.outer.framePassage Y.M.L1 (Fine.lastTwo Y.O.sort) (y', a₀) (a₁, y)
  rw [leftLv_eq Y.M, leftL1_eq Y.M]
  show Opened.cableBlocks (fun i => (S.W (period - 1)).pass (Fine.lastTwo Y.O.sort i)) a₁ a₀ y y' =
    Opened.cableBlocks (fun i => (S.W 1).pass (Fine.lastTwo Y.O.sort i)) a₀ a₁ y' y
  simp only [Opened.cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [hm, hm]
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [← Matrix.transpose_mul, Matrix.transpose_apply]
  exact congrFun (congrFun hc.symm y') y

/-- **The realization of the cup of the wire in the one-letter words** (Lemma 15.17): the cup followed by the inverse
right unitor on `W`. -/
theorem realize_cellCupW : (AlphY).realize (cellCupW Y).hom =
    (ExtCY).cup ≫ ((ExtCY).Wd ◁ (ρ_ (ExtCY).W).inv) :=
  realize_cup_eq (d := EDagY) (ExtCY).cup

/-- The inverse right unitor of a word with a unitary isometry reads as the adjoint of the right unitor matrix. -/
theorem cellRead_rightUnitor_inv_wire {Z : EWY} (hZ : (JCY) Z) : (CRY) (ρ_ Z).inv =
    ((1 : Matrix TUPY TUPY ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (WTY Z))ᴴ := by
  have h := (CRru) ((EActY).id_mem (Z ⊗ 𝟙_ (EWY)))
  have hid : (CRY) (𝟙 (Z ⊗ 𝟙_ (EWY))) = 1 := (CRid) (hZ.tensor _ (extCoiso_empty _))
  conv at h => rhs; rw [hid, Matrix.one_mul]
  exact (congrArg (CRY) (Category.comp_id (ρ_ Z).inv).symm).trans h

/-- The inverse right unitor on `W` reads as the adjoint of the right unitor matrix beside the points. -/
theorem cellRead_rightUnitor_inv_W : (CRY) (ρ_ (ExtCY).W).inv =
    ((1 : Matrix TUPY TUPY ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (WTY ((ExtCY).letter false)))ᴴ :=
  cellRead_rightUnitor_inv_wire Y ((CLcoiso) false)

/-- The inverse right unitor on `W` is actual: it is the inclusion of the letter `W` into its one-letter word. -/
theorem rightUnitor_inv_W_actual : (ρ_ (ExtCY).W).inv ∈ (EActY).actual :=
  (AlphY).ι_actual (Sum.inl false)

/-- The cup of the wire reads as the identity of the points beside the adjoint of the opened cap. -/
theorem cellRead_cup_cap : (CRY) (ExtCY).cup =
    (1 : Matrix TUPY TUPY ℂ) ⊗ₖ (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ :=
  cup_of_reads (cellFrame_unitary Y ((ExtCY).letter true)).2 (cellLastRead_cellCupW Y)
    ((congrArg (CRY) (realize_cellCupW Y)).trans
      ((CRcomp) (ExtCY).cup_actual ((EActY).whiskerLeft_mem (ExtCY).Wd (rightUnitor_inv_W_actual Y))))
    ((CRwl) ((CLcoiso) true) (rightUnitor_inv_W_actual Y)) (cellRead_rightUnitor_inv_W Y)

/-- **The cup of the wire reads as the coordinate copairing beside the points** (Lemma 15.17, the
reader bends): from the
reading of its realization (`cellLastRead_cellCupW`), through the passage of the points past `Wᵛ` and the reading of
the inverse right unitor on `W`. -/
theorem cellRead_cup : (CRY) (ExtCY).cup =
    (1 : Matrix TUPY TUPY ℂ) ⊗ₖ NativeOwner.copairingColumn (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have e : (CodeFamily.Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)ᴴ =
      NativeOwner.copairingColumn (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [capMat_conjTranspose_eq]
    ext ⟨y, y'⟩ u
    simp [NativeOwner.copairingColumn, Matrix.one_apply]
  exact (cellRead_cup_cap Y).trans (congrArg (fun x => (1 : Matrix TUPY TUPY ℂ) ⊗ₖ x) e)

section Passes

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))} {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}

open scoped Notation.XWU

/-- **The half-passage of the opened word of a code of the cell through a letter** (Lemma 15.17): the reading
at the pair of slots of the passage of its realization through the letter, followed by the passage of the points of
the pair past the letter; on the pin tuples of the last two slots and the coordinates of the realization word. -/
def letterT (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    Matrix ((WTY ((ExtCY).letter b)) × (TUPY × (WTY (XWU)))) ((TUPY × (WTY (XWU))) × (WTY ((ExtCY).letter b))) ℂ :=
  letterMat (FRY ((ExtCY).letter b)) (cellLetterRead Y b (P.real b))

/-- **The half-passage keeps the reading of every map for which the passage is natural**, in particular the
projection and the range of the code. -/
theorem letterT_natural (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) {g : XWU ⟶ XWU}
    (hg : g ∈ (EActY).actual) (h : (g ▷ (ExtCY).letter b) ≫ P.real b = P.real b ≫ ((ExtCY).letter b ◁ g)) :
    letterT Y P b * ((CRY) g ⊗ₖ (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ)) =
      ((1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) ⊗ₖ (CRY) g) * letterT Y P b :=
  letterMat_range (cellFrame_unitary Y _).1 (cellRead_letter_natural Y b (P.real_actual b) hg h)

/-- **The half-passage keeps the projection of the code** (`support` of the compressed passage). -/
theorem letterT_support (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (he : e ∈ (EActY).actual) :
    letterT Y P b * ((CRY) ((AlphY).realize e) ⊗ₖ
        (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ)) =
      ((1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) ⊗ₖ (CRY) ((AlphY).realize e)) *
        letterT Y P b :=
  letterT_natural Y P b (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) he) (P.real_natE b)

/-- The reading of the realization projection of the word, absorbed by the reading of a realized map. -/
theorem cellRead_rproj_mul {V : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))}
    {f : aread (AlphY).obj V ⟶ aread (AlphY).obj U} (hf : f ∈ (EActY).actual) :
    (CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U) * (CRY) ((AlphY).realize f) =
      (CRY) ((AlphY).realize f) :=
  ((CRcomp) (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hf)
      ((EActY).comp_mem ((EActY).adjoint_mem ((AlphY).rincl_actual U)) ((AlphY).rincl_actual U))).symm.trans
    (congrArg (CRY) (realize_comp_rproj (AlphY) f))

/-- **The half-passage is an isometry on the projection of the code** (`isoOn` of the compressed passage). -/
theorem letterT_isoOn (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (he : e ∈ (EActY).actual) :
    (letterT Y P b)ᴴ * letterT Y P b * ((CRY) ((AlphY).realize e) ⊗ₖ
        (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ)) =
      (CRY) ((AlphY).realize e) ⊗ₖ (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) := by
  have hπ := P.real_actual b
  have hrp : (EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem ((AlphY).rincl_actual U)) ((AlphY).rincl_actual U)
  have k1 : cellLetterReadAdj Y b ((EDagY).adjoint (P.real b)) * cellLetterRead Y b (P.real b) =
      rtensorMat ((CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U)) (WTY ((ExtCY).letter b)) :=
    (cellLetterRead_comp_adj Y b hπ ((EActY).adjoint_mem hπ)).trans
      ((congrArg (CRY) (P.real_iso b)).trans (cellRead_whiskerRight_wire Y ((CLcoiso) b) hrp))
  have k0 : (cellLetterRead Y b (P.real b))ᴴ * cellLetterRead Y b (P.real b) =
      rtensorMat ((CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U)) (WTY ((ExtCY).letter b)) :=
    (congrArg (fun x : Matrix (TUPY × ((WTY (XWU)) × (WTY ((ExtCY).letter b))))
      (TUPY × ((WTY ((ExtCY).letter b)) × (WTY (XWU)))) ℂ =>
        x * cellLetterRead Y b (P.real b)) (cellLetterReadAdj_adjoint Y b hπ)).trans k1
  exact letterMat_iso (cellFrame_unitary Y _).2
    ((congrArg (fun x : Matrix (TUPY × ((WTY (XWU)) × (WTY ((ExtCY).letter b))))
      (TUPY × ((WTY (XWU)) × (WTY ((ExtCY).letter b)))) ℂ =>
        x * rtensorMat ((CRY) ((AlphY).realize e)) (WTY ((ExtCY).letter b))) k0).trans
      ((rtensorMat_mul _ _).symm.trans (congrArg (rtensorMat · (WTY ((ExtCY).letter b))) (cellRead_rproj_mul Y he))))

/-- **The half-passage is a coisometry on the projection of the code** (`coisoOn` of the compressed passage). -/
theorem letterT_coisoOn (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (he : e ∈ (EActY).actual) :
    letterT Y P b * (letterT Y P b)ᴴ * ((1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) ⊗ₖ
        (CRY) ((AlphY).realize e)) =
      (1 : Matrix (WTY ((ExtCY).letter b)) (WTY ((ExtCY).letter b)) ℂ) ⊗ₖ (CRY) ((AlphY).realize e) := by
  have hπ := P.real_actual b
  have hrp : (EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem ((AlphY).rincl_actual U)) ((AlphY).rincl_actual U)
  have k1 : cellLetterRead Y b (P.real b) * cellLetterReadAdj Y b ((EDagY).adjoint (P.real b)) =
      ltensorMat (FRY ((ExtCY).letter b)) ((CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U)) :=
    (cellLetterRead_adj_comp Y b ((EActY).adjoint_mem hπ) hπ).trans
      ((congrArg (CRY) (P.real_coiso b)).trans ((CRwl) ((CLcoiso) b) hrp))
  have k0 : cellLetterRead Y b (P.real b) * (cellLetterRead Y b (P.real b))ᴴ =
      ltensorMat (FRY ((ExtCY).letter b)) ((CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U)) :=
    (congrArg (fun x : Matrix (TUPY × ((WTY (XWU)) × (WTY ((ExtCY).letter b))))
      (TUPY × ((WTY ((ExtCY).letter b)) × (WTY (XWU)))) ℂ =>
        cellLetterRead Y b (P.real b) * x) (cellLetterReadAdj_adjoint Y b hπ)).trans k1
  exact letterMat_coiso (cellFrame_unitary Y _).1
    ((congrArg (fun x : Matrix (TUPY × ((WTY ((ExtCY).letter b)) × (WTY (XWU))))
      (TUPY × ((WTY ((ExtCY).letter b)) × (WTY (XWU)))) ℂ =>
        x * ltensorMat (FRY ((ExtCY).letter b)) ((CRY) ((AlphY).realize e))) k0).trans
      ((ltensorMat_mul _ (cellFrame_unitary Y _).1 _ _).symm.trans
        (congrArg (ltensorMat (FRY ((ExtCY).letter b))) (cellRead_rproj_mul Y he))))

/-- **The reading of the realized unit of a code**, on the coordinates of the realization word. -/
def cellUnitRead (u : 𝟙_ _ ⟶ aread (AlphY).obj U) : Matrix (TUPY × (WTY (XWU))) (TUPY × Unit) ℂ :=
  (CRY) ((AlphY).runit u)

/-- **The reading of the realized product of a code**, on the coordinates of the realization word. -/
def cellMulRead (mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U) :
    Matrix (TUPY × (WTY (XWU))) (TUPY × ((WTY (XWU)) × (WTY (XWU)))) ℂ :=
  (CRY) ((AlphY).rmul mu)

/-- **The half-passage passes the unit of the code** (Lemma 15.17, the unit law; `unit` of the compressed passage): the
reading of the realized unit on the unit of the COPY algebra of the points. -/
theorem letterT_unit (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (hu : u ∈ (EActY).actual) :
    MatrixPassNatural (unitCarrierPassage (H := WTY ((ExtCY).letter b))) (letterT Y P b)
      (cellUnitRead Y u * BundleCodeReads.colA TUPY) := by
  have hr : (AlphY).runit u ∈ (EActY).actual := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (U := FreeMonoidalCategory.unit) hu
  have hw : (AlphY).runit u ▷ (ExtCY).letter b ∈ (EActY).actual := (EActY).whiskerRight_mem _ hr
  exact letterMat_unit_of_reads (cellFrame_unitary Y _).1 ((CPmagic) ((ExtCY).letter b)).rowSum
    ((CRlu) ((EActY).comp_mem hw (P.real_actual b))) ((CRcomp) hw (P.real_actual b))
    (cellRead_whiskerRight_wire Y ((CLcoiso) b) hr) ((CRru) ((EActY).whiskerLeft_mem _ hr)) ((CRwl) ((CLcoiso) b) hr)
    (congrArg (CRY) (P.real_runit b))

/-- **The half-passage passes the relative unit of the code** (Lemma 15.17, the passage equation on the common slot):
the reading of the realized unit at each pair of points is carried past the letter as the points pass it. -/
theorem letterT_rel (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (hu : u ∈ (EActY).actual) :
    MatrixPassNatural (FRY ((ExtCY).letter b)) (letterT Y P b)
      (cellUnitRead Y u * (CodeFamily.Carrier.rightUnitorMat TUPY)ᴴ) := by
  have hr : (AlphY).runit u ∈ (EActY).actual := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (U := FreeMonoidalCategory.unit) hu
  have hw : (AlphY).runit u ▷ (ExtCY).letter b ∈ (EActY).actual := (EActY).whiskerRight_mem _ hr
  exact letterMat_rel_of_reads (cellFrame_unitary Y _).1
    ((CRlu) ((EActY).comp_mem hw (P.real_actual b))) ((CRcomp) hw (P.real_actual b))
    (cellRead_whiskerRight_wire Y ((CLcoiso) b) hr) ((CRru) ((EActY).whiskerLeft_mem _ hr)) ((CRwl) ((CLcoiso) b) hr)
    (congrArg (CRY) (P.real_runit b))

/-- **The product law of the passage through a letter, read at the pair of slots** (Lemma 15.17): the reading of the
passage after the realized product is the realized product carried past the letter after the reading of the cable of
the passage over two copies of the word. -/
theorem cellLetter_pairRead (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (hmu : mu ∈ (EActY).actual) :
    cellLetterRead Y b (P.real b) * rtensorMat (cellMulRead Y mu) (WTY ((ExtCY).letter b)) =
      ltensorMat (FRY ((ExtCY).letter b)) (cellMulRead Y mu) *
        pairLetterRead (unitaryPass (FRY (XWU)) (cellFrame_unitary Y (XWU)).1 (cellFrame_unitary Y (XWU)).2)
          (cellLetterRead Y b (P.real b)) := by
  have hp := P.real_actual b
  have hm : (AlphY).rmul mu ∈ (EActY).actual :=
    (EActY).comp_mem ((ExtCY).appendIso_inv_actual _ _) (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (U := U.tensor U) (V := U) hmu)
  have hLm : (ExtCY).letter b ◁ (AlphY).rmul mu ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hm
  have h4 : (α_ _ _ _).hom ≫ ((ExtCY).letter b ◁ (AlphY).rmul mu) ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hLm
  have hpX : P.real b ▷ XWU ∈ (EActY).actual := (EActY).whiskerRight_mem _ hp
  have h3 : (P.real b ▷ XWU) ≫ (α_ _ _ _).hom ≫ ((ExtCY).letter b ◁ (AlphY).rmul mu) ∈ (EActY).actual :=
    (EActY).comp_mem hpX h4
  have h2 : (α_ _ _ _).inv ≫ (P.real b ▷ XWU) ≫ (α_ _ _ _).hom ≫ ((ExtCY).letter b ◁ (AlphY).rmul mu) ∈
      (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) h3
  have hXp : XWU ◁ P.real b ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hp
  have h1 := (EActY).comp_mem hXp h2
  have hwr : (AlphY).rmul mu ▷ (ExtCY).letter b ∈ (EActY).actual := (EActY).whiskerRight_mem _ hm
  exact pairLetterRead_of_reads (cellFrame_unitary Y (XWU)).1 (cellFrame_unitary Y (XWU)).2 ((CRcomp) hwr hp)
    (cellRead_whiskerRight_wire Y ((CLcoiso) b) hm)
    (congrArg (CRY) (P.real_rmul b)) ((CRah) h1) ((CRcomp) hXp h2) ((CRwl) ((CWcoiso) ((AlphY).rword U)) hp)
    ((CRai) h3) ((CRcomp) hpX h4) (cellRead_whiskerRight_wire Y ((CWcoiso) ((AlphY).rword U)) hp) ((CRah) hLm)
    ((CRwl) ((CLcoiso) b) hm)

/-- **The half-passage passes the product of the code through the multiplication map** (Lemma 15.17, the product law;
`mul` of the compressed passage): the reading of the realized product after the multiplication map of the points. -/
theorem letterT_mul (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (hmu : mu ∈ (EActY).actual) :
    MatrixPassNatural (successiveCablePassage (letterT Y P b) (letterT Y P b)) (letterT Y P b)
      (cellMulRead Y mu * jt (copyReg TUPY)
        (unitaryPass (FRY (XWU)) (cellFrame_unitary Y (XWU)).1 (cellFrame_unitary Y (XWU)).2) (WTY (XWU))) := by
  exact letterMat_mul (cellFrame_unitary Y ((ExtCY).letter b)).1 (cellFrame_unitary Y ((ExtCY).letter b)).2
    ((CPmagic) ((ExtCY).letter b)) (cellFrame_unitary Y (XWU)).1 (cellFrame_unitary Y (XWU)).2
    (cellLetterRead_frameLeft Y b (P.real_actual b)) (cellLetterRead_frameRight Y b (P.real_actual b))
    (cellLetter_pairRead Y P b hmu)

/-- **The half-passage on the coordinates `Fin q` of the letter**: the letters `W` and `Wᵛ` have the coordinates of
their carriers. -/
def letterTq (P : LetterPasses (AlphY) U e Pi mu u) :
    Bool → Matrix (Fin q × (TUPY × (WTY (XWU)))) ((TUPY × (WTY (XWU))) × Fin q) ℂ
  | false => letterT Y P false
  | true => letterT Y P true

/-- **The cup law of the half-passages through `Wᵛ` and `W`** (Lemma 15.17): the cup of the wire passes the two
passages up to the realization projection of the word, read at the pair of slots. -/
theorem letterTq_cup (P : LetterPasses (AlphY) U e Pi mu u) :
    mateShape (letterTq Y P true) * (letterTq Y P false)ᵀ =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U))ᵀ := by
  have hpt := P.real_actual true
  have hpf := P.real_actual false
  have hc := (ExtCY).cup_actual
  have a8 := ChainData.associator_inv_actual (act := EActY) (ExtCY).Wd (ExtCY).W (XWU)
  have a9 := (EActY).whiskerLeft_mem (ExtCY).Wd hpf
  have l5 := (EActY).comp_mem a9 a8
  have l4 := (EActY).comp_mem ((EActY).associator_mem (ExtCY).Wd (XWU) (ExtCY).W) l5
  have a6 := (EActY).whiskerRight_mem (ExtCY).W hpt
  have l3 := (EActY).comp_mem a6 l4
  have l2 := (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) (XWU) (ExtCY).Wd (ExtCY).W) l3
  have a3 := (EActY).whiskerLeft_mem (XWU) hc
  have l1 := (EActY).comp_mem a3 l2
  have r12 := (EActY).whiskerRight_mem (XWU) hc
  have r1 := (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) (XWU)) r12
  have hrp : (EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem ((AlphY).rincl_actual U)) ((AlphY).rincl_actual U)
  exact letterMat_cup_of_reads (cellFrame_unitary Y ((ExtCY).letter true)).1 (cellFrame_unitary Y (XWU)).2
    ((CPmagic) ((ExtCY).letter false) : CheckerboardBlockProjections (FRY ((ExtCY).letter false)))
    (cellFrame_mate Y) (cellRead_cup Y) ((CRru) l1) ((CRcomp) a3 l2)
    ((CRwl) ((CWcoiso) ((AlphY).rword U)) hc) ((CRai) l3) ((CRcomp) a6 l4)
    (cellRead_whiskerRight_wire Y ((CLcoiso) false) hpt) ((CRah) l5) ((CRcomp) a9 a8)
    ((CRwl) ((CLcoiso) true) hpf) ((CRaiw) ((CLcoiso) true) ((CLcoiso) false) ((CWcoiso) ((AlphY).rword U)))
    (congrArg (CRY) P.real_cup) ((CRcomp) hrp r1) ((CRlu) r12)
    (cellRead_whiskerRight_wire Y ((CWcoiso) ((AlphY).rword U)) hc)

/-- The half-passage on `Fin q` keeps the projection of the code. -/
theorem letterTq_support (P : LetterPasses (AlphY) U e Pi mu u) (he : e ∈ (EActY).actual) (b : Bool) :
    letterTq Y P b * ((CRY) ((AlphY).realize e) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CRY) ((AlphY).realize e)) * letterTq Y P b := by
  cases b
  · exact letterT_support Y P false he
  · exact letterT_support Y P true he

/-- The half-passage on `Fin q` is an isometry on the projection of the code. -/
theorem letterTq_isoOn (P : LetterPasses (AlphY) U e Pi mu u) (he : e ∈ (EActY).actual) (b : Bool) :
    (letterTq Y P b)ᴴ * letterTq Y P b * ((CRY) ((AlphY).realize e) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      (CRY) ((AlphY).realize e) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := by
  cases b
  · exact letterT_isoOn Y P false he
  · exact letterT_isoOn Y P true he

/-- The half-passage on `Fin q` is a coisometry on the projection of the code. -/
theorem letterTq_coisoOn (P : LetterPasses (AlphY) U e Pi mu u) (he : e ∈ (EActY).actual) (b : Bool) :
    letterTq Y P b * (letterTq Y P b)ᴴ * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CRY) ((AlphY).realize e)) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (CRY) ((AlphY).realize e) := by
  cases b
  · exact letterT_coisoOn Y P false he
  · exact letterT_coisoOn Y P true he

/-- The half-passage on `Fin q` passes the unit of the code. -/
theorem letterTq_unit (P : LetterPasses (AlphY) U e Pi mu u) (hu : u ∈ (EActY).actual) (b : Bool) :
    MatrixPassNatural (unitCarrierPassage (H := Fin q)) (letterTq Y P b)
      (cellUnitRead Y u * BundleCodeReads.colA TUPY) := by
  cases b
  · exact letterT_unit Y P false hu
  · exact letterT_unit Y P true hu

/-- The half-passage on `Fin q` passes the product of the code through the multiplication map. -/
theorem letterTq_mul (P : LetterPasses (AlphY) U e Pi mu u) (hmu : mu ∈ (EActY).actual) (b : Bool) :
    MatrixPassNatural (successiveCablePassage (letterTq Y P b) (letterTq Y P b)) (letterTq Y P b)
      (cellMulRead Y mu * jt (copyReg TUPY)
        (unitaryPass (FRY (XWU)) (cellFrame_unitary Y (XWU)).1 (cellFrame_unitary Y (XWU)).2) (WTY (XWU))) := by
  cases b
  · exact letterT_mul Y P false hmu
  · exact letterT_mul Y P true hmu

/-- **The cup law of the compressed half-passages** (for Lemma 15.17): in orthonormal coordinates `v` of the
range of the reading of the projection of the code, the compressed half-passages through `Wᵛ` and `W` satisfy the cup
law exactly. -/
theorem letterTq_compress_cup (P : LetterPasses (AlphY) U e Pi mu u) (he : e ∈ (EActY).actual) {k : ℕ}
    {v : Matrix (TUPY × (WTY (XWU))) (Fin k) ℂ} (iso : vᴴ * v = 1) (range : v * vᴴ = (CRY) ((AlphY).realize e)) :
    mateShape (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ vᴴ) * letterTq Y P true * (v ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ vᴴ) * letterTq Y P false *
        (v ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))ᵀ = 1 := by
  have hrp : (EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem ((AlphY).rincl_actual U)) ((AlphY).rincl_actual U)
  have hP : (CRY) ((AlphY).realize e) * (CRY) ((EDagY).adjoint ((AlphY).rincl U) ≫ (AlphY).rincl U) =
      (CRY) ((AlphY).realize e) :=
    ((CRcomp) hrp (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) he)).symm.trans
      (congrArg (CRY) (rproj_comp_realize (AlphY) e))
  exact mateShape_compress_cup iso range hP (letterTq_support Y P he false) (letterTq_cup Y P)

end Passes

end RNatCell

end SymPlGH.Evaluation.Odd.Record
