module

public import SymPlGH.Decision.Spaces.Pair.RangeDetector
public import SymPlGH.Decision.Spaces.Pair.RangeDuals
public import SymPlGH.Decision.Spaces.Pair.EnvelopeDetector
public import SymPlGH.Decision.Spaces.Pair.BraidedEnvelope

/-!
# Self-duality of the range detector

See Section 43.

Let `X` be a detector of a `ℂ`-linear monoidal dagger category and `p` a self-adjoint idempotent on its object
commuting with its passages and satisfying the naturality equation, so that the range of `p` is a detector of the
ranges natural for `X` (`natRangeDetector`). A cup `η : 𝟙 → X X` satisfying the naturality equation,
under which `p` is its own mate, with the
snake equations for its adjoint as cap and passed literally through every object by the cabled passage of `X`
with itself, cut by `p ⊗ p` is a self-duality of the range of `p` among the natural ranges
(`natRangeCup`): it gives the ambient duals of the detector ranges of the range detector with the identity
as conjugation (`natRangeAmbientDuals`), hence the conjugates of the pair criterion
(`natRangeCentralDuals`).

For a detector of the matrix envelope `Mat_ C` coming from `C` these hypotheses are checked in `C`: a state
`η : 𝟙 → A B` of `C` is a state of the envelope with one block (`envState`), whose adjoint is the costate with
the adjoint block (`adjoint_envState`). It satisfies the naturality equation, the mate equation of a
one-summand arrow and the
snake equations with its adjoint when `η` does (`envState_natural`, `envState_mate`, `envState_zig`,
`envState_zag`), and it is passed literally through every formal sum by the cabled passage of the envelope
detectors when `η` is passed through every object of `C` (`envState_pass`): the passage through a formal sum
is the passage through each summand.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section NatRange

variable {X : DetectorPassage d} (p : X.obj ⟶ X.obj) (hp : p ≫ p = p) (hps : d.adjoint p = p)
  (hpc : ∀ T : C, p ▷ T ≫ X.pass T = X.pass T ≫ T ◁ p) (hpn : X.Natural p)

variable (η : 𝟙_ C ⟶ X.obj ⊗ X.obj)

/-- **The cup cut by `p ⊗ p`**, from the unit to the product of two copies of the range of `p`. -/
def natRangeCup : 𝟙_ (NatRanges X) ⟶ natRangeObj p hp hps hpn ⊗ natRangeObj p hp hps hpn :=
  ObjectProperty.homMk (ObjectProperty.homMk ⟨η ≫ (p ⊗ₘ p), by
    change 𝟙 _ ≫ (η ≫ (p ⊗ₘ p)) ≫ (p ⊗ₘ p) = η ≫ (p ⊗ₘ p)
    rw [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom, hp]⟩)

variable (gens : Set (NaturalCat fun _ : Unit => natRangeDetector p hp hps hpc hpn))
  (hmem : TcProp (fun _ : Unit => natRangeDetector p hp hps hpc hpn) gens ⟨(natRangeDetector p hp hps hpc hpn).obj⟩)
  (hpass : ∀ T : C, X.Natural (X.pass T))
  (hsymm : (p ⊗ₘ p) ≫ X.pass X.obj ≫ X.pass X.obj = p ⊗ₘ p)

include hpc in
/-- The range cup is natural when the cup is. -/
theorem natRangeCup_natural (hη : X.Natural η) :
    (natRangeDetector p hp hps hpc hpn).Natural (natRangeCup p hp hps hpn η) :=
  natRangeDetector_natural_of p hp hps hpc hpn _
    (DetectorPassage.natural_comp hη (DetectorPassage.natural_tensorHom hpn hpn))

include hp hps in
/-- The range cup satisfies the zig identity when the cup does. -/
theorem natRangeCup_zig (hmate : η ≫ p ▷ X.obj = η ≫ X.obj ◁ p)
    (zig : X.obj ◁ η ≫ (α_ _ _ _).inv ≫ d.adjoint η ▷ X.obj = (ρ_ _).hom ≫ (λ_ _).inv) :
    (natRangeObj p hp hps hpn) ◁ natRangeCup p hp hps hpn η ≫ (α_ _ _ _).inv ≫
        (natRangeDagger X).adjoint (natRangeCup p hp hps hpn η) ▷ (natRangeObj p hp hps hpn) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have hcap : p ▷ X.obj ≫ d.adjoint η = X.obj ◁ p ≫ d.adjoint η := by
    have h := congrArg d.adjoint hmate
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hps] at h
    exact h
  have hadj : d.adjoint (η ≫ (p ⊗ₘ p)) = (p ⊗ₘ p) ≫ d.adjoint η := by
    have ht : d.adjoint (p ⊗ₘ p) = p ⊗ₘ p := by
      rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hps, whisker_exchange]
    rw [d.adjoint_comp, ht]
  apply natRangeUnd_injective
  change (p ⊗ₘ (η ≫ (p ⊗ₘ p))) ≫ ((p ⊗ₘ (p ⊗ₘ p)) ≫ (α_ _ _ _).inv) ≫ (d.adjoint (η ≫ (p ⊗ₘ p)) ⊗ₘ p) =
    ((p ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ X.obj).hom) ≫ (p ≫ (λ_ X.obj).inv)
  rw [hadj]
  exact range_zig η (d.adjoint η) hp hp hmate hcap zig

include hp hps in
/-- The range cup satisfies the zag identity when the cup does. -/
theorem natRangeCup_zag (hmate : η ≫ p ▷ X.obj = η ≫ X.obj ◁ p)
    (zag : η ▷ X.obj ≫ (α_ _ _ _).hom ≫ X.obj ◁ d.adjoint η = (λ_ _).hom ≫ (ρ_ _).inv) :
    natRangeCup p hp hps hpn η ▷ (natRangeObj p hp hps hpn) ≫ (α_ _ _ _).hom ≫
        (natRangeObj p hp hps hpn) ◁ (natRangeDagger X).adjoint (natRangeCup p hp hps hpn η) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have hcap : p ▷ X.obj ≫ d.adjoint η = X.obj ◁ p ≫ d.adjoint η := by
    have h := congrArg d.adjoint hmate
    simp only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hps] at h
    exact h
  have hadj : d.adjoint (η ≫ (p ⊗ₘ p)) = (p ⊗ₘ p) ≫ d.adjoint η := by
    have ht : d.adjoint (p ⊗ₘ p) = p ⊗ₘ p := by
      rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hps, whisker_exchange]
    rw [d.adjoint_comp, ht]
  apply natRangeUnd_injective
  change ((η ≫ (p ⊗ₘ p)) ⊗ₘ p) ≫ (((p ⊗ₘ p) ⊗ₘ p) ≫ (α_ _ _ _).hom) ≫ (p ⊗ₘ d.adjoint (η ≫ (p ⊗ₘ p))) =
    ((𝟙 (𝟙_ C) ⊗ₘ p) ≫ (λ_ X.obj).hom) ≫ (p ≫ (ρ_ X.obj).inv)
  rw [hadj]
  exact range_zag η (d.adjoint η) hp hp hmate hcap zag

include hpc in
/-- **The cabled passage of `X` with itself commutes with the projections** `p ⊗ p` and a projection `b` of
the passed object that `p` balances. -/
theorem cablePass_cut {T : C} (b : T ⟶ T) (hbal : (p ⊗ₘ b) ≫ X.pass T = X.pass T ≫ (b ⊗ₘ p)) :
    ((p ⊗ₘ p) ⊗ₘ b) ≫ DetectorPassage.cablePass X X T =
      DetectorPassage.cablePass X X T ≫ (b ⊗ₘ (p ⊗ₘ p)) := by
  unfold DetectorPassage.cablePass
  have m1 : (p ⊗ₘ (p ⊗ₘ b)) ≫ X.obj ◁ X.pass T = X.obj ◁ X.pass T ≫ (p ⊗ₘ (b ⊗ₘ p)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hbal,
      Category.comp_id, Category.id_comp]
  have m2 : ((p ⊗ₘ b) ⊗ₘ p) ≫ X.pass T ▷ X.obj = X.pass T ▷ X.obj ≫ ((b ⊗ₘ p) ⊗ₘ p) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hbal,
      Category.comp_id, Category.id_comp]
  rw [← Category.assoc, associator_naturality, Category.assoc, ← Category.assoc (p ⊗ₘ (p ⊗ₘ b)), m1,
    Category.assoc, ← Category.assoc (p ⊗ₘ (b ⊗ₘ p)), associator_inv_naturality, Category.assoc,
    ← Category.assoc ((p ⊗ₘ b) ⊗ₘ p), m2, Category.assoc, associator_naturality]
  simp only [Category.assoc]

include hp hpc in
/-- **The cut cup passes a cut object** through the cabled passage of `X` cut by the projections: the
underlying statement of `natRangeCup_pass`. -/
theorem cut_cup_pass {T : C} (b : T ⟶ T) (hb : b ≫ b = b) (hbal : (p ⊗ₘ b) ≫ X.pass T = X.pass T ≫ (b ⊗ₘ p))
    (hpassC : η ▷ T ≫ DetectorPassage.cablePass X X T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η) :
    ((η ≫ (p ⊗ₘ p)) ⊗ₘ b) ≫ ((((p ⊗ₘ p) ⊗ₘ b) ≫ (α_ X.obj X.obj T).hom) ≫
      ((p ⊗ₘ ((p ⊗ₘ b) ≫ X.pass T)) ≫ (((p ⊗ₘ (b ⊗ₘ p)) ≫ (α_ X.obj T X.obj).inv) ≫
        ((((p ⊗ₘ b) ≫ X.pass T) ⊗ₘ p) ≫ (((b ⊗ₘ p) ⊗ₘ p) ≫ (α_ T X.obj X.obj).hom))))) =
    ((𝟙 (𝟙_ C) ⊗ₘ b) ≫ (λ_ T).hom) ≫ ((b ≫ (ρ_ T).inv) ≫ (b ⊗ₘ (η ≫ (p ⊗ₘ p)))) := by
  have hpp : (p ⊗ₘ p) ≫ (p ⊗ₘ p) = p ⊗ₘ p := by rw [tensorHom_comp_tensorHom, hp]
  have hbp : (b ⊗ₘ p) ≫ (b ⊗ₘ p) = b ⊗ₘ p := by rw [tensorHom_comp_tensorHom, hb, hp]
  have e1 : ∀ {W : C} (k : (X.obj ⊗ X.obj) ⊗ T ⟶ W),
      ((η ≫ (p ⊗ₘ p)) ⊗ₘ b) ≫ ((p ⊗ₘ p) ⊗ₘ b) ≫ k = ((η ≫ (p ⊗ₘ p)) ⊗ₘ b) ≫ k := by
    intro W k
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.assoc, hpp, hb]
  have e2 : ∀ {W : C} (k : (X.obj ⊗ T) ⊗ X.obj ⟶ W),
      (p ⊗ₘ (X.pass T ≫ (b ⊗ₘ p))) ≫ (p ⊗ₘ (b ⊗ₘ p)) ≫ (α_ X.obj T X.obj).inv ≫ k =
        X.obj ◁ X.pass T ≫ (α_ X.obj T X.obj).inv ≫ ((p ⊗ₘ b) ⊗ₘ p) ≫ k := by
    intro W k
    have h : p ⊗ₘ (X.pass T ≫ (b ⊗ₘ p)) = X.obj ◁ X.pass T ≫ (p ⊗ₘ (b ⊗ₘ p)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [← Category.assoc, tensorHom_comp_tensorHom, hp, Category.assoc, hbp, h, Category.assoc,
      associator_inv_naturality_assoc]
  have e3 :
      ((p ⊗ₘ b) ⊗ₘ p) ≫ ((X.pass T ≫ (b ⊗ₘ p)) ⊗ₘ p) ≫ ((b ⊗ₘ p) ⊗ₘ p) ≫ (α_ T X.obj X.obj).hom =
        X.pass T ▷ X.obj ≫ (α_ T X.obj X.obj).hom ≫ (b ⊗ₘ (p ⊗ₘ p)) := by
    have h1 : (p ⊗ₘ b) ≫ X.pass T ≫ (b ⊗ₘ p) = X.pass T ≫ (b ⊗ₘ p) := by
      rw [← Category.assoc, hbal, Category.assoc, hbp]
    have h2 : (X.pass T ≫ (b ⊗ₘ p)) ⊗ₘ p = X.pass T ▷ X.obj ≫ ((b ⊗ₘ p) ⊗ₘ p) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [← Category.assoc, tensorHom_comp_tensorHom, hp, h1, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc, hbp, hp, h2, Category.assoc, associator_naturality]
  have cut := cablePass_cut p hpc b hbal
  unfold DetectorPassage.cablePass at cut hpassC
  rw [hbal]
  simp only [Category.assoc]
  rw [e1, e2, e3]
  have hu : (η ≫ (p ⊗ₘ p)) ⊗ₘ b = η ▷ T ≫ ((p ⊗ₘ p) ⊗ₘ b) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hbb : (b ⊗ₘ (p ⊗ₘ p)) ≫ (b ⊗ₘ (p ⊗ₘ p)) = b ⊗ₘ (p ⊗ₘ p) := by
    rw [tensorHom_comp_tensorHom, hb, hpp]
  have hw : T ◁ η ≫ (b ⊗ₘ (p ⊗ₘ p)) = b ⊗ₘ (η ≫ (p ⊗ₘ p)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hr : b ≫ (ρ_ T).inv ≫ (b ⊗ₘ (η ≫ (p ⊗ₘ p))) = (ρ_ T).inv ≫ (b ⊗ₘ (η ≫ (p ⊗ₘ p))) := by
    rw [rightUnitor_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom, hb, Category.id_comp]
  calc ((η ≫ (p ⊗ₘ p)) ⊗ₘ b) ≫ (α_ X.obj X.obj T).hom ≫ X.obj ◁ X.pass T ≫ (α_ X.obj T X.obj).inv ≫
        X.pass T ▷ X.obj ≫ (α_ T X.obj X.obj).hom ≫ (b ⊗ₘ (p ⊗ₘ p))
      = η ▷ T ≫ (((p ⊗ₘ p) ⊗ₘ b) ≫ (α_ X.obj X.obj T).hom ≫ X.obj ◁ X.pass T ≫ (α_ X.obj T X.obj).inv ≫
          X.pass T ▷ X.obj ≫ (α_ T X.obj X.obj).hom) ≫ (b ⊗ₘ (p ⊗ₘ p)) := by
        rw [hu]; simp only [Category.assoc]
    _ = (η ▷ T ≫ (α_ X.obj X.obj T).hom ≫ X.obj ◁ X.pass T ≫ (α_ X.obj T X.obj).inv ≫
          X.pass T ▷ X.obj ≫ (α_ T X.obj X.obj).hom) ≫ (b ⊗ₘ (p ⊗ₘ p)) := by
        rw [cut]; simp only [Category.assoc, hbb]
    _ = (λ_ T).hom ≫ (ρ_ T).inv ≫ (b ⊗ₘ (η ≫ (p ⊗ₘ p))) := by
        rw [hpassC]; simp only [Category.assoc, hw]
    _ = (𝟙 (𝟙_ C) ⊗ₘ b) ≫ (λ_ T).hom ≫ b ≫ (ρ_ T).inv ≫ (b ⊗ₘ (η ≫ (p ⊗ₘ p))) := by
        rw [hr, id_tensorHom, leftUnitor_naturality_assoc, hr]

include hp hpc in
/-- **The cut cup passes every natural range** through the cabled passage of the range detector with itself,
when the cup passes every object through the cabled passage of `X` with itself. -/
theorem natRangeCup_pass
    (hpassC : ∀ T : C, η ▷ T ≫ DetectorPassage.cablePass X X T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η)
    (T : NatRanges X) :
    natRangeCup p hp hps hpn η ▷ T ≫
        DetectorPassage.cablePass (natRangeDetector p hp hps hpc hpn) (natRangeDetector p hp hps hpc hpn) T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ natRangeCup p hp hps hpn η := by
  apply natRangeUnd_injective
  exact cut_cup_pass p hp hpc η T.obj.obj.p T.obj.obj.idem (natRange_balance p hpc T.property) (hpassC _)

variable {η}

/-- **The self-duality of the range detector** (Sections 44 and 43): the cup cut by `p ⊗ p` and its adjoint
are ambient duals of the detector ranges of the range detector, with the identity as conjugation. -/
def natRangeAmbientDuals (hη : X.Natural η) (hmate : η ≫ p ▷ X.obj = η ≫ X.obj ◁ p)
    (zig : X.obj ◁ η ≫ (α_ _ _ _).inv ≫ d.adjoint η ▷ X.obj = (ρ_ _).hom ≫ (λ_ _).inv)
    (zag : η ▷ X.obj ≫ (α_ _ _ _).hom ≫ X.obj ◁ d.adjoint η = (λ_ _).hom ≫ (ρ_ _).inv)
    (hpassC : ∀ T : C, η ▷ T ≫ DetectorPassage.cablePass X X T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η) :
    (natRangeDetectorRanges p hp hps hpc hpn gens hmem hpass hsymm).AmbientDuals id :=
  DetectorRanges.AmbientDuals.ofDagger (R := natRangeDetectorRanges p hp hps hpc hpn gens hmem hpass hsymm)
    (fun _ => natRangeCup p hp hps hpn η)
    (fun _ _ => natRangeCup_natural p hp hps hpc hpn η hη)
    (fun x => by
      rw [natRangeDetectorRanges_proj, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id])
    (fun _ => natRangeCup_zig p hp hps hpn η hmate zig)
    (fun _ => natRangeCup_zag p hp hps hpn η hmate zag)
    (fun _ T => natRangeCup_pass p hp hps hpc hpn η hpassC T)

/-- **The conjugates of the range detector** (Lemma 43.6): the central duals of its detector ranges. -/
def natRangeCentralDuals (hη : X.Natural η) (hmate : η ≫ p ▷ X.obj = η ≫ X.obj ◁ p)
    (zig : X.obj ◁ η ≫ (α_ _ _ _).inv ≫ d.adjoint η ▷ X.obj = (ρ_ _).hom ≫ (λ_ _).inv)
    (zag : η ▷ X.obj ≫ (α_ _ _ _).hom ≫ X.obj ◁ d.adjoint η = (λ_ _).hom ≫ (ρ_ _).inv)
    (hpassC : ∀ T : C, η ▷ T ≫ DetectorPassage.cablePass X X T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η) :
    CentralDuals (natRangeDetectorRanges p hp hps hpc hpn gens hmem hpass hsymm).tcRangeCentralLetters :=
  (natRangeAmbientDuals p hp hps hpc hpn gens hmem hpass hsymm hη hmate zig zag hpassC).centralDuals

end NatRange

/-! ### One-block states of the envelope -/

section Envelope

set_option backward.isDefEq.respectTransparency.types false

open SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors

local notation "E" => Mat_.embedding C

/-- `((E).obj Y).ι` has exactly one element. -/
local instance uniqueEmbEnv (Y : C) : Unique ((E).obj Y).ι := inferInstanceAs (Unique Unit)

/-- `(𝟙_ (Mat_ C)).ι` has exactly one element. -/
local instance uniqueUnitEnv : Unique (𝟙_ (Mat_ C)).ι := inferInstanceAs (Unique Unit)

/-- `(Y ⊗ Y').ι` has exactly one element. -/
local instance uniqueTensorEnv (Y Y' : Mat_ C) [Unique Y.ι] [Unique Y'.ι] : Unique (Y ⊗ Y').ι := by
  change Unique (Y.ι × Y'.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

/-- **A state of a product of two objects as a state of the envelope**, with one block. -/
def envState {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) : 𝟙_ (Mat_ C) ⟶ (E).obj A ⊗ (E).obj B :=
  route (X := 𝟙_ (Mat_ C)) (Y := (E).obj A ⊗ (E).obj B) (Equiv.ofUnique _ _) (fun _ => η)

/-- A costate of a product of two objects as a costate of the envelope, with one block. -/
def envCostate {A B : C} (ε : A ⊗ B ⟶ 𝟙_ C) : (E).obj A ⊗ (E).obj B ⟶ 𝟙_ (Mat_ C) :=
  route (X := (E).obj A ⊗ (E).obj B) (Y := 𝟙_ (Mat_ C)) (Equiv.ofUnique _ _) (fun _ => ε)

/-- The adjoint of an envelope state is the envelope costate of the adjoint. -/
theorem adjoint_envState {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) :
    (Envelope.monoidalDagger d).adjoint (envState η) = envCostate (d.adjoint η) := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  change d.adjoint (route (X := 𝟙_ (Mat_ C)) (Y := (E).obj A ⊗ (E).obj B) (Equiv.ofUnique _ _)
      (fun _ => η) PUnit.unit ((Equiv.ofUnique (𝟙_ (Mat_ C)).ι ((E).obj A ⊗ (E).obj B).ι) PUnit.unit)) =
    route (X := (E).obj A ⊗ (E).obj B) (Y := 𝟙_ (Mat_ C)) (Equiv.ofUnique _ _) (fun _ => d.adjoint η)
      (PUnit.unit, PUnit.unit)
      ((Equiv.ofUnique ((E).obj A ⊗ (E).obj B).ι (𝟙_ (Mat_ C)).ι) (PUnit.unit, PUnit.unit))
  rw [route_apply, route_apply]
  rfl

/-- A state satisfying the naturality equation for a detector satisfies it for the detector of the envelope. -/
theorem envState_natural (X : DetectorPassage d) {A B : C} {η : 𝟙_ C ⟶ A ⊗ B} (h : X.Natural η) :
    X.envelope.Natural (envState η) :=
  X.envelope_natural_route _ _ (fun _ => h)

/-- **An endomorphism that is its own mate under a state is its own mate under the state of the
envelope.** -/
theorem envState_mate {A : C} {η : 𝟙_ C ⟶ A ⊗ A} {p : A ⟶ A} (h : η ≫ p ▷ A = η ≫ A ◁ p) :
    envState η ≫ (E).map p ▷ (E).obj A = envState η ≫ (E).obj A ◁ (E).map p := by
  rw [embedding_map_route, whiskerRight_route, whiskerLeft_route]
  unfold envState
  rw [route_trans, route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟩
    rfl
  · rintro ⟨⟩
    apply heq_of_eq
    change η ≫ (p ⊗ₘ 𝟙 A) = η ≫ (𝟙 A ⊗ₘ p)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact h

/-- **The snake of a state and its adjoint, in the envelope**, from the snake in `C`. -/
theorem envState_zig {A : C} {η : 𝟙_ C ⟶ A ⊗ A}
    (hz : A ◁ η ≫ (α_ A A A).inv ≫ d.adjoint η ▷ A = (ρ_ A).hom ≫ (λ_ A).inv) :
    (E).obj A ◁ envState η ≫ (α_ _ _ _).inv ≫
        (Envelope.monoidalDagger d).adjoint (envState η) ▷ (E).obj A = (ρ_ _).hom ≫ (λ_ _).inv := by
  have hr : (ρ_ ((E).obj A)).hom = route (X := (E).obj A ⊗ 𝟙_ (Mat_ C)) (Y := (E).obj A)
      (Equiv.prodUnique ((E).obj A).ι Unit) (fun _ => (ρ_ A).hom) := rfl
  have hl : (λ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := 𝟙_ (Mat_ C) ⊗ (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.uniqueProd ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (λ_ A).inv) := rfl
  rw [adjoint_envState]
  unfold envState envCostate
  rw [hr, hl, whiskerLeft_route, whiskerRight_route, assoc_inv_route]
  simp only [route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (𝟙 A ⊗ₘ η) ≫ (α_ A A A).inv ≫ (d.adjoint η ⊗ₘ 𝟙 A) = (ρ_ A).hom ≫ (eqToHom rfl ≫ (λ_ A).inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

/-- The other snake of a state and its adjoint, in the envelope. -/
theorem envState_zag {A : C} {η : 𝟙_ C ⟶ A ⊗ A}
    (hz : η ▷ A ≫ (α_ A A A).hom ≫ A ◁ d.adjoint η = (λ_ A).hom ≫ (ρ_ A).inv) :
    envState η ▷ (E).obj A ≫ (α_ _ _ _).hom ≫
        (E).obj A ◁ (Envelope.monoidalDagger d).adjoint (envState η) = (λ_ _).hom ≫ (ρ_ _).inv := by
  have hl : (λ_ ((E).obj A)).hom = route (X := 𝟙_ (Mat_ C) ⊗ (E).obj A) (Y := (E).obj A)
      (Equiv.uniqueProd ((E).obj A).ι Unit) (fun _ => (λ_ A).hom) := rfl
  have hr : (ρ_ ((E).obj A)).inv = route (X := (E).obj A) (Y := (E).obj A ⊗ 𝟙_ (Mat_ C))
      (Equiv.prodUnique ((E).obj A).ι Unit).symm
      (fun j => eqToHom (congrArg ((E).obj A).X
        ((Equiv.prodUnique ((E).obj A).ι Unit).apply_symm_apply j).symm) ≫ (ρ_ A).inv) := rfl
  rw [adjoint_envState]
  unfold envState envCostate
  rw [hr, hl, whiskerLeft_route, whiskerRight_route, assoc_hom_route]
  simp only [route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change (η ⊗ₘ 𝟙 A) ≫ (α_ A A A).hom ≫ (𝟙 A ⊗ₘ d.adjoint η) = (λ_ A).hom ≫ (eqToHom rfl ≫ (ρ_ A).inv)
    rw [eqToHom_refl, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hz

/-- **A state passed literally by the cabled passage through every object of `C` is passed literally
through every object of the envelope.** -/
theorem envState_pass (X Y : DetectorPassage d) {η : 𝟙_ C ⟶ X.obj ⊗ Y.obj}
    (h : ∀ T : C, η ▷ T ≫ DetectorPassage.cablePass X Y T = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ η)
    (T : Mat_ C) :
    envState η ▷ T ≫ DetectorPassage.cablePass X.envelope Y.envelope T =
      (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ envState η := by
  have hl : (λ_ T).hom = route (X := 𝟙_ (Mat_ C) ⊗ T) (Y := T) (Equiv.uniqueProd T.ι Unit)
      (fun i => (λ_ (T.X i.2)).hom) := rfl
  have hr : (ρ_ T).inv = route (X := T) (Y := T ⊗ 𝟙_ (Mat_ C)) (Equiv.prodUnique T.ι Unit).symm
      (fun j => eqToHom (congrArg T.X ((Equiv.prodUnique T.ι Unit).apply_symm_apply j).symm) ≫
        (ρ_ (T.X ((Equiv.prodUnique T.ι Unit).symm j).1)).inv) := rfl
  unfold envState DetectorPassage.cablePass DetectorPassage.envelope DetectorPassage.envPassIso routeIso
  dsimp only
  rw [hl, hr, whiskerRight_route, whiskerLeft_route, whiskerLeft_route, whiskerRight_route,
    assoc_hom_route, assoc_inv_route, assoc_hom_route]
  simp only [route_trans]
  refine route_same' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, k⟩
    rfl
  · rintro ⟨⟨⟩, k⟩
    apply heq_of_eq
    have hk := h (T.X k)
    unfold DetectorPassage.cablePass at hk
    change (η ⊗ₘ 𝟙 (T.X k)) ≫ (α_ X.obj Y.obj (T.X k)).hom ≫ (𝟙 X.obj ⊗ₘ Y.pass (T.X k)) ≫
      (α_ X.obj (T.X k) Y.obj).inv ≫ (X.pass (T.X k) ⊗ₘ 𝟙 Y.obj) ≫ (α_ (T.X k) X.obj Y.obj).hom =
        (λ_ (T.X k)).hom ≫ (eqToHom rfl ≫ (ρ_ (T.X k)).inv) ≫ (𝟙 (T.X k) ⊗ₘ η)
    rw [eqToHom_refl, Category.id_comp]
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact hk

end Envelope

end SymPlGH.Decision.Spaces.Pair
