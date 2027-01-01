module

public import SymPlGH.Evaluation.Odd.Detectors.Realization
public import SymPlGH.Evaluation.Odd.Detectors.Bridge
public import SymPlGH.Evaluation.Odd.Detectors.DetectorAnchors
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningStructuralLabels
/-!
# The detectors pass the seed literally at the letter `W` (Section 15 and Lemma 15.16)

Section 15 and Lemma 15.16 (the states of the realized words pass literally). A state transparent for two passages is
transparent for their product passage (`transparent_tensorLeft`), and for the unit passage
(`transparent_ofUnit`); so the seed passes every power of a probe literally (`seed_transparent_power`).
A state of a letter transparent for the letter passage of a detector word is natural for its detector
(`natural_letter_of_transparent`): the seed is a letter state of `W` passed literally by the detectors of
the powers of the probes (`natural_seed_power`), the letter `W` of the inputs `natural_ls` and the flips.
At the letter `Wᵛ` the state is the dual seed `(1 ⊗ v^*) cup` (`dualSeed`), transparent for the genuine
mate of a passage through `W` that passes the seed (`dualSeed_transparent`, from `CupPasses`), hence passed
literally by the same detectors (`natural_dualSeed_power`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- A state transparent for two passages is transparent for their product. -/
theorem transparent_tensorLeft {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) (v : 𝟙_ C ⟶ Z)
    (hp : p.Transparent v) (hq : q.Transparent v) : (Passage.tensorLeft p q).Transparent v := by
  unfold Passage.Transparent at *
  simp only [Passage.tensorLeft]
  calc (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ v ≫ (α_ A B Z).hom ≫ A ◁ q.map ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫
        (α_ Z A B).hom
      = A ◁ ((ρ_ B).inv ≫ B ◁ v ≫ q.map) ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫ (α_ Z A B).hom := by monoidal
    _ = A ◁ ((λ_ B).inv ≫ v ▷ B) ≫ (α_ A Z B).inv ≫ p.map ▷ B ≫ (α_ Z A B).hom := by rw [hq]
    _ = ((ρ_ A).inv ≫ A ◁ v ≫ p.map) ▷ B ≫ (α_ Z A B).hom := by monoidal
    _ = ((λ_ A).inv ≫ v ▷ A) ▷ B ≫ (α_ Z A B).hom := by rw [hp]
    _ = (λ_ (A ⊗ B)).inv ≫ v ▷ (A ⊗ B) := by monoidal

/-- Every state is transparent for the passage of the unit. -/
theorem transparent_ofUnit {Z : C} (v : 𝟙_ C ⟶ Z) : (Passage.ofUnit (d := d) Z).Transparent v := by
  unfold Passage.Transparent
  simp only [Passage.ofUnit]
  rw [leftUnitor_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc, rightUnitor_inv_naturality,
    unitors_inv_equal]

variable {D : ChainData d act} (B : ChainBridge D)

/-! ### The letter `Wᵛ`: the dual seed -/

/-- The dual seed `(1 ⊗ v^*) cup : 1 → Wᵛ`. -/
def dualSeed (D : ChainData d act) : 𝟙_ C ⟶ D.Wd := D.cup ≫ (D.Wd ◁ d.adjoint D.seed) ≫ (ρ_ D.Wd).hom

/-- The adjoint seed passes a passage with transparent seed. -/
theorem seedAdj_pass {P : C} {W : C} (r : Passage d P W) (v : 𝟙_ C ⟶ W) (hv : r.Transparent v) :
    (P ◁ d.adjoint v) ≫ (ρ_ P).hom = r.map ≫ (d.adjoint v ▷ P) ≫ (λ_ P).hom := by
  unfold Passage.Transparent at hv
  have h := congrArg d.adjoint hv
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_rightUnitor_inv,
    adjoint_leftUnitor_inv, Category.assoc] at h
  have hr : r.map ≫ d.adjoint r.map = 𝟙 _ := r.unitary_left
  calc (P ◁ d.adjoint v) ≫ (ρ_ P).hom = (r.map ≫ d.adjoint r.map) ≫ (P ◁ d.adjoint v) ≫ (ρ_ P).hom := by
        rw [hr, Category.id_comp]
    _ = r.map ≫ (d.adjoint v ▷ P) ≫ (λ_ P).hom := by rw [Category.assoc, h]

/-- **The dual seed is transparent for the passage through `Wᵛ`** (the genuine mate of the passage
through `W`, which passes the seed). -/
theorem dualSeed_transparent {P : C} (r : Passage d P D.W) (rd : Passage d P D.Wd)
    (hv : r.Transparent D.seed) (hcup : CupPasses D.cup r rd) : rd.Transparent (dualSeed D) := by
  unfold Passage.Transparent CupPasses at *
  have hs := seedAdj_pass r D.seed hv
  have key : P ◁ (D.Wd ◁ d.adjoint D.seed) ≫ P ◁ (ρ_ D.Wd).hom ≫ rd.map =
      (α_ P D.Wd D.W).inv ≫ rd.map ▷ D.W ≫ (α_ D.Wd P D.W).hom ≫ D.Wd ◁ (P ◁ d.adjoint D.seed) ≫
        D.Wd ◁ (ρ_ P).hom := by
    have ex := whisker_exchange rd.map (d.adjoint D.seed)
    calc P ◁ (D.Wd ◁ d.adjoint D.seed) ≫ P ◁ (ρ_ D.Wd).hom ≫ rd.map
        = (α_ P D.Wd D.W).inv ≫ ((P ⊗ D.Wd) ◁ d.adjoint D.seed ≫ rd.map ▷ 𝟙_ C) ≫
            (ρ_ (D.Wd ⊗ P)).hom := by monoidal
      _ = (α_ P D.Wd D.W).inv ≫ (rd.map ▷ D.W ≫ (D.Wd ⊗ P) ◁ d.adjoint D.seed) ≫
            (ρ_ (D.Wd ⊗ P)).hom := by rw [ex]
      _ = _ := by monoidal
  unfold dualSeed
  calc (ρ_ P).inv ≫ P ◁ (D.cup ≫ D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom) ≫ rd.map
      = ((ρ_ P).inv ≫ P ◁ D.cup ≫ (α_ P D.Wd D.W).inv ≫ rd.map ▷ D.W ≫ (α_ D.Wd P D.W).hom) ≫
          D.Wd ◁ ((P ◁ d.adjoint D.seed) ≫ (ρ_ P).hom) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [key]
    _ = ((ρ_ P).inv ≫ P ◁ D.cup ≫ (α_ P D.Wd D.W).inv ≫ rd.map ▷ D.W ≫ (α_ D.Wd P D.W).hom ≫
          D.Wd ◁ r.map ≫ (α_ D.Wd D.W P).inv) ≫ (α_ D.Wd D.W P).hom ≫
          D.Wd ◁ ((d.adjoint D.seed ▷ P) ≫ (λ_ P).hom) := by
        rw [hs]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    _ = ((λ_ P).inv ≫ D.cup ▷ P) ≫ (α_ D.Wd D.W P).hom ≫ D.Wd ◁ ((d.adjoint D.seed ▷ P) ≫ (λ_ P).hom) := by
        rw [hcup]
    _ = (λ_ P).inv ≫ (D.cup ≫ D.Wd ◁ d.adjoint D.seed ≫ (ρ_ D.Wd).hom) ▷ P := by
        monoidal

/-! ### The letters `P`, `Q`: the units of the probes -/

/-- A state whose inclusion is transparent for a passage is transparent for its compression to the
supported range. -/
theorem transparent_restrictCarrier {X T L : C} (r : Passage d X T) (u : L ⟶ T)
    (iso : u ≫ d.adjoint u = 𝟙 L)
    (rule : (X ◁ (d.adjoint u ≫ u)) ≫ r.map = r.map ≫ ((d.adjoint u ≫ u) ▷ X)) (v : 𝟙_ C ⟶ L)
    (h : r.Transparent (v ≫ u)) : (r.restrictCarrier u iso rule).Transparent v := by
  unfold Passage.Transparent at *
  simp only [Passage.restrictCarrier]
  calc (ρ_ X).inv ≫ X ◁ v ≫ X ◁ u ≫ r.map ≫ d.adjoint u ▷ X
      = ((ρ_ X).inv ≫ X ◁ (v ≫ u) ≫ r.map) ≫ d.adjoint u ▷ X := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (λ_ X).inv ≫ (v ≫ u ≫ d.adjoint u) ▷ X := by
        rw [h]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (λ_ X).inv ≫ v ▷ X := by rw [iso, Category.comp_id]

/-- **The units of the realized probes pass the crossings literally**, given that every chain passes
the realized unit literally (Section 15). -/
theorem unit_transparent_crossing
    (hut : ∀ a b, (D.sideWordPassage a (B.real b).word).Transparent ((D.side b).probe.unit ≫ (B.real b).incl))
    (a b : Bool) : (B.crossing a b).Transparent (D.side b).probe.unit :=
  transparent_restrictCarrier _ _ _ _ _ (hut a b)

/-! ### The letter states and their left inverses -/

/-- The adjoint seed is the dual seed bent by the cap. -/
theorem seedAdj_eq_dualSeed (D : ChainData d act) :
    d.adjoint D.seed = (ρ_ D.W).inv ≫ D.W ◁ dualSeed D ≫ D.cap := by
  calc d.adjoint D.seed
      = ((ρ_ D.W).inv ≫ (D.W ◁ D.cup) ≫ (α_ D.W D.Wd D.W).inv ≫ (D.cap ▷ D.W) ≫ (λ_ D.W).hom) ≫
          d.adjoint D.seed := by rw [D.snake_W, Category.id_comp]
    _ = (ρ_ D.W).inv ≫ (D.W ◁ D.cup) ≫ (α_ D.W D.Wd D.W).inv ≫ (D.cap ▷ D.W ≫ 𝟙_ C ◁ d.adjoint D.seed) ≫
          (λ_ (𝟙_ C)).hom := by
        simp only [Category.assoc, leftUnitor_naturality]
    _ = (ρ_ D.W).inv ≫ (D.W ◁ D.cup) ≫ (α_ D.W D.Wd D.W).inv ≫
          ((D.W ⊗ D.Wd) ◁ d.adjoint D.seed ≫ D.cap ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange]
    _ = (ρ_ D.W).inv ≫ D.W ◁ dualSeed D ≫ D.cap := by
        unfold dualSeed
        monoidal

end SymPlGH.Evaluation.Odd.Detectors
