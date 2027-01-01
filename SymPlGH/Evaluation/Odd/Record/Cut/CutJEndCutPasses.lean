module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutGram
public import SymPlGH.Decision.Spaces.Pair.RangeDetector

/-!
# The passages of the end cut from literally passing block units (Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

* `Flips.insertPointRight`: a literally passing point inserted on the right before a map of the cable gives a map of
  detectors (the mirror of `Flips.insertPoint`);
* `Flips.add`, `Flips.sum`: maps of detectors are closed under finite sums;
* `CutVacuumCentre.EndCutPasses.of_units`: **the end cut passes the crossings when every block unit is natural for
  both strands and passes the host literally**, as the copied positions of `Z` do on copies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A literally passing point inserted on the right before a map of the cable gives a map of detectors.** -/
theorem Flips.insertPointRight {X Y Z : DetectorPassage d} {e : 𝟙_ C ⟶ Y.obj} {f : X.obj ⊗ Y.obj ⟶ Z.obj}
    {T : C} (he : Y.UnitFlip e T) (hf : Flips (DetectorPassage.cable X Y) Z f T) :
    Flips X Z ((ρ_ X.obj).inv ≫ (X.obj ◁ e) ≫ f) T := by
  unfold Flips at *
  unfold DetectorPassage.UnitFlip at he
  have hy : (e ▷ T) ≫ Y.pass T = (λ_ T).hom ≫ (ρ_ T).inv ≫ (T ◁ e) := by
    rw [← he, Iso.hom_inv_id_assoc]
  have hf' : (f ▷ T) ≫ Z.pass T = cablePass X Y T ≫ (T ◁ f) := hf
  calc (((ρ_ X.obj).inv ≫ (X.obj ◁ e) ≫ f) ▷ T) ≫ Z.pass T
      = ((ρ_ X.obj).inv ▷ T) ≫ ((X.obj ◁ e) ▷ T) ≫ cablePass X Y T ≫ (T ◁ f) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hf']
    _ = ((ρ_ X.obj).inv ▷ T) ≫ (α_ X.obj (𝟙_ C) T).hom ≫ (X.obj ◁ ((e ▷ T) ≫ Y.pass T)) ≫
          (α_ X.obj T Y.obj).inv ≫ (X.pass T ▷ Y.obj) ≫ (α_ T X.obj Y.obj).hom ≫ (T ◁ f) := by
        unfold cablePass
        simp only [Category.assoc]
        rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = X.pass T ≫ (T ◁ ((ρ_ X.obj).inv ≫ (X.obj ◁ e) ≫ f)) := by
        rw [hy]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        monoidal

theorem Flips.zero (X Y : DetectorPassage d) (T : C) : Flips X Y 0 T := by
  unfold Flips
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
    Limits.comp_zero]

theorem Flips.add {X Y : DetectorPassage d} {f g : X.obj ⟶ Y.obj} {T : C} (hf : Flips X Y f T)
    (hg : Flips X Y g T) : Flips X Y (f + g) T := by
  unfold Flips at *
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf, hg, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.comp_add]

theorem Flips.sum {X Y : DetectorPassage d} {ι : Type*} (s : Finset ι) {f : ι → (X.obj ⟶ Y.obj)} {T : C}
    (hf : ∀ i, Flips X Y (f i) T) : Flips X Y (∑ i ∈ s, f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Flips.zero X Y T
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces.Pair.DetectorPassage (natural_comp natural_whiskerRight natural_whiskerLeft
  natural_leftUnitor_inv natural_rightUnitor_inv natural_smul natural_sum)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

namespace CutVacuumCentre

variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {ι : Type} [Fintype ι] {p : ι → (𝟙_ C ⟶ K.hostObj)}

/-- **The end cut passes the crossings when every block unit passes them**: natural for both strands and passed
literally by the host in the passing slot (Lemma 15.17). -/
theorem EndCutPasses.of_units (hn : ∀ i (q : Bool), (Cr.Xs q).Natural (p i))
    (hf : ∀ i, Cr.hostDetector.UnitFlip (p i) K.hostObj) : W.EndCutPasses p where
  natural q := by
    unfold endCut
    refine natural_sum _ fun i _ => natural_comp (natural_smul _ ?_) (natural_smul _ ?_)
    · exact natural_comp (natural_leftUnitor_inv _) (natural_comp (natural_whiskerRight (hn i q) _)
        (Cr.strand_natural_hostMul q))
    · exact natural_comp (natural_rightUnitor_inv _) (natural_comp (natural_whiskerLeft _ (hn i q))
        (Cr.strand_natural_hostMul q))
  flips := by
    have hM : DetectorPassage.Flips (DetectorPassage.cable Cr.hostDetector Cr.hostDetector) Cr.hostDetector
        K.hostMul K.hostObj := Cr.hostMul_mulFlip K.hostObj
    have hL : ∀ i, DetectorPassage.Flips Cr.hostDetector Cr.hostDetector
        ((W.k : ℂ) • stateLMul K.hostMul (p i)) K.hostObj := fun i =>
      DetectorPassage.Flips.smul _ (DetectorPassage.Flips.insertPoint (hf i) hM)
    have hR : ∀ i, DetectorPassage.Flips Cr.hostDetector Cr.hostDetector
        ((W.k : ℂ) • stateRMul K.hostMul (p i)) K.hostObj := fun i =>
      DetectorPassage.Flips.smul _ (DetectorPassage.Flips.insertPointRight (hf i) hM)
    unfold endCut
    exact DetectorPassage.Flips.sum _ fun i => (hL i).comp (hR i)

end CutVacuumCentre

end SymPlGH.Evaluation.Odd.Fine
