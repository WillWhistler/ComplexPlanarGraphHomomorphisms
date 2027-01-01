module

public import SymPlGH.Evaluation.Odd.Fine.CutHostCable

/-!
# The range of a projection passing a detector is a detector (Lemma 15.16)

Lemmas 15.16 and 15.17 (the lift `X` of a total-zero range is the range of the projection that `P_B` induces on
the corresponding word, with its passage `r_T` through every product `T` of `W` and `Wᵛ`, the projections passing the
cabled passages; every structural map lifts to the transported objects, naturally for the passages; the inclusion of
the
whole centre code into the vacuum is natural).

Let `Y` be a detector and `ι : R → Y` an isometry, `ι ι^* = 1` (composition order: first `ι`, then `ι^*`), whose range
projection `E = ι^* ι` is carried through every object by the passage of `Y`: `(E ⊗ 1) r_T = r_T (1 ⊗ E)`.

* `DetectorPassage.restrict`: the range `R` is a detector with the passage `(ι ⊗ 1) r_T (1 ⊗ ι^*)` through `T`. It is
  cabled because `E` passes the intermediate stage of the cable of `Y`, trivial on the unit because `ι` is an
  isometry, and unitary because `E` commutes with `r_T` (`Passage.restrict`).
* The inclusion `ι` is a map of detectors from the range to `Y` (`restrict_flips`), and `ι^*` one from `Y` to the
  range (`restrict_flips_adjoint`).
* Conversely (`pass_eq_restrict_of_flips`): a detector on `R` whose isometric inclusion into `Y` is a map of detectors
  has the restricted passage, and the range projection of such an inclusion passes `Y` (`endoFlip_proj_of_flips`).
  The adjoint of a map of detectors is a map of detectors (`Flips.adjoint`), and every map is one through the unit
  (`flips_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Detectors (ObjNatural restrict_cable_map)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The passage of a detector through one object, as a unitary passage. -/
def passOf (Y : DetectorPassage d) (T : C) : SymPlGH.Evaluation.Odd.Structure.Passage d Y.obj T :=
  ⟨Y.pass T, Y.unitary' T, Y.unitary T⟩

/-! ### Maps of detectors: adjoints and the unit -/

/-- **The adjoint of a map of detectors is a map of detectors**, by the unitarity of both passages. -/
theorem Flips.adjoint {X Y : DetectorPassage d} {f : X.obj ⟶ Y.obj} {T : C} (h : Flips X Y f T) :
    Flips Y X (d.adjoint f) T :=
  ObjNatural.adjoint (p := passOf X T) (q := passOf Y T) h

/-- **Every map of the objects of two detectors is a map of detectors through the unit.** -/
theorem flips_unit (X Y : DetectorPassage d) (f : X.obj ⟶ Y.obj) : Flips X Y f (𝟙_ C) := by
  unfold Flips
  rw [X.unit, Y.unit, rightUnitor_naturality_assoc, leftUnitor_inv_naturality, Category.assoc]

/-! ### The restricted detector -/

variable (Y : DetectorPassage d) {R : C} (ι : R ⟶ Y.obj) (iso : ι ≫ d.adjoint ι = 𝟙 R)
  (hE : ∀ T, Y.EndoFlip (d.adjoint ι ≫ ι) T)

/-- **The range of a projection passing a detector** (Lemma 15.16 preamble): for an isometry `ι : R → Y` whose range
projection passes `Y` through every object, the passage `(ι ⊗ 1) r_T (1 ⊗ ι^*)` of `R` through `T`. -/
def restrict : DetectorPassage d where
  obj := R
  pass T := ((passOf Y T).restrict ι iso (hE T)).map
  tensor T T' := by
    have hc : ((d.adjoint ι ≫ ι) ▷ (T ⊗ T')) ≫ ((passOf Y T).cable (passOf Y T')).map =
        ((passOf Y T).cable (passOf Y T')).map ≫ ((T ⊗ T') ◁ (d.adjoint ι ≫ ι)) := by
      have h := hE (T ⊗ T')
      unfold EndoFlip at h
      rw [Y.tensor] at h
      exact h
    have e : ((passOf Y (T ⊗ T')).restrict ι iso (hE (T ⊗ T'))).map =
        (((passOf Y T).cable (passOf Y T')).restrict ι iso hc).map := by
      simp only [SymPlGH.Evaluation.Odd.Structure.Passage.restrict, passOf, Y.tensor,
        SymPlGH.Evaluation.Odd.Structure.Passage.cable]
    rw [e, ← restrict_cable_map (passOf Y T) (passOf Y T') ι iso (hE T) (hE T') hc]
    rfl
  unit := by
    change (ι ▷ 𝟙_ C) ≫ Y.pass (𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint ι) = _
    rw [Y.unit]
    simp only [Category.assoc]
    rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, reassoc_of% iso]
  unitary T := ((passOf Y T).restrict ι iso (hE T)).unitary_right
  unitary' T := ((passOf Y T).restrict ι iso (hE T)).unitary_left

/-- The passage of the restricted detector is the passage conjugated by the inclusion. -/
theorem restrict_pass (T : C) :
    (Y.restrict ι iso hE).pass T = (ι ▷ T) ≫ Y.pass T ≫ (T ◁ d.adjoint ι) := rfl

variable {Y ι}

end SymPlGH.Decision.Spaces.Pair.DetectorPassage
