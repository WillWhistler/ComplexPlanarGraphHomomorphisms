module

public import SymPlGH.Evaluation.Odd.Chains.HostFixed
public import SymPlGH.Evaluation.Odd.Chains.HostInverse
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.MoritaWire

/-!
# States passed literally by a passage (in the proof of Lemma 15.16)

See Lemma 15.16 and its proof (the S-host fixes the seed line of the corner: `c_p` fixes `u_s`, and
this determines the host through its two generating subalgebras and fixes the seed line of `w`). The
S-host fixes a state of `E = M Mᵛ` when the passage of the host passes its
image in the host literally (`ShoreHost.probe_fixesState`). These are the rules by which such a
passing is assembled:

* `PassesState.smul`: a multiple of a passed state is passed;
* `Passage.passesState_reverse`: a state of `B` passed from the other side by a passage `Γ` of `X`
  through `B` is passed by the reverse passage `Γ^*` of `B` through `X`;
* `PassesState.unitLeft`, `PassesState.unitRight`: a passed state stays passed after the left or the
  right action of an endomorphism `p` of the unit that acts equally on both sides of the passed object.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A multiple of a passed state is passed.** -/
theorem PassesState.smul {Z D : C} {c : Passage d Z D} {t : 𝟙_ C ⟶ Z} (h : PassesState c t)
    (a : ℂ) : PassesState c (a • t) := by
  unfold PassesState at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- **A state passed from the other side is passed by the reverse passage.** -/
theorem Passage.passesState_reverse {X B : C} (Γ : Passage d X B) {t : 𝟙_ C ⟶ B}
    (h : (ρ_ X).inv ≫ (X ◁ t) ≫ Γ.map = (λ_ X).inv ≫ (t ▷ X)) :
    PassesState (Passage.reverse Γ) t := by
  unfold PassesState
  change (λ_ X).inv ≫ (t ▷ X) ≫ d.adjoint Γ.map = (ρ_ X).inv ≫ (X ◁ t)
  rw [← reassoc_of% h, Γ.unitary_left, Category.comp_id]

/-- **A passed state stays passed after the left action of a unit endomorphism** acting equally on
both sides of the passed object. -/
theorem PassesState.unitLeft {Z D : C} {c : Passage d Z D} {t : 𝟙_ C ⟶ Z} (h : PassesState c t)
    (p : 𝟙_ C ⟶ 𝟙_ C) (hpD : UnitCommutes p D) : PassesState c (t ≫ Chains.unitLeft p Z) := by
  unfold PassesState at *
  have e1 : Chains.unitLeft p Z ▷ D = Chains.unitLeft p (Z ⊗ D) := unitLeft_whiskerRight p Z D
  have e2 : Chains.unitLeft p (D ⊗ Z) = D ◁ Chains.unitLeft p Z := by
    rw [← unitLeft_whiskerRight, unitLeft_eq_unitRight hpD, whiskerLeft_unitLeft]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, e1, unitLeft_natural, reassoc_of% h, e2,
    ← MonoidalCategory.whiskerLeft_comp]

/-- **A passed state stays passed after the right action of a unit endomorphism** acting equally on
both sides of the passed object. -/
theorem PassesState.unitRight {Z D : C} {c : Passage d Z D} {t : 𝟙_ C ⟶ Z} (h : PassesState c t)
    (p : 𝟙_ C ⟶ 𝟙_ C) (hpD : UnitCommutes p D) : PassesState c (t ≫ Chains.unitRight p Z) := by
  unfold PassesState at *
  have e1 : Chains.unitRight p Z ▷ D = Chains.unitRight p (Z ⊗ D) := by
    rw [← whiskerLeft_unitLeft, unitLeft_eq_unitRight hpD, MoritaWire.unitRight_tensor]
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, e1, unitRight_natural, reassoc_of% h,
    MoritaWire.unitRight_tensor, ← MonoidalCategory.whiskerLeft_comp]

/-- **A passed state stays passed after a scalar and the two cuts by a unit endomorphism** acting
equally on both sides of the passed object. -/
theorem PassesState.cut {Z D : C} {c : Passage d Z D} {t : 𝟙_ C ⟶ Z} (h : PassesState c t)
    (p : 𝟙_ C ⟶ 𝟙_ C) (hpD : UnitCommutes p D) (a : ℂ) :
    PassesState c (a • (t ≫ Chains.unitLeft p Z ≫ Chains.unitRight p Z)) := by
  have h2 := (h.unitLeft p hpD).unitRight p hpD
  rw [Category.assoc] at h2
  exact h2.smul a

end SymPlGH.Evaluation.Odd.Chains
