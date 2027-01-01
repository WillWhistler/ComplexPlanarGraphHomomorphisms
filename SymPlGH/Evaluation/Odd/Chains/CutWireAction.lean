module

public import SymPlGH.Evaluation.Odd.Chains.CutAction
public import SymPlGH.Evaluation.Odd.Chains.CutWire

/-!
# The right action of `N` on the cut wire `M = pW` (Lemma 15.16)

See Lemma 15.16 (`M := pW` is an invertible `A`-`N` bimodule, and `r` is the right
action of `N` on `M`).

* `unitLeft_comm_right`: the left action of an endomorphism of the unit commutes with every map
  `W ⊗ N → W` (it is natural, and on `W ⊗ N` it acts on the first factor);
* `cutWireAct`: the right action of `N` on `W` cut to `M = pW` by the isometry `cutι`; it is
  associative, unital and a dagger action whenever the action on `W` is (`cutWireAct_assoc`,
  `cutWireAct_unit`, `cutWireAct_dagger`): the commutation with the range projection `p` is automatic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The left action of an endomorphism of the unit commutes with every right action.** -/
theorem unitLeft_comm_right (z : 𝟙_ C ⟶ 𝟙_ C) {W N : C} (rW : W ⊗ N ⟶ W) :
    (unitLeft z W ▷ N) ≫ rW = rW ≫ unitLeft z W := by
  have e : unitLeft z W ▷ N = unitLeft z (W ⊗ N) := by unfold unitLeft; monoidal
  rw [e, unitLeft_natural]

end General

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (z : K) (hz : ∀ a, z * a = a * z) (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)
  {N : FrobeniusAlgebra (bimMonoidalDagger (F := F))} (rW : W ⊗ N.obj ⟶ W)

/-- **The right action of `N` on the cut wire** `M = zW`. -/
abbrev cutWireAct : cutObj z hz W hidem hstar ⊗ N.obj ⟶ cutObj z hz W hidem hstar :=
  cutAct (d := bimMonoidalDagger) (cutι z hz W hidem hstar) rW

variable {z hz W hidem hstar rW}

/-- The right action of `N` on the wire commutes with the cut projection. -/
theorem cutWireAct_comm :
    ((adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar) ▷ N.obj) ≫ rW =
      rW ≫ (adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar) := by
  rw [cutι_range]
  exact unitLeft_comm_right _ rW

/-- The right action of `N` on the cut wire is associative. -/
theorem cutWireAct_assoc (ra : (W ◁ N.mul) ≫ rW = (α_ W N.obj N.obj).inv ≫ (rW ▷ N.obj) ≫ rW) :
    (cutObj z hz W hidem hstar ◁ N.mul) ≫ cutWireAct z hz W hidem hstar rW =
      (α_ _ N.obj N.obj).inv ≫ (cutWireAct z hz W hidem hstar rW ▷ N.obj) ≫
        cutWireAct z hz W hidem hstar rW :=
  cutAct_assoc (cutι_iso z hz W hidem hstar) cutWireAct_comm ra

/-- The right action of `N` on the cut wire is unital. -/
theorem cutWireAct_unit (ru : (ρ_ W).inv ≫ (W ◁ N.unit) ≫ rW = 𝟙 W) :
    (ρ_ _).inv ≫ (cutObj z hz W hidem hstar ◁ N.unit) ≫ cutWireAct z hz W hidem hstar rW = 𝟙 _ :=
  cutAct_unit (cutι_iso z hz W hidem hstar) ru

/-- The right action of `N` on the cut wire satisfies the dagger condition. -/
theorem cutWireAct_dagger (rd : ActDagger (d := bimMonoidalDagger) W rW) :
    ActDagger (d := bimMonoidalDagger) (cutObj z hz W hidem hstar) (cutWireAct z hz W hidem hstar rW) :=
  cutAct_dagger rd

end BimCat

end SymPlGH.Evaluation.Odd.Chains
