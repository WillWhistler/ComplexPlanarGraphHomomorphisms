module

public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCupCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization of a descended probe lies in the cut of its wires (Lemma 15.16 and Section 15)

Lemma 15.16 (the probe is realized in `(Wᵛ W)(Wᵛ W)` with the cut wire carried into `W`),
Section 15 (the probe is the two-sided cut `C = e F_A(V) F_A(V)ᵛ e`).

* `ShorePackages.realize_cutRange`: the realization `(Mᵛ M)(Mᵛ M) → (Yᵛ Y)(Yᵛ Y)` through an isometry `j : M → Y`
  is fixed by the range projection `jᴴ j` on both letters `Y`;
* `ChainData.pairWords_cutPair`: the reading of `(Wᵛ W)(Wᵛ W)` as the word `Wᵛ W Wᵛ W` carries the cut of the letters
  `W` on both factors to the cut `cutPair` of the word.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace ShorePackages

variable {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)
  {B : BimCat F} (ζ : S.H.cA.obj ⊗ B ⟶ S.H.Z.obj) (uB : 𝟙_ (BimCat F) ⟶ B) {Y : BimCat F} (j : S.A.M ⟶ Y)

/-- The carried wires are fixed by the range projection of `j` on both letters `Y`. -/
theorem carry_cutRange (hj : j ≫ adj j = 𝟙 _) :
    S.carry j ≫ ((dualObj Y ◁ (adj j ≫ j)) ⊗ₘ (dualObj Y ◁ (adj j ≫ j))) = S.carry j := by
  have hjj : j ≫ adj j ≫ j = j := by rw [← Category.assoc, hj, Category.id_comp]
  unfold carry
  rw [MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hjj]

/-- **The realization of the descended probe is fixed by the range projection of the carried cut wire** on both
letters `Y` (Section 15). -/
theorem realize_cutRange (hj : j ≫ adj j = 𝟙 _) :
    S.realize ζ uB j ≫ ((dualObj Y ◁ (adj j ≫ j)) ⊗ₘ (dualObj Y ◁ (adj j ≫ j))) = S.realize ζ uB j := by
  unfold realize
  simp only [Category.assoc]
  rw [S.carry_cutRange j hj]

end ShorePackages

end BimCat

namespace ChainData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The reading of `(Wᵛ W)(Wᵛ W)` as `Wᵛ W Wᵛ W` carries the cuts of the letters `W` to `cutPair`.** -/
theorem pairWords_cutPair (b : 𝟙_ C ⟶ 𝟙_ C) :
    ((D.Wd ◁ unitLeft b D.W) ⊗ₘ (D.Wd ◁ unitLeft b D.W)) ≫ D.pairWords = D.pairWords ≫ D.cutPair b := by
  have hr : (D.Wd ◁ unitLeft b D.W) ≫ (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) =
      (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) ≫ D.cutW b := by
    unfold cutW
    show D.Wd ◁ unitLeft b D.W ≫ D.Wd ◁ (ρ_ D.W).inv = D.Wd ◁ (ρ_ D.W).inv ≫ D.Wd ◁ unitLeft b (D.W ⊗ 𝟙_ C)
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, unitLeft_natural b (ρ_ D.W).inv]
  have mid := conj_tensor_mid (D.appendIso [true, false] [true, false])
    (D.Wd ◁ (ρ_ D.W).inv : D.Wd ⊗ D.W ⟶ D.wordObj [true, false]) _ _ hr
  unfold pairWords cutPair
  exact mid

/-- **A realized probe whose inclusion factors through `(Wᵛ W)(Wᵛ W)` by a map fixed by the cuts of its letters `W`
lies in the cut of its word** (Section 15). -/
theorem UnitRealization.incl_cutPair {s : D.ProbeSide} (U : D.UnitRealization s)
    (r : s.probe.obj ⟶ (D.Wd ⊗ D.W) ⊗ (D.Wd ⊗ D.W)) (hincl : U.incl = r ≫ D.pairWords)
    (hr : r ≫ ((D.Wd ◁ unitLeft U.pos D.W) ⊗ₘ (D.Wd ◁ unitLeft U.pos D.W)) = r) :
    U.incl ≫ D.cutPair U.pos = U.incl := by
  rw [hincl, Category.assoc, ← D.pairWords_cutPair, ← Category.assoc, hr]

end ChainData

end SymPlGH.Evaluation.Odd.Chains
