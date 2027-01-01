module

public import SymPlGH.Evaluation.Odd.Chains.PairChainPasses
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra2
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers

/-!
# The unit, the cup and the product of the probe read on the descended maps of two letters (Lemma 15.16)

See Lemma 15.16 and its proof (in the representative of the descended probe `P_B` induces a projection by
acting on the probe in the middle, and its `p`-part is `pF(P_B B)` in the seed gauge; `P` carries the special
dagger Frobenius structure transported from `D`; the contraction rule).

At a descended probe `X` with `d d^* = 1`, the Morita factor `χ : D M → M P` relates maps of words in `D` to maps of
words in `P` (`MoritaDict.Rel`): the product and unit of `D` to those of `P`, and a map `g` of the two letters passing
the S-host to its descent `G = descend₂ (g ⊗ 1_M)`. The corresponding map is unique, so identities among the
structure maps of `D` and maps of two letters descend:

* `rel_pair`: `g` corresponds to `G`; `rel_cupD`: the Frobenius cup `η m^*` of `D` to that of `P`;
  `MoritaDict.Rel.nestCup`, `rel_nestCup`: the nested cups of two letters (`Detectors.nestCup`, the outer letters paired,
  then the inner ones);
* `descend₂_unit`: if `g` fixes the tensor of the units of `D`, `G` fixes that of `P`;
* `descend₂_cup`: if `g` and `g'` are mates under the nested cup of `D D`, `G` and `G'` are mates under that of `P P`;
* `descend₂_product`: if `(1 ⊗ m^*)(g ⊗ 1)(1 ⊗ m) = g'` on `D D`, the same holds for `G`, `G'` and the product of `P`;
* `descend₂_actual` (the contraction rule), `descend₂_zero`, `descend₂_smul`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure MoritaDict

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace MoritaDict

variable {M : C}

/-- **Nested cups correspond** when the cups do (`Detectors.nestCup`: the outer letters paired by the first cup, the
inner ones by the second). -/
theorem Rel.nestCup {Y X : C} {u : Y ⊗ M ⟶ M ⊗ X} {κ₁ κ₂ : 𝟙_ C ⟶ Y ⊗ Y} {κ₁' κ₂' : 𝟙_ C ⟶ X ⊗ X}
    (h₁ : Rel (unitDict M) (tens u u) κ₁ κ₁') (h₂ : Rel (unitDict M) (tens u u) κ₂ κ₂') :
    Rel (unitDict M) (tens (tens u u) (tens u u)) (Detectors.nestCup κ₁ κ₂) (Detectors.nestCup κ₁' κ₂') := by
  unfold Detectors.nestCup
  exact h₁.comp ((((Rel.leftUnitor_inv u).comp (h₂.whiskerRight u)).whiskerLeft u).comp
    (((Rel.assoc u u u).whiskerLeft u).comp (Rel.assoc_inv u u (tens u u))))

end MoritaDict

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The Frobenius cup `η m^*` of the probe `D`. -/
def cupD : 𝟙_ C ⟶ X.DF.obj ⊗ X.DF.obj := X.DF.unit ≫ d.adjoint X.DF.mul

/-- The Frobenius cup `η m^*` of the descended probe `P`. -/
def cupP : 𝟙_ C ⟶ X.P ⊗ X.P := X.unitP ≫ d.adjoint X.mulP

/-- **A map of the two letters passing the S-host corresponds to its descent** across the cable of `χ`. -/
theorem rel_pair (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    Rel (tens X.chiL X.chiL) (tens X.chiL X.chiL) g (X.descend₂ (X.letters₂ g)) :=
  X.passCable_descend₂ he hg

/-- **The cup of `D` corresponds to the cup of `P`** (Lemma 15.16, the transported Frobenius structure). -/
theorem rel_cupD (he : A.EvNorm) : Rel (unitDict A.M) (tens X.chiL X.chiL) X.cupD X.cupP :=
  (X.rel_unit he).comp ((X.rel_mul he).adjoint (tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary)
    X.chiL_dictUnitary)

/-- For a normalized evaluation, the nested cup of the probe is related to the nested cup of the
    descended probe along the comparisons. -/
theorem rel_nestCup (he : A.EvNorm) :
    Rel (unitDict A.M) (tens (tens X.chiL X.chiL) (tens X.chiL X.chiL)) (Detectors.nestCup X.cupD X.cupD)
      (Detectors.nestCup X.cupP X.cupP) :=
  (X.rel_cupD he).nestCup (X.rel_cupD he)

/-- **A map of two letters fixing the tensor of the units of `D` descends to a map fixing that of `P`.** -/
theorem descend₂_unit (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    (h : (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit) ≫ g = (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit)) :
    (λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP) ≫ X.descend₂ (X.letters₂ g) =
      (λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP) := by
  have hu : Rel (unitDict A.M) (tens X.chiL X.chiL) ((λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit))
      ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    exact (Rel.leftUnitor_inv (unitDict A.M)).comp
      (((X.rel_unit he).whiskerRight (unitDict A.M)).comp ((X.rel_unit he).whiskerLeft X.chiL))
  have h1 : Rel (unitDict A.M) (tens X.chiL X.chiL) ((λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit) ≫ g)
      (((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP)) ≫ X.descend₂ (X.letters₂ g)) := by
    have := hu.comp (X.rel_pair he hg)
    simpa only [Category.assoc] using this
  have e := Rel.eq_of_eq (unitDict_unitary (d := d)) (fun e => A.whiskerLeft_injective he e) h1 hu h
  simpa only [Category.assoc] using e

/-- **Mates under the nested cup of `D D` descend to mates under the nested cup of `P P`.** -/
theorem descend₂_cup (he : A.EvNorm) {g g' : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    (hg' : X.HostComm₂ g')
    (h : Detectors.nestCup X.cupD X.cupD ≫ (g ▷ (X.DF.obj ⊗ X.DF.obj)) =
      Detectors.nestCup X.cupD X.cupD ≫ ((X.DF.obj ⊗ X.DF.obj) ◁ g')) :
    Detectors.nestCup X.cupP X.cupP ≫ (X.descend₂ (X.letters₂ g) ▷ (X.P ⊗ X.P)) =
      Detectors.nestCup X.cupP X.cupP ≫ ((X.P ⊗ X.P) ◁ X.descend₂ (X.letters₂ g')) :=
  Rel.eq_of_eq (unitDict_unitary (d := d)) (fun e => A.whiskerLeft_injective he e)
    ((X.rel_nestCup he).comp ((X.rel_pair he hg).whiskerRight (tens X.chiL X.chiL)))
    ((X.rel_nestCup he).comp ((X.rel_pair he hg').whiskerLeft (tens X.chiL X.chiL))) h

/-- **The product sandwich descends**: if `(1 ⊗ m^*)(g ⊗ 1)(1 ⊗ m) = g'` with the product `m` of `D`, the same holds
for the descents with the product of `P`. -/
theorem descend₂_product (he : A.EvNorm) {g g' : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) (hg' : X.HostComm₂ g')
    (h : (X.DF.obj ◁ d.adjoint X.DF.mul) ≫ (α_ _ _ _).inv ≫ (g ▷ X.DF.obj) ≫ (α_ _ _ _).hom ≫
      (X.DF.obj ◁ X.DF.mul) = g') :
    (X.P ◁ d.adjoint X.mulP) ≫ (α_ _ _ _).inv ≫ (X.descend₂ (X.letters₂ g) ▷ X.P) ≫ (α_ _ _ _).hom ≫
      (X.P ◁ X.mulP) = X.descend₂ (X.letters₂ g') := by
  have hm' : Rel X.chiL (tens X.chiL X.chiL) (d.adjoint X.DF.mul) (d.adjoint X.mulP) :=
    (X.rel_mul he).adjoint (tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary) X.chiL_dictUnitary
  have r : Rel (tens X.chiL X.chiL) (tens X.chiL X.chiL)
      ((X.DF.obj ◁ d.adjoint X.DF.mul) ≫ (α_ _ _ _).inv ≫ (g ▷ X.DF.obj) ≫ (α_ _ _ _).hom ≫
        (X.DF.obj ◁ X.DF.mul))
      ((X.P ◁ d.adjoint X.mulP) ≫ (α_ _ _ _).inv ≫ (X.descend₂ (X.letters₂ g) ▷ X.P) ≫ (α_ _ _ _).hom ≫
        (X.P ◁ X.mulP)) :=
    (hm'.whiskerLeft X.chiL).comp ((Rel.assoc_inv X.chiL X.chiL X.chiL).comp
      (((X.rel_pair he hg).whiskerRight X.chiL).comp ((Rel.assoc X.chiL X.chiL X.chiL).comp
        ((X.rel_mul he).whiskerLeft X.chiL))))
  exact Rel.eq_of_eq (tens_unitary X.chiL_dictUnitary X.chiL_dictUnitary)
    (fun e => A.whiskerLeft_injective he e) r (X.rel_pair he hg') h

/-- **The contraction rule** (Lemma 15.16): the descent of an actual map of the two letters is actual. -/
theorem descend₂_actual (act : ActualClass d) (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : g ∈ act.actual) :
    X.descend₂ (X.letters₂ g) ∈ act.actual := by
  have hχ := chiL_actual act hc hev hι
  unfold descend₂ cancel split₂ letters₂
  actual_close act

/-- Reading on two letters commutes with scalar multiplication. -/
theorem letters₂_smul (c : ℂ) (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    X.letters₂ (c • g) = c • X.letters₂ g := by
  simp only [letters₂, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- Descent on two letters commutes with scalar multiplication. -/
theorem descend₂_smul (c : ℂ) (G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)) :
    X.descend₂ (c • G) = c • X.descend₂ G := by
  simp only [descend₂, cancel, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]

/-- The descent of the zero two-letter map is zero. -/
theorem descend₂_zero : X.descend₂ (X.letters₂ 0) = 0 := by
  simp only [descend₂, cancel, letters₂, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
