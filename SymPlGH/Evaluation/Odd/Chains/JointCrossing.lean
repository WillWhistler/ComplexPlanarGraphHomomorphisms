module

public import SymPlGH.Evaluation.Odd.Chains.CutCancel
public import SymPlGH.Evaluation.Odd.Chains.JointFiveRail

/-!
# The joint crossing (in the proof of Lemma 15.16)

The proof of Lemma 15.16: there is a unique unitary `K`-bimodule map `C : P Q -> Q P` with `e`-corner
`e F(tau)` such that `(1_W C)(R 1_Q)(1_P S) = (S 1_P)(1_Q R)(C 1_W)` on `P Q W`, the same identity holding
through `W^v`; it is obtained by removing the cuts.

* `CrossCut.twoSided_of_cable`: the five-rail relation on a cable `Z₁ ⊗ Z₂`, conjugated by the passages,
  is the relation `a ⊗ 1 = 1 ⊗ b` of the cancellation lemma for `a = π_{Z₁}^* (X ⊗ 1) π'_{Z₁}` and
  `b = π_{Z₂} (1 ⊗ X) π'^*_{Z₂}` (the identity of Step 4);
* `CrossCut.eq_of_corner`: two maps natural through `W` with equal `e`-corners are equal (cancellation by `eW`);
* `JointCrossing D`: a unitary `C : P ⊗ Q → Q ⊗ P` natural for the passages through `W` and `Wᵛ`;
* `ChainData.JointCorner.crossing`: **the joint crossing**: `C` from the cancellation lemma applied to the two-sided
  relation on the cut word `e W Wᵛ e`; its identities through `W` and `Wᵛ` from the five-rail relation on `e W W Wᵛ e`
  and `e W Wᵛ Wᵛ e`; unitary since the corner crossing is a partial isometry; its `e`-corner is the corner crossing
  (`crossing_corner`), because `R` and `S` pass the seed literally; and it is the unique such map (`crossing_unique`);
* `exists_jointCrossing`: the theorem in the form with the identifications of the corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

namespace CrossCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The two-sided cut by a scalar commutes with every map. -/
theorem cut_comm (e : 𝟙_ C ⟶ 𝟙_ C) {A B : C} (f : A ⟶ B) :
    lact e A ≫ ract e A ≫ f = f ≫ lact e B ≫ ract e B := by
  rw [ract_natural, ← Category.assoc, lact_natural, Category.assoc]

/-- The two-sided cut by `e` commutes past a map, in composite form. -/
theorem cut_comm_assoc (e : 𝟙_ C ⟶ 𝟙_ C) {A B Y : C} (f : A ⟶ B) (h : B ⟶ Y) :
    lact e A ≫ ract e A ≫ f ≫ h = f ≫ lact e B ≫ ract e B ≫ h := by
  calc lact e A ≫ ract e A ≫ f ≫ h = (lact e A ≫ ract e A ≫ f) ≫ h := by simp only [Category.assoc]
    _ = (f ≫ lact e B ≫ ract e B) ≫ h := by rw [cut_comm]
    _ = _ := by simp only [Category.assoc]

section Maps

variable {M M' Z : C}

/-- `a = π^* (X ⊗ 1) π'`: the map `X` read through a carrier on the left. -/
def aMap (u : Passage d M Z) (u' : Passage d M' Z) (X : M ⟶ M') : Z ⊗ M ⟶ Z ⊗ M' :=
  d.adjoint u.map ≫ (X ▷ Z) ≫ u'.map

/-- `b = π (1 ⊗ X) π'^*`: the map `X` read through a carrier on the right. -/
def bMap (v : Passage d M Z) (v' : Passage d M' Z) (X : M ⟶ M') : M ⊗ Z ⟶ M' ⊗ Z :=
  v.map ≫ (Z ◁ X) ≫ d.adjoint v'.map

/-- The `b`-map depends only on the passage maps. -/
theorem bMap_congr {v₁ v₂ : Passage d M Z} {v₁' v₂' : Passage d M' Z} (X : M ⟶ M') (h : v₁.map = v₂.map)
    (h' : v₁'.map = v₂'.map) : bMap v₁ v₁' X = bMap v₂ v₂' X := by
  unfold bMap; rw [h, h']

end Maps

/-- **The identity of Step 4 from the five-rail relation on a cable**: the five-rail relation on `Z₁ ⊗ Z₂`, read
through the passages, is `a_{Z₁} ⊗ 1 = 1 ⊗ b_{Z₂}` on the two-sided cut. -/
theorem twoSided_of_cable (e : 𝟙_ C ⟶ 𝟙_ C) {M M' Z₁ Z₂ : C} (u : Passage d M Z₁) (u' : Passage d M' Z₁)
    (v : Passage d M Z₂) (v' : Passage d M' Z₂) (X : M ⟶ M')
    (h5 : lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫ (u.cable v).map ≫ ((Z₁ ⊗ Z₂) ◁ X) =
      lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫ (X ▷ (Z₁ ⊗ Z₂)) ≫ (u'.cable v').map) :
    lact e ((Z₁ ⊗ M) ⊗ Z₂) ≫ ract e ((Z₁ ⊗ M) ⊗ Z₂) ≫ (aMap u u' X ▷ Z₂) ≫ (α_ Z₁ M' Z₂).hom =
      lact e ((Z₁ ⊗ M) ⊗ Z₂) ≫ ract e ((Z₁ ⊗ M) ⊗ Z₂) ≫ (α_ Z₁ M Z₂).hom ≫ (Z₁ ◁ bMap v v' X) := by
  set V := (α_ M Z₁ Z₂).inv ≫ (u.map ▷ Z₂) ≫ (α_ Z₁ M Z₂).hom with hV
  set V' := (α_ M' Z₁ Z₂).inv ≫ (u'.map ▷ Z₂) ≫ (α_ Z₁ M' Z₂).hom with hV'
  have h_vv : d.adjoint V ≫ V = 𝟙 _ := by
    rw [hV]
    simp only [adjoint_comp', adjoint_whiskerRight', adjoint_associator_hom, adjoint_associator_inv,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, u.unitary_right, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have hcab : (u.cable v).map = V ≫ (Z₁ ◁ v.map) ≫ (α_ Z₁ Z₂ M).inv := by
    rw [hV]; unfold Passage.cable; simp only [Category.assoc]
  have hcab' : (u'.cable v').map = V' ≫ (Z₁ ◁ v'.map) ≫ (α_ Z₁ Z₂ M').inv := by
    rw [hV']; unfold Passage.cable; simp only [Category.assoc]
  have E1 : lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫ V ≫ (Z₁ ◁ bMap v v' X) =
      lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫ (X ▷ (Z₁ ⊗ Z₂)) ≫ V' := by
    have h := congrArg (· ≫ (α_ Z₁ Z₂ M').hom ≫ (Z₁ ◁ d.adjoint v'.map)) h5
    simp only [hcab, hcab', Category.assoc] at h
    rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, v'.unitary_left,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
    rw [← h]
    unfold bMap
    simp
  have E2 : (aMap u u' X ▷ Z₂) ≫ (α_ Z₁ M' Z₂).hom = (α_ Z₁ M Z₂).hom ≫ d.adjoint V ≫ (X ▷ (Z₁ ⊗ Z₂)) ≫ V' := by
    rw [hV, hV']
    unfold aMap
    simp only [adjoint_comp', adjoint_whiskerRight', adjoint_associator_hom, adjoint_associator_inv,
      Category.assoc]
    monoidal
  calc lact e ((Z₁ ⊗ M) ⊗ Z₂) ≫ ract e ((Z₁ ⊗ M) ⊗ Z₂) ≫ (aMap u u' X ▷ Z₂) ≫ (α_ Z₁ M' Z₂).hom
      = lact e ((Z₁ ⊗ M) ⊗ Z₂) ≫ ract e ((Z₁ ⊗ M) ⊗ Z₂) ≫ ((α_ Z₁ M Z₂).hom ≫ d.adjoint V) ≫
          (X ▷ (Z₁ ⊗ Z₂)) ≫ V' := by
        rw [E2]; simp only [Category.assoc]
    _ = ((α_ Z₁ M Z₂).hom ≫ d.adjoint V) ≫ lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫
          (X ▷ (Z₁ ⊗ Z₂)) ≫ V' := cut_comm_assoc e _ _
    _ = ((α_ Z₁ M Z₂).hom ≫ d.adjoint V) ≫ lact e (M ⊗ (Z₁ ⊗ Z₂)) ≫ ract e (M ⊗ (Z₁ ⊗ Z₂)) ≫
          V ≫ (Z₁ ◁ bMap v v' X) := by rw [← E1]
    _ = ((α_ Z₁ M Z₂).hom ≫ d.adjoint V) ≫ V ≫ lact e (Z₁ ⊗ (M ⊗ Z₂)) ≫ ract e (Z₁ ⊗ (M ⊗ Z₂)) ≫
          (Z₁ ◁ bMap v v' X) := by rw [cut_comm_assoc]
    _ = (α_ Z₁ M Z₂).hom ≫ lact e (Z₁ ⊗ (M ⊗ Z₂)) ≫ ract e (Z₁ ⊗ (M ⊗ Z₂)) ≫ (Z₁ ◁ bMap v v' X) := by
        rw [Category.assoc, reassoc_of% h_vv]
    _ = _ := (cut_comm_assoc e _ _).symm

/-- The map read through a cable on the right is read through the first factor around the map read through the
second. -/
theorem bMap_cable {M M' T H : C} (t : Passage d M T) (t' : Passage d M' T) (h : Passage d M H)
    (h' : Passage d M' H) (X : M ⟶ M') :
    bMap (t.cable h) (t'.cable h') X = (α_ M T H).inv ≫ (t.map ▷ H) ≫ (α_ T M H).hom ≫ (T ◁ bMap h h' X) ≫
      (α_ T M' H).inv ≫ (d.adjoint t'.map ▷ H) ≫ (α_ M' T H).hom := by
  unfold bMap Passage.cable
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_associator_hom,
    adjoint_associator_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-! ### Uniqueness from the corner -/

section Corner

variable {W Wd : C} {cup : 𝟙_ C ⟶ Wd ⊗ W} {e : 𝟙_ C ⟶ 𝟙_ C}
  (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, CutCancel.gram (d := d) cup e ≫ y = 𝟙 _) (he : e ≫ e = e)

include hgram he in
/-- **Two maps natural through `W` with equal `e`-corners are equal** (in the proof of Lemma 15.16: a solution `C'`
with the `e`-corner `C_0` satisfies `(I_L C') pi_L = pi'_L (C' I_L)`, so `I_L C' = I_L C` and
`C' = C`): the passage carries the cut by `e` on the input to the cut on the left of `W`. -/
theorem eq_of_corner {M N : C} {pM : Passage d M W} {pN : Passage d N W} {f g : M ⟶ N}
    (hf : ObjNatural pM pN f) (hg : ObjNatural pM pN g) (hc : lact e M ≫ f = lact e M ≫ g) : f = g := by
  have key : ∀ k : M ⟶ N, ObjNatural pM pN k →
      (lact e W ▷ M) ≫ (W ◁ k) = d.adjoint pM.map ≫ ((lact e M ≫ k) ▷ W) ≫ pN.map := by
    intro k hk
    unfold ObjNatural at hk
    have hk' : W ◁ k = d.adjoint pM.map ≫ (k ▷ W) ≫ pN.map := by
      rw [hk, ← Category.assoc, pM.unitary_right, Category.id_comp]
    rw [hk', ← lact_tensor, ← Category.assoc, lact_natural, Category.assoc, lact_tensor,
      ← comp_whiskerRight_assoc]
  apply CutCancel.left_faithful hgram he
  rw [key f hf, key g hg, hc]

include hgram he in
/-- **The identity through a carrier from the five-rail relation on a cut word `W T Wᵛ`**
(Lemma 15.16): when the map read
through `W` on the left is `1 ⊗ c` and the map read through `Wᵛ` on the right is `c ⊗ 1` on the cuts, the
five-rail relation on `W ⊗ (T ⊗ Wᵛ)` makes `c` natural for the passages through `T`. -/
theorem natural_of_twoSided {M M' T : C} (u : Passage d M W) (u' : Passage d M' W) (t : Passage d M T)
    (t' : Passage d M' T) (h : Passage d M Wd) (h' : Passage d M' Wd) (v : Passage d M (T ⊗ Wd))
    (v' : Passage d M' (T ⊗ Wd)) (hv : v.map = (t.cable h).map) (hv' : v'.map = (t'.cable h').map)
    (X c : M ⟶ M') (ha : aMap u u' X = lact e (W ⊗ M) ≫ (W ◁ c))
    (hb : bMap h h' X = (c ▷ Wd) ≫ ract e (M' ⊗ Wd))
    (h5 : lact e (M ⊗ (W ⊗ (T ⊗ Wd))) ≫ ract e (M ⊗ (W ⊗ (T ⊗ Wd))) ≫ (u.cable v).map ≫
        ((W ⊗ (T ⊗ Wd)) ◁ X) =
      lact e (M ⊗ (W ⊗ (T ⊗ Wd))) ≫ ract e (M ⊗ (W ⊗ (T ⊗ Wd))) ≫ (X ▷ (W ⊗ (T ⊗ Wd))) ≫
        (u'.cable v').map) :
    ObjNatural t t' c := by
  have hre : ract e Wd ≫ ract e Wd = ract e Wd := CornerCross.ract_idem e he Wd
  have habs : ∀ {Y : C} (k : (W ⊗ M) ⊗ (T ⊗ Wd) ⟶ Y),
      lact e ((W ⊗ M) ⊗ (T ⊗ Wd)) ≫ ract e ((W ⊗ M) ⊗ (T ⊗ Wd)) ≫ (lact e (W ⊗ M) ▷ (T ⊗ Wd)) ≫ k =
        lact e ((W ⊗ M) ⊗ (T ⊗ Wd)) ≫ ract e ((W ⊗ M) ⊗ (T ⊗ Wd)) ≫ k := by
    intro Y k
    rw [← lact_tensor, ← reassoc_of% (lact_ract e ((W ⊗ M) ⊗ (T ⊗ Wd))),
      reassoc_of% (CornerCross.lact_idem e he ((W ⊗ M) ⊗ (T ⊗ Wd)))]
  have H := twoSided_of_cable e u u' v v' X h5
  rw [ha, bMap_congr X hv hv', bMap_cable, hb, comp_whiskerRight] at H
  simp only [Category.assoc] at H
  rw [habs, associator_naturality_middle, cut_comm_assoc e (α_ W M (T ⊗ Wd)).hom,
    cut_comm_assoc e (α_ W M (T ⊗ Wd)).hom] at H
  have H1 := (cancel_epi (α_ W M (T ⊗ Wd)).hom).mp H
  rw [lact_tensor e W (M ⊗ (T ⊗ Wd)), ract_tensor e W (M ⊗ (T ⊗ Wd)),
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp] at H1
  have H2 := CutCancel.left_faithful hgram he H1
  have e1 : ((c ▷ T) ▷ Wd) ≫ ((M' ⊗ T) ◁ ract e Wd) =
      (α_ M T Wd).hom ≫ (ract e (M ⊗ (T ⊗ Wd)) ≫ (c ▷ (T ⊗ Wd))) ≫ (α_ M' T Wd).inv := by
    rw [ract_natural]
    simp only [ract_tensor]
    monoidal
  have H4 : ((c ▷ T) ▷ Wd) ≫ ((M' ⊗ T) ◁ ract e Wd) =
      ((t.map ≫ (T ◁ c) ≫ d.adjoint t'.map) ▷ Wd) ≫ ((M' ⊗ T) ◁ ract e Wd) := by
    rw [e1, H2, ract_natural]
    simp only [ract_tensor]
    calc _ = 𝟙 ((M ⊗ T) ⊗ Wd) ⊗≫ (t.map ▷ Wd) ⊗≫ ((T ◁ c) ▷ Wd) ⊗≫
          (((T ⊗ M') ◁ ract e Wd) ≫ (d.adjoint t'.map ▷ Wd)) ⊗≫ ((M' ⊗ T) ◁ ract e Wd) ⊗≫
          𝟙 ((M' ⊗ T) ⊗ Wd) := by monoidal
      _ = 𝟙 ((M ⊗ T) ⊗ Wd) ⊗≫ (t.map ▷ Wd) ⊗≫ ((T ◁ c) ▷ Wd) ⊗≫
          ((d.adjoint t'.map ▷ Wd) ≫ ((M' ⊗ T) ◁ ract e Wd)) ⊗≫ ((M' ⊗ T) ◁ ract e Wd) ⊗≫
          𝟙 ((M' ⊗ T) ⊗ Wd) := by rw [whisker_exchange]
      _ = 𝟙 ((M ⊗ T) ⊗ Wd) ⊗≫ (t.map ▷ Wd) ⊗≫ ((T ◁ c) ▷ Wd) ⊗≫ (d.adjoint t'.map ▷ Wd) ⊗≫
          ((M' ⊗ T) ◁ (ract e Wd ≫ ract e Wd)) ⊗≫ 𝟙 ((M' ⊗ T) ⊗ Wd) := by monoidal
      _ = _ := by rw [hre]; monoidal
  have H5 := CutCancel.right_faithful hgram he H4
  unfold ObjNatural
  rw [H5]
  simp only [Category.assoc, t'.unitary_right, Category.comp_id]

include hgram he in
/-- **The cancelled map is unitary** when the corner is a partial isometry whose initial and final projections are
the cuts (Lemma 15.16). -/
theorem unitary_of_aMap (hea : d.adjoint e = e) {M M' : C} (u : Passage d M W) (u' : Passage d M' W)
    (X c : M ⟶ M') (hX : X ≫ d.adjoint X = lact e M) (hX' : d.adjoint X ≫ X = lact e M')
    (ha : aMap u u' X = lact e (W ⊗ M) ≫ (W ◁ c)) :
    c ≫ d.adjoint c = 𝟙 M ∧ d.adjoint c ≫ c = 𝟙 M' := by
  have hadj : d.adjoint (aMap u u' X) = d.adjoint u'.map ≫ (d.adjoint X ▷ W) ≫ u.map := by
    unfold aMap
    simp only [adjoint_comp', adjoint_adjoint', adjoint_whiskerRight', Category.assoc]
  have h1 : aMap u u' X ≫ d.adjoint (aMap u u' X) = lact e (W ⊗ M) := by
    rw [hadj]
    unfold aMap
    simp only [Category.assoc]
    rw [reassoc_of% u'.unitary_left, ← comp_whiskerRight_assoc, hX, ← lact_tensor, lact_natural,
      reassoc_of% u.unitary_right]
  have h2 : d.adjoint (aMap u u' X) ≫ aMap u u' X = lact e (W ⊗ M') := by
    rw [hadj]
    unfold aMap
    simp only [Category.assoc]
    rw [reassoc_of% u.unitary_left, ← comp_whiskerRight_assoc, hX', ← lact_tensor, lact_natural,
      reassoc_of% u'.unitary_right]
  have hadj' : d.adjoint (aMap u u' X) = (W ◁ d.adjoint c) ≫ lact e (W ⊗ M) := by
    rw [ha, adjoint_comp', adjoint_whiskerLeft', CornerCross.adjoint_lact e hea]
  constructor
  · apply CutCancel.left_faithful hgram he
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, ← lact_tensor, MonoidalCategory.whiskerLeft_comp]
    calc lact e (W ⊗ M) ≫ (W ◁ c ≫ W ◁ d.adjoint c)
        = lact e (W ⊗ M) ≫ lact e (W ⊗ M) ≫ (W ◁ c ≫ W ◁ d.adjoint c) := by
          rw [reassoc_of% (CornerCross.lact_idem e he (W ⊗ M))]
      _ = lact e (W ⊗ M) ≫ (W ◁ c ≫ W ◁ d.adjoint c) ≫ lact e (W ⊗ M) := by
          rw [lact_natural e (W ◁ c ≫ W ◁ d.adjoint c)]
      _ = aMap u u' X ≫ d.adjoint (aMap u u' X) := by
          rw [hadj', ha]; simp only [Category.assoc]
      _ = lact e (W ⊗ M) := h1
  · apply CutCancel.left_faithful hgram he
    rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, ← lact_tensor, MonoidalCategory.whiskerLeft_comp]
    calc lact e (W ⊗ M') ≫ (W ◁ d.adjoint c ≫ W ◁ c)
        = (W ◁ d.adjoint c) ≫ lact e (W ⊗ M) ≫ (W ◁ c) := by
          rw [← Category.assoc, lact_natural, Category.assoc]
      _ = (W ◁ d.adjoint c) ≫ lact e (W ⊗ M) ≫ lact e (W ⊗ M) ≫ (W ◁ c) := by
          rw [reassoc_of% (CornerCross.lact_idem e he (W ⊗ M))]
      _ = d.adjoint (aMap u u' X) ≫ aMap u u' X := by
          rw [hadj', ha]; simp only [Category.assoc]
      _ = lact e (W ⊗ M') := h2

/-- **The `e`-corner of the cancelled map** (in the proof of Lemma 15.16: its `e`-corner is `C_0`, since `R`
and `S` pass the seed literally): a state of `W` with a left inverse, transparent for both passages, reads the
corner off the map read through `W`. -/
theorem corner_of_aMap {M M' : C} (u : Passage d M W) (u' : Passage d M' W) (X c : M ⟶ M') (v : 𝟙_ C ⟶ W)
    (hv : v ≫ d.adjoint v = 𝟙 _) (hu : u.Transparent v) (hu' : u'.Transparent v)
    (ha : aMap u u' X = lact e (W ⊗ M) ≫ (W ◁ c)) : lact e M ≫ c = X := by
  unfold Passage.Transparent at hu hu'
  have h1 : (λ_ M).inv ≫ (v ▷ M) ≫ d.adjoint u.map = (ρ_ M).inv ≫ (M ◁ v) := by
    rw [← reassoc_of% hu, u.unitary_left, Category.comp_id]
  have key : (λ_ M).inv ≫ (v ▷ M) ≫ aMap u u' X = X ≫ (λ_ M').inv ≫ (v ▷ M') := by
    unfold aMap
    rw [reassoc_of% h1, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, hu']
  have key2 : (λ_ M).inv ≫ (v ▷ M) ≫ lact e (W ⊗ M) ≫ (W ◁ c) =
      lact e M ≫ c ≫ (λ_ M').inv ≫ (v ▷ M') := by
    rw [lact_tensor, ← comp_whiskerRight_assoc, CornerCross.state_lact, comp_whiskerRight_assoc,
      ← whisker_exchange]
    unfold lact
    monoidal
  have hret : (λ_ M').inv ≫ (v ▷ M') ≫ (d.adjoint v ▷ M') ≫ (λ_ M').hom = 𝟙 M' := by
    rw [← comp_whiskerRight_assoc, hv, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  calc lact e M ≫ c
      = (lact e M ≫ c ≫ (λ_ M').inv ≫ (v ▷ M')) ≫ (d.adjoint v ▷ M') ≫ (λ_ M').hom := by
        simp only [Category.assoc, hret, Category.comp_id]
    _ = (X ≫ (λ_ M').inv ≫ (v ▷ M')) ≫ (d.adjoint v ▷ M') ≫ (λ_ M').hom := by
        rw [← key2, ← ha, key]
    _ = X := by simp only [Category.assoc, hret, Category.comp_id]

end Corner

end CrossCut

/-! ### Joint crossings -/

section Crossing

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}

/-- **A joint crossing** of a chain datum (Lemma 15.16): a unitary `C : P ⊗ Q → Q ⊗ P` with
`(1_W C)(R 1_Q)(1_P S) = (S 1_P)(1_Q R)(C 1_W)` on `P Q W`, and the same identity through `Wᵛ`. -/
@[ext]
structure JointCrossing (D : ChainData d act) where
  /-- The crossing. -/
  C : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj
  unitary_left : C ≫ d.adjoint C = 𝟙 _
  unitary_right : d.adjoint C ≫ C = 𝟙 _
  /-- The identity through `W`. -/
  natural_W : ObjNatural (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) C
  /-- The identity through `Wᵛ`. -/
  natural_Wd : ObjNatural (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) C

end Crossing

/-! ### The joint crossing of a joint corner -/

section Words

open SymPlGH.Decision.Spaces

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}

namespace ChainData.JointCorner

variable {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner)

/-- The corner crossing read through `W` on the left is cut by `e` on the left. -/
theorem crossA_lact :
    lact J.e (D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ≫ CrossCut.aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross =
      CrossCut.aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross := by
  unfold CrossCut.aMap
  rw [← Category.assoc, lact_natural, Category.assoc, lact_tensor, ← comp_whiskerRight_assoc, J.lact_cross]

/-- The corner crossing read through `Wᵛ` on the right is cut by `e` on the right. -/
theorem crossB_ract :
    CrossCut.bMap (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.cross ≫
        ract J.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.Wd) =
      CrossCut.bMap (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.cross := by
  have hP : lact J.e D.P.obj = ract J.e D.P.obj := J.e_P
  have hQ : lact J.e D.Q.obj = ract J.e D.Q.obj := J.e_Q
  have hQP : lact J.e (D.Q.obj ⊗ D.P.obj) = ract J.e (D.Q.obj ⊗ D.P.obj) := by
    rw [lact_tensor, hQ, CornerCross.whiskerRight_ract_of_comm J.e _ hP]
  unfold CrossCut.bMap
  simp only [Category.assoc]
  rw [← ract_natural, ract_tensor, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hQP, J.cross_lact]

/-- **The identity `a ⊗ 1_H = 1_L ⊗ b` on the cut word `L H = eWW^v e` at the joint corner** (in the proof of
Lemma 15.16), from the five-rail relation on `e W Wᵛ e`. -/
theorem crossing_twoSided :
    lact J.e ((D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ⊗ D.Wd) ≫ ract J.e ((D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ⊗ D.Wd) ≫
        (CrossCut.aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross ▷ D.Wd) ≫
        (α_ D.W (D.Q.obj ⊗ D.P.obj) D.Wd).hom =
      lact J.e ((D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ⊗ D.Wd) ≫ ract J.e ((D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ⊗ D.Wd) ≫
        (α_ D.W (D.P.obj ⊗ D.Q.obj) D.Wd).hom ≫
        (D.W ◁ CrossCut.bMap (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.cross) := by
  have h5 := J.fiveRail_WWd
  rw [tensorLeft_cable_map D.R D.Rd D.S D.Sd, tensorLeft_cable_map D.S D.Sd D.R D.Rd] at h5
  exact CrossCut.twoSided_of_cable J.e _ _ _ _ J.cross h5

/-- The cancellation lemma at the identity: one map `c` with `a = 1 ⊗ c` and `b = c ⊗ 1` on the cuts. -/
theorem exists_crossing : ∃ c : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj,
    CrossCut.aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross =
        lact J.e (D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ≫ (D.W ◁ c) ∧
      CrossCut.bMap (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.cross =
        (c ▷ D.Wd) ≫ ract J.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.Wd) :=
  CutCancel.exists_of_twoSided J.gram_inverse J.e_idem _ _ J.crossA_lact J.crossB_ract J.crossing_twoSided

/-- **The joint crossing** of the joint corner (in the proof of Lemma 15.16): the map `C` of the cancellation
lemma. -/
def crossing : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj := Classical.choose J.exists_crossing

/-- The cut crossing of the two passages is the left cut followed by the joint crossing whiskered
    by the wire. -/
theorem crossing_left : CrossCut.aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross =
    lact J.e (D.W ⊗ (D.P.obj ⊗ D.Q.obj)) ≫ (D.W ◁ J.crossing) :=
  (Classical.choose_spec J.exists_crossing).1

/-- The cut crossing of the two duals is the joint crossing whiskered by the dual wire and cut by
    the corner projection (Lemma 15.16). -/
theorem crossing_right : CrossCut.bMap (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.cross =
    (J.crossing ▷ D.Wd) ≫ ract J.e ((D.Q.obj ⊗ D.P.obj) ⊗ D.Wd) :=
  (Classical.choose_spec J.exists_crossing).2

/-- **The identity through `W`** (Lemma 15.16, from the five-rail relation on `e W W Wᵛ e`). -/
theorem crossing_natural_W : ObjNatural (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.crossing := by
  have h5 := J.fiveRail_WWWd
  rw [tensorLeft_cable_map D.R (D.R.cable D.Rd) D.S (D.S.cable D.Sd),
    tensorLeft_cable_map D.S (D.S.cable D.Sd) D.R (D.R.cable D.Rd)] at h5
  exact CrossCut.natural_of_twoSided J.gram_inverse J.e_idem _ _ _ _ (D.Rd.tensorLeft D.Sd)
    (D.Sd.tensorLeft D.Rd) _ _ (tensorLeft_cable_map D.R D.Rd D.S D.Sd)
    (tensorLeft_cable_map D.S D.Sd D.R D.Rd) J.cross J.crossing J.crossing_left J.crossing_right h5

/-- **The identity through `Wᵛ`** (Lemma 15.16, from the five-rail relation on `e W Wᵛ Wᵛ e`). -/
theorem crossing_natural_Wd : ObjNatural (D.Rd.tensorLeft D.Sd) (D.Sd.tensorLeft D.Rd) J.crossing := by
  have h5 := J.fiveRail_WWdWd
  rw [tensorLeft_cable_map D.R (D.Rd.cable D.Rd) D.S (D.Sd.cable D.Sd),
    tensorLeft_cable_map D.S (D.Sd.cable D.Sd) D.R (D.Rd.cable D.Rd)] at h5
  exact CrossCut.natural_of_twoSided J.gram_inverse J.e_idem _ _ _ _ (D.Rd.tensorLeft D.Sd)
    (D.Sd.tensorLeft D.Rd) _ _ (tensorLeft_cable_map D.Rd D.Rd D.Sd D.Sd)
    (tensorLeft_cable_map D.Sd D.Sd D.Rd D.Rd) J.cross J.crossing J.crossing_left J.crossing_right h5

/-- **The joint crossing is unitary** (Lemma 15.16), since the corner crossing is a partial isometry from the cut of
`P ⊗ Q` onto the cut of `Q ⊗ P`. -/
theorem crossing_unitary :
    J.crossing ≫ (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint J.crossing = 𝟙 _ ∧
      (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))).adjoint J.crossing ≫ J.crossing = 𝟙 _ :=
  CrossCut.unitary_of_aMap J.gram_inverse J.e_idem J.e_adjoint (D.R.tensorLeft D.S) (D.S.tensorLeft D.R)
    J.cross J.crossing J.cross_iso J.cross_coiso J.crossing_left

/-- **The `e`-corner of the joint crossing is the corner crossing** (Lemma 15.16),
because the chains pass the seed literally. -/
theorem crossing_lact : lact J.e (D.P.obj ⊗ D.Q.obj) ≫ J.crossing = J.cross :=
  CrossCut.corner_of_aMap (D.R.tensorLeft D.S) (D.S.tensorLeft D.R) J.cross J.crossing D.seed D.seed_iso
    (transparent_tensorLeft D.R D.S D.seed D.R_seed D.S_seed)
    (transparent_tensorLeft D.S D.R D.seed D.S_seed D.R_seed) J.crossing_left

/-- A map `P ⊗ Q → Q ⊗ P` restricts to `τ` on the corners exactly when its `e`-corner is the corner crossing. -/
theorem corner_iff (f : D.P.obj ⊗ D.Q.obj ⟶ D.Q.obj ⊗ D.P.obj) :
    (J.iA ⊗ₘ J.iB) ≫ f.hom = J.τ ≫ (J.iB ⊗ₘ J.iA) ↔ lact J.e (D.P.obj ⊗ D.Q.obj) ≫ f = J.cross := by
  have hP : lact J.e.hom (Words.real read D.P.obj) = ract J.e.hom (Words.real read D.P.obj) := J.e_P_hom
  have hr : (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iA ⊗ₘ J.iB) ≫ (J.iA ⊗ₘ J.iB) =
      lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.Q.obj) :=
    CornerCross.tensor_range J.e_idem_hom hP J.iA_range J.iB_range
  have hi : (J.iA ⊗ₘ J.iB) ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iA ⊗ₘ J.iB) = 𝟙 _ :=
    CornerCross.tensor_iso J.iA_iso J.iB_iso
  constructor
  · intro h
    ext
    change lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.Q.obj) ≫ f.hom =
      CornerCross.cross J.iA J.iB J.τ
    rw [← hr, Category.assoc, h, CornerCross.cross]
  · intro h
    have h' : lact J.e.hom (Words.real read D.P.obj ⊗ Words.real read D.Q.obj) ≫ f.hom =
        CornerCross.cross J.iA J.iB J.τ := congrArg InducedCategory.Hom.hom h
    calc (J.iA ⊗ₘ J.iB) ≫ f.hom
        = ((J.iA ⊗ₘ J.iB) ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (J.iA ⊗ₘ J.iB) ≫
            (J.iA ⊗ₘ J.iB)) ≫ f.hom := by rw [reassoc_of% hi]
      _ = (J.iA ⊗ₘ J.iB) ≫ CornerCross.cross J.iA J.iB J.τ := by rw [hr, Category.assoc, h']
      _ = J.τ ≫ (J.iB ⊗ₘ J.iA) := by rw [CornerCross.cross, reassoc_of% hi]

/-- **The corner of the joint crossing** (Lemma 15.16): on the corners `A ⊗ B` it is the crossing `τ`. -/
theorem crossing_corner : (J.iA ⊗ₘ J.iB) ≫ J.crossing.hom = J.τ ≫ (J.iB ⊗ₘ J.iA) :=
  (J.corner_iff J.crossing).2 J.crossing_lact

/-- **The joint crossing of the joint corner** (Lemma 15.16). -/
def jointCrossing : JointCrossing D where
  C := J.crossing
  unitary_left := J.crossing_unitary.1
  unitary_right := J.crossing_unitary.2
  natural_W := J.crossing_natural_W
  natural_Wd := J.crossing_natural_Wd

end ChainData.JointCorner

end Words

end SymPlGH.Evaluation.Odd.Chains
