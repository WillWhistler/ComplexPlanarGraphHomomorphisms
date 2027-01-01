module

public import SymPlGH.Evaluation.Odd.Chains.PairDescentLaws
public import SymPlGH.Evaluation.Odd.Chains.FamWords
public import SymPlGH.Evaluation.Odd.Detectors.LiftGramChain
public import SymPlGH.Evaluation.Odd.Detectors.LiftSelfMate

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coordinates of the square of the probe from coordinates of the two letters of `D` (Lemma 15.16)

Lemma 15.16, the construction of the lift: `P_B` passes the S-host and the seed cables, so in the
representative of the probe it induces a projection by acting on the probe in the middle, which is `1_M` tensored
with a projection on the lifted word, actual by the contraction rule; the curry square and the left action
extension carry it through `b` and `χ`, and its part at `p` is `pF(P_B B)` in the seed gauge.

* `Passage.tensorLeft_ofUnit_map`, `Passage.powerTwo_comm`: the passage of `P (P 𝟙)` through a letter is the cable
  over `P P` of the passage of `P`, so a map of `P P` passing the cable passes it on `P (P 𝟙)`;
* `FrobeniusProbe.pairPower g`: the descent of a map `g` of the two letters of `D`, read on `P (P 𝟙)`, with its
  composition, adjoint, actuality, unit, cup and product laws;
* `PairCode`: coordinates of the two letters of the probe `D` by matrices on `Y × Y` (maps passing the S-host,
  multiplicative, with adjoints, actual on a class of matrices, unital, carrying the reversed transpose to the mate
  under the nested cup of `D D`, the COPY sandwich to the sandwich by the product of `D`);
* `PairCode.powerCoordinates`: **coordinates of the square of the probe of a shore on the wire** (`ProbeCoordinates`,
  `n = 2`; the left chain, a mirror chain, any chain of the family of Section 44) on the chain data of words with more
  letters, for a splitting of the actual projections there; `PairCode.product_coordinates`: they carry the COPY
  product to the product of the probe (`ProductCoordinates`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Matrix

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The passage of `P (P 𝟙)` through a letter** is the cable over `P P` of the passage of `P`. -/
theorem tensorLeft_ofUnit_map {P Z : C} (p : Passage d P Z) :
    (p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map =
      ((P ◁ (ρ_ P).hom) ▷ Z) ≫ passCable p.map p.map ≫ (Z ◁ (P ◁ (ρ_ P).inv)) := by
  have hr : p.map ▷ 𝟙_ C = (ρ_ (P ⊗ Z)).hom ≫ p.map ≫ (ρ_ (Z ⊗ P)).inv := by
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [Passage.tensorLeft, Passage.ofUnit]
  rw [hr]
  unfold passCable
  monoidal

/-- **A map of `P P` passing the cable of a passage passes the passage of `P (P 𝟙)`.** -/
theorem powerTwo_comm {P Z : C} (p : Passage d P Z) {G : P ⊗ P ⟶ P ⊗ P}
    (h : (G ▷ Z) ≫ passCable p.map p.map = passCable p.map p.map ≫ (Z ◁ G)) :
    (((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)) ▷ Z) ≫ (p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map =
      (p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map ≫ (Z ◁ ((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv))) := by
  rw [tensorLeft_ofUnit_map]
  have e1 : (P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  calc (((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)) ▷ Z) ≫ ((P ◁ (ρ_ P).hom) ▷ Z) ≫ passCable p.map p.map ≫
        (Z ◁ (P ◁ (ρ_ P).inv))
      = ((P ◁ (ρ_ P).hom) ▷ Z) ≫ ((G ▷ Z) ≫ passCable p.map p.map) ≫ (Z ◁ (P ◁ (ρ_ P).inv)) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← MonoidalCategory.comp_whiskerRight_assoc (P ◁ (ρ_ P).inv), e1, MonoidalCategory.id_whiskerRight,
          Category.id_comp]
    _ = ((P ◁ (ρ_ P).hom) ▷ Z) ≫ passCable p.map p.map ≫ (Z ◁ (P ◁ (ρ_ P).inv)) ≫
          (Z ◁ ((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv))) := by
        rw [h]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc Z (P ◁ (ρ_ P).inv), e1, MonoidalCategory.whiskerLeft_id,
          Category.id_comp]
    _ = _ := by simp only [Category.assoc]

/-- Interchange of a map of `P P` read on `P (P 𝟙)` with a pair of right unitors. -/
theorem tensor_powerMap_whiskerRight {P : C} (G : P ⊗ P ⟶ P ⊗ P) :
    ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) ≫ (((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)) ▷ (P ⊗ (P ⊗ 𝟙_ C))) =
      (G ▷ (P ⊗ P)) ≫ ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) := by
  have e1 : (P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have hfF : (P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv) = G ≫ (P ◁ (ρ_ P).inv) := by
    rw [← Category.assoc, e1, Category.id_comp]
  calc ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) ≫ (((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)) ▷ (P ⊗ (P ⊗ 𝟙_ C)))
      = ((P ⊗ P) ◁ (P ◁ (ρ_ P).inv)) ≫
          (((P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)) ▷ (P ⊗ (P ⊗ 𝟙_ C))) := by
        rw [MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    _ = ((P ⊗ P) ◁ (P ◁ (ρ_ P).inv)) ≫ (G ▷ (P ⊗ (P ⊗ 𝟙_ C))) ≫ ((P ◁ (ρ_ P).inv) ▷ (P ⊗ (P ⊗ 𝟙_ C))) := by
        rw [hfF, MonoidalCategory.comp_whiskerRight]
    _ = (G ▷ (P ⊗ P)) ≫ ((P ⊗ P) ◁ (P ◁ (ρ_ P).inv)) ≫ ((P ◁ (ρ_ P).inv) ▷ (P ⊗ (P ⊗ 𝟙_ C))) := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by rw [MonoidalCategory.tensorHom_def']

/-- Interchange of a map of `P P` read on `P (P 𝟙)` with a pair of right unitors, on the right letter. -/
theorem tensor_powerMap_whiskerLeft {P : C} (G : P ⊗ P ⟶ P ⊗ P) :
    ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) ≫ ((P ⊗ (P ⊗ 𝟙_ C)) ◁ ((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv))) =
      ((P ⊗ P) ◁ G) ≫ ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) := by
  have e1 : (P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have hfF : (P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv) = G ≫ (P ◁ (ρ_ P).inv) := by
    rw [← Category.assoc, e1, Category.id_comp]
  calc ((P ◁ (ρ_ P).inv) ⊗ₘ (P ◁ (ρ_ P).inv)) ≫ ((P ⊗ (P ⊗ 𝟙_ C)) ◁ ((P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv)))
      = ((P ◁ (ρ_ P).inv) ▷ (P ⊗ P)) ≫
          ((P ⊗ (P ⊗ 𝟙_ C)) ◁ ((P ◁ (ρ_ P).inv) ≫ (P ◁ (ρ_ P).hom) ≫ G ≫ (P ◁ (ρ_ P).inv))) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    _ = ((P ◁ (ρ_ P).inv) ▷ (P ⊗ P)) ≫ ((P ⊗ (P ⊗ 𝟙_ C)) ◁ G) ≫ ((P ⊗ (P ⊗ 𝟙_ C)) ◁ (P ◁ (ρ_ P).inv)) := by
        rw [hfF, MonoidalCategory.whiskerLeft_comp]
    _ = ((P ⊗ P) ◁ G) ≫ ((P ◁ (ρ_ P).inv) ▷ (P ⊗ P)) ≫ ((P ⊗ (P ⊗ 𝟙_ C)) ◁ (P ◁ (ρ_ P).inv)) := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by rw [MonoidalCategory.tensorHom_def]

end Generic

namespace FrobeniusPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The descent of a map of the two letters of `D`, read on `P (P 𝟙)`.** -/
def pairPower (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) : X.P ⊗ (X.P ⊗ 𝟙_ C) ⟶ X.P ⊗ (X.P ⊗ 𝟙_ C) :=
  (X.P ◁ (ρ_ X.P).hom) ≫ X.descend₂ (X.letters₂ g) ≫ (X.P ◁ (ρ_ X.P).inv)

/-- The coordinates of the square of the probe are multiplicative on maps commuting with the host. -/
theorem pairPower_comp (he : A.EvNorm) {g g' : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) (hg' : X.HostComm₂ g') :
    pairPower X (g ≫ g') = pairPower X g ≫ pairPower X g' := by
  have e1 : (X.P ◁ (ρ_ X.P).inv) ≫ (X.P ◁ (ρ_ X.P).hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  have hG : X.ActComm₂ (X.letters₂ g) := X.actComm₂_of_hostComm₂ hg
  have hG' : X.ActComm₂ (X.letters₂ g') := X.actComm₂_of_hostComm₂ hg'
  simp only [pairPower, X.letters₂_comp, X.descend₂_comp he hG hG', Category.assoc]
  rw [reassoc_of% e1]

/-- For a normalized evaluation, the square coordinates of the identity are the identity. -/
theorem pairPower_id (he : A.EvNorm) : pairPower X (𝟙 _) = 𝟙 _ := by
  rw [pairPower, X.letters₂_id, X.descend₂_id he, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]

/-- The coordinates of the square of the probe commute with adjoints. -/
theorem pairPower_adjoint (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj}
    (hg : X.HostComm₂ g) : pairPower X (d.adjoint g) = d.adjoint (pairPower X g) := by
  have hG : X.ActComm₂ (X.letters₂ g) := X.actComm₂_of_hostComm₂ hg
  have hG' : X.ActComm₂ (d.adjoint (X.letters₂ g)) := by
    rw [← X.letters₂_adjoint]; exact X.actComm₂_of_hostComm₂ (X.hostComm₂_adjoint hg)
  have r : d.adjoint (ρ_ X.P).inv = (ρ_ X.P).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  simp only [pairPower, X.letters₂_adjoint, X.descend₂_adjoint he hG hG', d.adjoint_comp, d.adjoint_whiskerLeft,
    d.adjoint_rightUnitor, r, Category.assoc]

/-- The coordinates of the square of the probe of an actual map are actual. -/
theorem pairPower_actual (act : ActualClass d) (hc : X.c.map ∈ act.actual) (hev : A.ev ∈ act.actual)
    (hι : X.ι ∈ act.actual) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : g ∈ act.actual) :
    pairPower X g ∈ act.actual := by
  have h := X.descend₂_actual act hc hev hι hg
  unfold pairPower
  actual_close act

/-- The square coordinates are homogeneous. -/
theorem pairPower_smul (c : ℂ) (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    pairPower X (c • g) = c • pairPower X g := by
  simp only [pairPower, X.letters₂_smul, X.descend₂_smul, Linear.smul_comp, Linear.comp_smul]

/-- The square coordinates of zero are zero. -/
theorem pairPower_zero : pairPower X 0 = 0 := by
  simp only [pairPower, X.descend₂_zero, Limits.zero_comp, Limits.comp_zero]

/-- The tensor of the units of `P (P 𝟙)`, read on `P P`. -/
theorem unitPowTwo_eq :
    ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫ (X.P ◁ (ρ_ X.P).hom) =
      (λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP) := by
  monoidal

/-- **The descended map fixes the tensor of the units of `P (P 𝟙)`** when `g` fixes that of `D D`. -/
theorem unit_pairPower (he : A.EvNorm) {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    (h : (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit) ≫ g = (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit)) :
    ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫ pairPower X g =
      (λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C)))) := by
  have e2 : (X.P ◁ (ρ_ X.P).hom) ≫ (X.P ◁ (ρ_ X.P).inv) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  have u := X.descend₂_unit he hg h
  calc ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫ pairPower X g
      = ((((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫ (X.P ◁ (ρ_ X.P).hom)) ≫
          X.descend₂ (X.letters₂ g)) ≫ (X.P ◁ (ρ_ X.P).inv) := by
        simp only [pairPower, Category.assoc]
    _ = (((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP)) ≫ X.descend₂ (X.letters₂ g)) ≫ (X.P ◁ (ρ_ X.P).inv) := by
        rw [unitPowTwo_eq X]
    _ = ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ X.unitP)) ≫ (X.P ◁ (ρ_ X.P).inv) := by
        rw [Category.assoc ((λ_ (𝟙_ C)).inv), u]
    _ = (((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (X.unitP ⊗ₘ 𝟙 (𝟙_ C))))) ≫
          (X.P ◁ (ρ_ X.P).hom)) ≫ (X.P ◁ (ρ_ X.P).inv) := by
        rw [unitPowTwo_eq X]
    _ = _ := by rw [Category.assoc, e2, Category.comp_id]

/-- The nested cup of `P P`, read on `P (P 𝟙)`. -/
def cupPow : 𝟙_ C ⟶ (X.P ⊗ (X.P ⊗ 𝟙_ C)) ⊗ (X.P ⊗ (X.P ⊗ 𝟙_ C)) :=
  nestCup X.cupP X.cupP ≫ ((X.P ◁ (ρ_ X.P).inv) ⊗ₘ (X.P ◁ (ρ_ X.P).inv))

/-- **Mates under the nested cup of `D D` descend to mates under the cup of `P (P 𝟙)`.** -/
theorem cup_pairPower (he : A.EvNorm) {g g' : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g)
    (hg' : X.HostComm₂ g')
    (h : nestCup X.cupD X.cupD ≫ (g ▷ (X.DF.obj ⊗ X.DF.obj)) =
      nestCup X.cupD X.cupD ≫ ((X.DF.obj ⊗ X.DF.obj) ◁ g')) :
    cupPow X ≫ (pairPower X g ▷ _) = cupPow X ≫ (_ ◁ pairPower X g') := by
  unfold cupPow pairPower
  rw [Category.assoc, tensor_powerMap_whiskerRight, Category.assoc, tensor_powerMap_whiskerLeft,
    ← Category.assoc, X.descend₂_cup he hg hg' h, Category.assoc]

/-- The square end of the descended map: `(1 ⊗ ρ^{-1}) pairPower g (1 ⊗ ρ) = descend₂ (g ⊗ 1_M)`. -/
theorem squareEnd_pairPower (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    (X.P ◁ (ρ_ X.P).inv) ≫ pairPower X g ≫ (X.P ◁ (ρ_ X.P).hom) = X.descend₂ (X.letters₂ g) := by
  have e1 : (X.P ◁ (ρ_ X.P).inv) ≫ (X.P ◁ (ρ_ X.P).hom) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  simp only [pairPower, Category.assoc, reassoc_of% e1, e1, Category.comp_id]

end FrobeniusPair

section Code

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Coordinates of the two letters of the probe** (the construction of the lift in Lemma 15.16): matrices on
`Y × Y` in a class
`natural`, read as maps of `D D` passing the S-host; the reading is multiplicative, carries adjoints, scalars and the
unit, is actual on a class `bank` of matrices, fixes the tensor of the units when the matrix fixes the vector of ones,
carries the transpose with the two letters exchanged to the mate under the nested cup of `D D`, and the COPY sandwich
`(1 ⊗ m^*)(Q ⊗ 1)(1 ⊗ m)` to the sandwich by the product of `D`; the class is closed under these operations. -/
structure PairCode {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)
    (act : ActualClass d) (Y : Type) [Fintype Y] [DecidableEq Y] where
  natural : Matrix (Y × Y) (Y × Y) ℂ → Prop
  bank : Matrix (Y × Y) (Y × Y) ℂ → Prop
  map : ∀ Q, natural Q → (X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj)
  host : ∀ Q (h : natural Q), X.HostComm₂ (map Q h)
  natural_mul : ∀ Q R, natural Q → natural R → natural (Q * R)
  map_mul : ∀ Q R (hQ : natural Q) (hR : natural R),
    map (Q * R) (natural_mul Q R hQ hR) = map R hR ≫ map Q hQ
  natural_adjoint : ∀ Q, natural Q → natural Qᴴ
  map_adjoint : ∀ Q (h : natural Q), map Qᴴ (natural_adjoint Q h) = d.adjoint (map Q h)
  map_actual : ∀ Q (h : natural Q), bank Q → map Q h ∈ act.actual
  map_unit : ∀ Q (h : natural Q), Q *ᵥ (fun _ => 1) = (fun _ => 1) →
    (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit) ≫ map Q h = (λ_ (𝟙_ C)).inv ≫ (X.DF.unit ⊗ₘ X.DF.unit)
  natural_transpose : ∀ Q, natural Q → natural ((Qᵀ).submatrix (Equiv.prodComm Y Y) (Equiv.prodComm Y Y))
  map_cup : ∀ Q (h : natural Q), nestCup X.cupD X.cupD ≫ (map Q h ▷ (X.DF.obj ⊗ X.DF.obj)) =
    nestCup X.cupD X.cupD ≫ ((X.DF.obj ⊗ X.DF.obj) ◁ map _ (natural_transpose Q h))
  natural_one : natural 1
  map_one : map 1 natural_one = 𝟙 _
  smul_natural : ∀ (c : ℂ) Q, natural Q → natural (c • Q)
  natural_of_smul : ∀ (c : ℂ) Q, c ≠ 0 → natural (c • Q) → natural Q
  map_smul : ∀ (c : ℂ) Q (h : natural Q), map (c • Q) (smul_natural c Q h) = c • map Q h
  natural_copy : ∀ Q, natural Q → natural (copySandwich Q)
  map_copy : ∀ Q (h : natural Q), (X.DF.obj ◁ d.adjoint X.DF.mul) ≫ (α_ _ _ _).inv ≫ (map Q h ▷ X.DF.obj) ≫
    (α_ _ _ _).hom ≫ (X.DF.obj ◁ X.DF.mul) = map (copySandwich Q) (natural_copy Q h)

/-- **The Frobenius cup of `P (P 𝟙)`** (`ChainData.ProbeSide.chainCup`) is the nested Frobenius cup of `P P` read on
`P (P 𝟙)`. -/
theorem chainCup_two_eq' {act : ActualClass d} {D : ChainData d act} (s : D.ProbeSide) :
    s.chainCup 2 = nestCup (s.probe.unit ≫ d.adjoint s.probe.mul) (s.probe.unit ≫ d.adjoint s.probe.mul) ≫
      ((s.probe.obj ◁ (ρ_ s.probe.obj).inv) ⊗ₘ (s.probe.obj ◁ (ρ_ s.probe.obj).inv)) := by
  simp only [ChainData.ProbeSide.chainCup, ChainData.ProbeSide.cupRev, ChainData.ProbeSide.revIso,
    ChainData.ProbeSide.powShift]
  dsimp only [ChainData.ProbeSide.power, ChainData.ProbeSide.revPower]
  simp only [Iso.trans_hom, MonoidalCategory.whiskerRightIso_hom, MonoidalCategory.whiskerLeftIso_hom, Iso.refl_hom,
    Iso.symm_hom, nestCup]
  monoidal

variable {act : ActualClass d} (I : SupportPairInputs d act) {ho hp : ℕ} {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)}
  {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}

end Code

section Inl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C}


/-- The inclusion into words with more letters preserves tensor products. -/
theorem inlHom_tensorHom' {u w x y : Words B} (f : u ⟶ w) (g : x ⟶ y) :
    inlHom (B' := B') (f ⊗ₘ g) =
      @MonoidalCategoryStruct.tensorHom (Words (Sum.elim B B')) _ _ (inlWord u) (inlWord w) (inlWord x)
        (inlWord y) (inlHom f) (inlHom g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, inlHom_comp, inlHom_whiskerRight,
    inlHom_whiskerLeft]
  rfl

/-- The passage of `P (P 𝟙)` on the words with more letters is the image of the passage on the words. -/
theorem inlHom_tensorLeft_ofUnit {P Z : Words B} (p : Passage (dagger B d) P Z) :
    ((passageInl (B' := B') p).tensorLeft ((passageInl (B' := B') p).tensorLeft
      (Passage.ofUnit (d := dagger (Sum.elim B B') d) (inlWord Z : Words (Sum.elim B B'))))).map =
      inlHom (B' := B') ((p.tensorLeft (p.tensorLeft (Passage.ofUnit Z))).map) := by
  simp only [Passage.tensorLeft, Passage.ofUnit, passageInl, inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight,
    inlHom_associator_hom, inlHom_associator_inv, inlHom_leftUnitor_hom, inlHom_rightUnitor_inv]
  rfl

/-- Nested cups on the words with more letters are the images of nested cups. -/
theorem inlHom_nestCup {X₁ Y₁ X₂ Y₂ : Words B} (η₁ : 𝟙_ (Words B) ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ (Words B) ⟶ X₂ ⊗ Y₂) :
    inlHom (B' := B') (nestCup η₁ η₂) =
      nestCup (C := Words (Sum.elim B B')) (X₁ := inlWord X₁) (Y₁ := inlWord Y₁) (X₂ := inlWord X₂)
        (Y₂ := inlWord Y₂) (inlHom (B' := B') η₁) (inlHom (B' := B') η₂) := by
  unfold nestCup
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_leftUnitor_inv, inlHom_associator_hom,
    inlHom_associator_inv]
  rfl

variable {act : ActualClass (dagger B d)} {I : SupportPairInputs (dagger B d) act} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ (Words B) ⟶ 𝟙_ (Words B))} {opp : Fin hp → (𝟙_ (Words B) ⟶ 𝟙_ (Words B))}
  {S : ShoreData act I.Wi I.dim own opp} {Y : Type} [Fintype Y] [DecidableEq Y]
  (K : PairCode S.X act Y) (act' : ActualClass (dagger (Sum.elim B B') d))
  (hact : ∀ {u w : Words B} (f : u ⟶ w), f ∈ act.actual → inlHom (B' := B') f ∈ act'.actual)
  (finite' : ActualFiniteRays act')

include K in
/-- The square unit power of the included side is the inclusion of the two-fold tensor of the unit
    `unitP`. -/
theorem inl_unitPow_two :
    ((I.sideOf S).inl act' hact finite').unitPow 2 = inlHom (B' := B')
      ((λ_ (𝟙_ (Words B))).inv ≫ (S.X.unitP ⊗ₘ ((λ_ (𝟙_ (Words B))).inv ≫
        (S.X.unitP ⊗ₘ 𝟙 (𝟙_ (Words B)))))) := by
  rw [inlHom_comp, inlHom_tensorHom', inlHom_comp, inlHom_tensorHom', inlHom_leftUnitor_inv, inlHom_id]
  rfl

include K in
/-- **The Frobenius cup of the square** on the words with more letters is the image of the nested cup of `P P`. -/
theorem inl_chainCup_two :
    ((I.sideOf S).inl act' hact finite').chainCup 2 = inlHom (B' := B') (FrobeniusPair.cupPow S.X) := by
  rw [chainCup_two_eq']
  unfold FrobeniusPair.cupPow EndAlgebra.FrobeniusProbe.cupP
  simp only [inlHom_comp, inlHom_nestCup, inlHom_tensorHom', inlHom_whiskerLeft, inlHom_rightUnitor_inv,
    inlHom_adjoint]
  rfl

namespace PairCode

/-- **The map of the square of the probe of a natural matrix** on the words with more letters: the descent of its map
of `D D`, read on `P (P 𝟙)`. -/
def pairMap (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) :
    ((I.sideOf S).inl act' hact finite').power 2 ⟶ ((I.sideOf S).inl act' hact finite').power 2 :=
  inlHom (B' := B') (FrobeniusPair.pairPower S.X (K.map Q h))

/-- The pair map of a product is the composite. -/
theorem pairMap_mul (Q R : Matrix (Y × Y) (Y × Y) ℂ) (hQ : K.natural Q) (hR : K.natural R) :
    K.pairMap act' hact finite' (Q * R) (K.natural_mul Q R hQ hR) =
      K.pairMap act' hact finite' R hR ≫ K.pairMap act' hact finite' Q hQ := by
  have e := congrArg (inlHom (B' := B'))
    (show FrobeniusPair.pairPower S.X (K.map (Q * R) (K.natural_mul Q R hQ hR)) =
        FrobeniusPair.pairPower S.X (K.map R hR) ≫ FrobeniusPair.pairPower S.X (K.map Q hQ) by
      rw [K.map_mul Q R hQ hR, FrobeniusPair.pairPower_comp S.X S.he (K.host R hR) (K.host Q hQ)])
  rw [inlHom_comp] at e
  exact e

/-- The pair map of an adjoint is the adjoint. -/
theorem pairMap_adjoint (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) :
    K.pairMap act' hact finite' Qᴴ (K.natural_adjoint Q h) =
      (dagger (Sum.elim B B') d).adjoint (K.pairMap act' hact finite' Q h) := by
  have e := congrArg (inlHom (B' := B'))
    (show FrobeniusPair.pairPower S.X (K.map Qᴴ (K.natural_adjoint Q h)) =
        (dagger B d).adjoint (FrobeniusPair.pairPower S.X (K.map Q h)) by
      rw [K.map_adjoint Q h, FrobeniusPair.pairPower_adjoint S.X S.he (K.host Q h)])
  rw [inlHom_adjoint] at e
  exact e

/-- The pair map of a bank matrix is actual. -/
theorem pairMap_actual (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) (hb : K.bank Q) :
    K.pairMap act' hact finite' Q h ∈ act'.actual :=
  hact _ (FrobeniusPair.pairPower_actual S.X act S.c_actual S.ev_actual S.ι_actual
    (K.map_actual Q h hb))

/-- The pair map passes the power passages of the probe. -/
theorem pairMap_passes (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) (c : Bool) :
    (K.pairMap act' hact finite' Q h ▷ (I.chainData.inl act' hact finite').letter c) ≫
        (((I.sideOf S).inl act' hact finite').powerPassage c 2).map =
      (((I.sideOf S).inl act' hact finite').powerPassage c 2).map ≫
        ((I.chainData.inl act' hact finite').letter c ◁ K.pairMap act' hact finite' Q h) := by
  cases c
  · have e := congrArg (inlHom (B' := B'))
      (powerTwo_comm S.chainPassage (S.pair_chain_comm (K.host Q h)))
    rw [inlHom_comp, inlHom_comp, inlHom_whiskerRight, inlHom_whiskerLeft, ← inlHom_tensorLeft_ofUnit] at e
    exact e
  · have e := congrArg (inlHom (B' := B'))
      (powerTwo_comm S.matePassage (S.pair_mate_comm (K.host Q h)))
    rw [inlHom_comp, inlHom_comp, inlHom_whiskerRight, inlHom_whiskerLeft, ← inlHom_tensorLeft_ofUnit] at e
    exact e

/-- The pair map of a matrix fixing the all-ones vector fixes the unit power. -/
theorem pairMap_unit (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) (fix : Q *ᵥ (fun _ => 1) = (fun _ => 1)) :
    ((I.sideOf S).inl act' hact finite').unitPow 2 ≫ K.pairMap act' hact finite' Q h =
      ((I.sideOf S).inl act' hact finite').unitPow 2 := by
  rw [inl_unitPow_two K]
  have e := congrArg (inlHom (B' := B'))
    (FrobeniusPair.unit_pairPower S.X S.he (K.host Q h) (K.map_unit Q h fix))
  rw [inlHom_comp] at e
  exact e

/-- The pair map passes the included cup. -/
theorem pairMap_cup (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) :
    inlHom (B' := B') (FrobeniusPair.cupPow S.X) ≫ (K.pairMap act' hact finite' Q h ▷ _) =
      inlHom (B' := B') (FrobeniusPair.cupPow S.X) ≫
        (_ ◁ K.pairMap act' hact finite' _ (K.natural_transpose Q h)) := by
  have e := congrArg (inlHom (B' := B'))
    (FrobeniusPair.cup_pairPower S.X S.he (K.host Q h) (K.host _ (K.natural_transpose Q h))
      (K.map_cup Q h))
  rw [inlHom_comp, inlHom_comp, inlHom_whiskerRight, inlHom_whiskerLeft] at e
  exact e

/-- The pair map of the identity is the identity. -/
theorem pairMap_one : K.pairMap act' hact finite' 1 K.natural_one = 𝟙 _ := by
  have e := congrArg (inlHom (B' := B'))
    (show FrobeniusPair.pairPower S.X (K.map 1 K.natural_one) = 𝟙 _ by
      rw [K.map_one, FrobeniusPair.pairPower_id S.X S.he])
  rw [inlHom_id] at e
  exact e

/-- The pair map is homogeneous. -/
theorem pairMap_smul (c : ℂ) (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) :
    K.pairMap act' hact finite' (c • Q) (K.smul_natural c Q h) = c • K.pairMap act' hact finite' Q h := by
  have e := congrArg (inlHom (B' := B'))
    (show FrobeniusPair.pairPower S.X (K.map (c • Q) (K.smul_natural c Q h)) =
        c • FrobeniusPair.pairPower S.X (K.map Q h) by
      rw [K.map_smul c Q h, FrobeniusPair.pairPower_smul])
  have s : inlHom (B' := B') (c • FrobeniusPair.pairPower S.X (K.map Q h)) =
      c • inlHom (B' := B') (FrobeniusPair.pairPower S.X (K.map Q h)) :=
    (inlHomₗ (B' := B') _ _).map_smul c _
  rw [s] at e
  exact e

/-- The map of a natural matrix depends only on the matrix. -/
theorem map_congr {Q₁ Q₂ : Matrix (Y × Y) (Y × Y) ℂ} (e : Q₁ = Q₂) (h₁ : K.natural Q₁) (h₂ : K.natural Q₂) :
    K.map Q₁ h₁ = K.map Q₂ h₂ := by
  subst e; rfl

/-- The pair map of zero is zero. -/
theorem pairMap_eq_zero_of_zero (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) (hQ : Q = 0) :
    K.pairMap act' hact finite' Q h = 0 := by
  have h0 : K.natural 0 := hQ ▸ h
  have m0 : K.map Q h = 0 := by
    calc K.map Q h = K.map ((0 : ℂ) • (0 : Matrix (Y × Y) (Y × Y) ℂ)) (K.smul_natural 0 0 h0) :=
          K.map_congr (hQ.trans (zero_smul ℂ _).symm) _ _
      _ = (0 : ℂ) • K.map 0 h0 := K.map_smul 0 0 h0
      _ = 0 := zero_smul ℂ _
  unfold pairMap
  rw [m0, FrobeniusPair.pairPower_zero, inlHom_zero]
  rfl

/-- The pair map in the product form of the probe. -/
theorem pairMap_product (Q : Matrix (Y × Y) (Y × Y) ℂ) (h : K.natural Q) :
    (((I.sideOf S).inl act' hact finite').probe.obj ◁
        (dagger (Sum.elim B B') d).adjoint ((I.sideOf S).inl act' hact finite').probe.mul) ≫
      (α_ _ _ _).inv ≫ (((I.sideOf S).inl act' hact finite').squareEnd (K.pairMap act' hact finite' Q h) ▷
        ((I.sideOf S).inl act' hact finite').probe.obj) ≫ (α_ _ _ _).hom ≫
      (((I.sideOf S).inl act' hact finite').probe.obj ◁
        ((I.sideOf S).inl act' hact finite').probe.mul) =
      ((I.sideOf S).inl act' hact finite').squareEnd (K.pairMap act' hact finite' _ (K.natural_copy Q h)) := by
  have e := congrArg (inlHom (B' := B'))
    (show (S.X.P ◁ (dagger B d).adjoint S.X.mulP) ≫ (α_ _ _ _).inv ≫
        (((S.X.P ◁ (ρ_ S.X.P).inv) ≫ FrobeniusPair.pairPower S.X (K.map Q h) ≫
          (S.X.P ◁ (ρ_ S.X.P).hom)) ▷ S.X.P) ≫ (α_ _ _ _).hom ≫ (S.X.P ◁ S.X.mulP) =
        (S.X.P ◁ (ρ_ S.X.P).inv) ≫
          FrobeniusPair.pairPower S.X (K.map _ (K.natural_copy Q h)) ≫ (S.X.P ◁ (ρ_ S.X.P).hom) by
      rw [FrobeniusPair.squareEnd_pairPower, FrobeniusPair.squareEnd_pairPower]
      exact S.X.descend₂_product S.he (K.host Q h) (K.host _ (K.natural_copy Q h)) (K.map_copy Q h))
  simp only [inlHom_comp, inlHom_whiskerLeft, inlHom_whiskerRight, inlHom_adjoint, inlHom_associator_hom,
    inlHom_associator_inv, inlHom_rightUnitor_inv, inlHom_rightUnitor_hom] at e
  exact e

open Classical in
/-- **Coordinates of the square of the probe of a shore on the wire** (the construction of the lift in Lemma 15.16;
`ProbeCoordinates`, `n = 2`) on the words with more letters, from coordinates of the two letters of its `D` and a
splitting of the actual projections: a natural matrix `Q` acts by the descent of its map of `D D`, read on
`P (P 𝟙)`. -/
def powerCoordinates
    (split : ∀ P : ((I.sideOf S).inl act' hact finite').power 2 ⟶
        ((I.sideOf S).inl act' hact finite').power 2,
      P ∈ act'.actual → P ≫ P = P → (dagger (Sum.elim B B') d).adjoint P = P → RangeSplit (act := act') P) :
    ProbeCoordinates ((I.sideOf S).inl act' hact finite') 2 (Y × Y) where
  natural := K.natural
  bank := K.bank
  map Q := if h : K.natural Q then K.pairMap act' hact finite' Q h else 0
  map_mul Q R hQ hR := by
    rw [dite_eq_left (K.natural_mul Q R hQ hR), dite_eq_left hQ, dite_eq_left hR]
    exact K.pairMap_mul act' hact finite' Q R hQ hR
  map_adjoint Q h := by
    rw [dite_eq_left (K.natural_adjoint Q h), dite_eq_left h]
    exact K.pairMap_adjoint act' hact finite' Q h
  map_actual Q h hb := by
    rw [dite_eq_left h]
    exact K.pairMap_actual act' hact finite' Q h hb
  passes Q h c := by
    rw [dite_eq_left h]
    exact K.pairMap_passes act' hact finite' Q h c
  unit Q h fix := by
    rw [dite_eq_left h]
    exact K.pairMap_unit act' hact finite' Q h fix
  rev := Equiv.prodComm Y Y
  cup := ((I.sideOf S).inl act' hact finite').chainCup 2
  cup_transpose Q h := by
    rw [dite_eq_left h, dite_eq_left (K.natural_transpose Q h), inl_chainCup_two K]
    exact K.pairMap_cup act' hact finite' Q h
  split := split

open Classical in
/-- **The coordinates of the square carry the COPY product to the product of the probe** (`ProductCoordinates`). -/
theorem product_coordinates
    (split : ∀ P : ((I.sideOf S).inl act' hact finite').power 2 ⟶
        ((I.sideOf S).inl act' hact finite').power 2,
      P ∈ act'.actual → P ≫ P = P → (dagger (Sum.elim B B') d).adjoint P = P → RangeSplit (act := act') P) :
    ProductCoordinates (K.powerCoordinates act' hact finite' split) where
  map_one := by
    change (if h : K.natural 1 then K.pairMap act' hact finite' 1 h else 0) = 𝟙 _
    rw [dite_eq_left K.natural_one]
    exact K.pairMap_one act' hact finite'
  map_smul c Q := by
    change (if h : K.natural (c • Q) then K.pairMap act' hact finite' (c • Q) h else 0) =
      c • (if h : K.natural Q then K.pairMap act' hact finite' Q h else 0)
    by_cases hQ : K.natural Q
    · rw [dite_eq_left (K.smul_natural c Q hQ), dite_eq_left hQ]
      exact K.pairMap_smul act' hact finite' c Q hQ
    · rw [dite_eq_right hQ, smul_zero]
      by_cases hc : c = 0
      · by_cases h0 : K.natural (c • Q)
        · rw [dite_eq_left h0]
          exact K.pairMap_eq_zero_of_zero act' hact finite' (c • Q) h0 (by rw [hc, zero_smul])
        · rw [dite_eq_right h0]
      · rw [dite_eq_right (fun h => hQ (K.natural_of_smul c Q hc h))]
  product Q h := by
    have h' : K.natural Q := h
    change _ = ((I.sideOf S).inl act' hact finite').squareEnd
      (if h : K.natural (copySandwich Q) then K.pairMap act' hact finite' _ h else 0)
    rw [dite_eq_left (K.natural_copy Q h')]
    change _ ≫ _ ≫ (((I.sideOf S).inl act' hact finite').squareEnd
      (if h : K.natural Q then K.pairMap act' hact finite' Q h else 0) ▷ _) ≫ _ = _
    rw [dite_eq_left h']
    exact K.pairMap_product act' hact finite' Q h'

end PairCode

end Inl

end SymPlGH.Evaluation.Odd.Detectors
