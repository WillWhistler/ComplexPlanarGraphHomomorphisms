module

public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent

@[expose] public section

attribute [local simp] Function.swap

/-!
# The descent of maps of two letters of the probe (Lemma 15.16)

See Lemma 15.16 and its proof (the lift of `P_B B` for a word `B`, here of two letters, the
range of the projection `P_B` induces on the word `P P`; the construction of `X`: `P_B` passes the S-host
and the seed cables and acts on the probe in the middle of the representative of Lemma 15.16), with
Lemma 15.16.

At a descended probe `X` (`FrobeniusProbe`) with `d d^* = 1`:

* `split₂ : M (P P) → D (D M)`, the Morita factor of two letters (`χ^*` twice; `splitT` of `DescendedProduct`):
  unitary (`split₂_unitary`) and `E`-linear for the action `act₂` of `E` transported through both letters
  (`split₂_linear`, `split₂Adj_linear`);
* `hostCable₂`, the host passage cabled through `D D` (unitary), `HostComm₂ g` for a map `g` of the two
  letters commuting with it (closed under composition, identities and adjoints); `act₂_eq` writes `act₂`
  through `hostCable₂`, and `actComm₂_of_hostComm₂` gives the commutation with `act₂` of
  `letters₂ g = g ⊗ 1_M`;
* `descend₂ G := cancel (split₂ G split₂^*)` for `G` commuting with `act₂` (`ActComm₂`):
  `1_M ⊗ descend₂ G = split₂ G split₂^*`, multiplicative, unital and preserving adjoints.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The two-letter Morita factor** `M (P P) → D (D M)`: `χ^*` on the first letter, then on the second
(`splitT` of `DescendedProduct`, with explicit objects). -/
def split₂ : A.M ⊗ (X.P ⊗ X.P) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M) :=
  (α_ A.M X.P X.P).inv ≫ (d.adjoint X.chiL ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom ≫
    (X.DF.obj ◁ d.adjoint X.chiL)

/-- The action of `E` on `D (D M)` transported through both letters by the host passage. -/
def act₂ : (A.M ⊗ A.Md) ⊗ (X.DF.obj ⊗ (X.DF.obj ⊗ A.M)) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M) :=
  transportRaw X.c (transportRaw X.c A.wireAct)

/-- The two-letter splitting comparison is unitary. -/
theorem split₂_unitary :
    X.split₂ ≫ d.adjoint X.split₂ = 𝟙 _ ∧ d.adjoint X.split₂ ≫ X.split₂ = 𝟙 _ := by
  have u := X.chiL_unitary
  have adj2 : d.adjoint X.split₂ = (X.DF.obj ◁ X.chiL) ≫ (α_ X.DF.obj A.M X.P).inv ≫
      (X.chiL ▷ X.P) ≫ (α_ A.M X.P X.P).hom := by
    simp only [split₂, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_associator,
      adjoint_associator_inv, d.adjoint_adjoint, Category.assoc]
  rw [adj2]
  constructor
  · simp only [split₂, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, u.2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, u.2, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
  · simp only [split₂, Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, u.1, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, u.1, MonoidalCategory.whiskerLeft_id]

/-- **The two-letter Morita factor is `E`-linear** (from `split_linear` and the transport of `χ^*`). -/
theorem split₂_linear : wireOn (X.P ⊗ X.P) ≫ X.split₂ = ((A.M ⊗ A.Md) ◁ X.split₂) ≫ X.act₂ := by
  have s1 : ((A.M ⊗ A.Md) ◁ ((α_ A.M X.P X.P).inv ≫ (d.adjoint X.chiL ▷ X.P) ≫
      (α_ X.DF.obj A.M X.P).hom)) ≫ transportRaw X.c (wireOn X.P) =
      wireOn (X.P ⊗ X.P) ≫ (α_ A.M X.P X.P).inv ≫ (d.adjoint X.chiL ▷ X.P) ≫ (α_ X.DF.obj A.M X.P).hom :=
    X.split_linear
  have hg : wireOn X.P ≫ d.adjoint X.chiL =
      ((A.M ⊗ A.Md) ◁ d.adjoint X.chiL) ≫ transportRaw X.c A.wireAct := X.chiAdj_linear.symm
  have s2 := transportRaw_map X.c (wireOn X.P) (transportRaw X.c A.wireAct) (d.adjoint X.chiL) hg
  unfold split₂ act₂
  rw [← reassoc_of% s1, s2]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The adjoint two-letter splitting is linear for the wire actions. -/
theorem split₂Adj_linear :
    X.act₂ ≫ d.adjoint X.split₂ = ((A.M ⊗ A.Md) ◁ d.adjoint X.split₂) ≫ wireOn (X.P ⊗ X.P) := by
  have u := X.split₂_unitary
  have l := X.split₂_linear
  calc X.act₂ ≫ d.adjoint X.split₂
      = ((A.M ⊗ A.Md) ◁ (d.adjoint X.split₂ ≫ X.split₂)) ≫ X.act₂ ≫ d.adjoint X.split₂ := by
        rw [u.2, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ((A.M ⊗ A.Md) ◁ d.adjoint X.split₂) ≫ (((A.M ⊗ A.Md) ◁ X.split₂) ≫ X.act₂) ≫
          d.adjoint X.split₂ := by
        rw [MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = ((A.M ⊗ A.Md) ◁ d.adjoint X.split₂) ≫ wireOn (X.P ⊗ X.P) := by
        rw [← l, Category.assoc, u.1, Category.comp_id]

/-- An endomorphism of `D (D M)` commuting with the action of `E` transported through both letters. -/
def ActComm₂ (G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)) : Prop :=
  X.act₂ ≫ G = ((A.M ⊗ A.Md) ◁ G) ≫ X.act₂

/-- Maps commuting with the action on two letters are closed under composition. -/
theorem actComm₂_comp {G G' : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)}
    (hG : X.ActComm₂ G) (hG' : X.ActComm₂ G') : X.ActComm₂ (G ≫ G') := by
  unfold ActComm₂ at *
  rw [reassoc_of% hG, hG', MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The identity commutes with the action on two letters. -/
theorem actComm₂_id : X.ActComm₂ (𝟙 _) := by
  unfold ActComm₂; simp

/-- **The two-letter descent** (Lemma 15.16, for a word of two letters): the
endomorphism of `P P` whose whiskering by `M` is `split₂ G split₂^*`. -/
def descend₂ (G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)) : X.P ⊗ X.P ⟶ X.P ⊗ X.P :=
  A.cancel (X.split₂ ≫ G ≫ d.adjoint X.split₂)

/-- The conjugate of an action-commuting map by the splitting is linear for the endomorphism
    algebra. -/
theorem descend₂Conj_linear {G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)}
    (hG : X.ActComm₂ G) : A.ELinear (X.split₂ ≫ G ≫ d.adjoint X.split₂) := by
  have key : wireOn (X.P ⊗ X.P) ≫ X.split₂ ≫ G ≫ d.adjoint X.split₂ =
      ((A.M ⊗ A.Md) ◁ (X.split₂ ≫ G ≫ d.adjoint X.split₂)) ≫ wireOn (X.P ⊗ X.P) := by
    unfold ActComm₂ at hG
    rw [reassoc_of% X.split₂_linear, reassoc_of% hG, X.split₂Adj_linear]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  unfold ELinear
  simpa only [wireOn, Category.assoc] using key

/-- For a normalized evaluation, `M ◁ descend₂ G` is `G` conjugated by the two-letter splitting. -/
theorem whiskerLeft_descend₂ (he : A.EvNorm) {G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)}
    (hG : X.ActComm₂ G) : A.M ◁ X.descend₂ G = X.split₂ ≫ G ≫ d.adjoint X.split₂ :=
  (A.eq_whiskerLeft_cancel he _ (X.descend₂Conj_linear hG)).symm

/-- Two-letter descent is multiplicative on maps commuting with the action. -/
theorem descend₂_comp (he : A.EvNorm) {G G' : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)}
    (hG : X.ActComm₂ G) (hG' : X.ActComm₂ G') : X.descend₂ (G ≫ G') = X.descend₂ G ≫ X.descend₂ G' := by
  apply A.whiskerLeft_injective he
  rw [MonoidalCategory.whiskerLeft_comp, X.whiskerLeft_descend₂ he (X.actComm₂_comp hG hG'),
    X.whiskerLeft_descend₂ he hG, X.whiskerLeft_descend₂ he hG']
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint X.split₂) X.split₂, X.split₂_unitary.2, Category.id_comp]

/-- Two-letter descent preserves the identity. -/
theorem descend₂_id (he : A.EvNorm) : X.descend₂ (𝟙 _) = 𝟙 _ := by
  apply A.whiskerLeft_injective he
  rw [X.whiskerLeft_descend₂ he X.actComm₂_id, Category.id_comp, X.split₂_unitary.1,
    MonoidalCategory.whiskerLeft_id]

/-- The host passage cabled through the two letters, `E (D D) → (D D) E`. -/
def hostCable₂ : (A.M ⊗ A.Md) ⊗ (X.DF.obj ⊗ X.DF.obj) ⟶ (X.DF.obj ⊗ X.DF.obj) ⊗ (A.M ⊗ A.Md) :=
  (α_ (A.M ⊗ A.Md) X.DF.obj X.DF.obj).inv ≫ (X.c.map ▷ X.DF.obj) ≫ (α_ X.DF.obj (A.M ⊗ A.Md) X.DF.obj).hom ≫
    (X.DF.obj ◁ X.c.map) ≫ (α_ X.DF.obj X.DF.obj (A.M ⊗ A.Md)).inv

/-- An endomorphism of the two letters commuting with the cabled host passage. -/
def HostComm₂ (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) : Prop :=
  ((A.M ⊗ A.Md) ◁ g) ≫ X.hostCable₂ = X.hostCable₂ ≫ (g ▷ (A.M ⊗ A.Md))

/-- The two-letter host cable is unitary. -/
theorem hostCable₂_unitary :
    X.hostCable₂ ≫ d.adjoint X.hostCable₂ = 𝟙 _ ∧ d.adjoint X.hostCable₂ ≫ X.hostCable₂ = 𝟙 _ := by
  have u1 := X.c.unitary_left
  have u2 := X.c.unitary_right
  have adj : d.adjoint X.hostCable₂ = (α_ X.DF.obj X.DF.obj (A.M ⊗ A.Md)).hom ≫
      (X.DF.obj ◁ d.adjoint X.c.map) ≫ (α_ X.DF.obj (A.M ⊗ A.Md) X.DF.obj).inv ≫
      (d.adjoint X.c.map ▷ X.DF.obj) ≫ (α_ (A.M ⊗ A.Md) X.DF.obj X.DF.obj).hom := by
    simp only [hostCable₂, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_associator, adjoint_associator_inv, Category.assoc]
  rw [adj]
  constructor
  · simp only [hostCable₂, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, u1, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, u1, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
  · simp only [hostCable₂, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, u2, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, u2, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id]

/-- The identity commutes with the host on two letters. -/
theorem hostComm₂_id : X.HostComm₂ (𝟙 _) := by
  unfold HostComm₂; simp

/-- Commutation with the host on two letters is preserved by adjoints. -/
theorem hostComm₂_adjoint {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    X.HostComm₂ (d.adjoint g) := by
  unfold HostComm₂ at *
  have u := X.hostCable₂_unitary
  have h := congrArg d.adjoint hg
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h
  calc ((A.M ⊗ A.Md) ◁ d.adjoint g) ≫ X.hostCable₂
      = (X.hostCable₂ ≫ d.adjoint X.hostCable₂) ≫ ((A.M ⊗ A.Md) ◁ d.adjoint g) ≫ X.hostCable₂ := by
        rw [u.1, Category.id_comp]
    _ = X.hostCable₂ ≫ (d.adjoint X.hostCable₂ ≫ ((A.M ⊗ A.Md) ◁ d.adjoint g)) ≫ X.hostCable₂ := by
        simp only [Category.assoc]
    _ = X.hostCable₂ ≫ ((d.adjoint g ▷ (A.M ⊗ A.Md)) ≫ d.adjoint X.hostCable₂) ≫ X.hostCable₂ := by rw [h]
    _ = X.hostCable₂ ≫ (d.adjoint g ▷ (A.M ⊗ A.Md)) := by
        rw [Category.assoc, u.2, Category.comp_id]

/-- The action of `E` on `D (D M)` through both letters is the cabled host passage followed by the
action on `M`. -/
theorem act₂_eq : X.act₂ = ((A.M ⊗ A.Md) ◁ (α_ X.DF.obj X.DF.obj A.M).inv) ≫
    (α_ (A.M ⊗ A.Md) (X.DF.obj ⊗ X.DF.obj) A.M).inv ≫ (X.hostCable₂ ▷ A.M) ≫
    (α_ (X.DF.obj ⊗ X.DF.obj) (A.M ⊗ A.Md) A.M).hom ≫ ((X.DF.obj ⊗ X.DF.obj) ◁ A.wireAct) ≫
    (α_ X.DF.obj X.DF.obj A.M).hom := by
  simp only [act₂, transportRaw, hostCable₂]
  monoidal

/-- **A map of the two letters commuting with the cabled host passage commutes with the transported
action.** -/
theorem actComm₂_of_hostComm₂ {g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hg : X.HostComm₂ g) :
    X.ActComm₂ ((α_ X.DF.obj X.DF.obj A.M).inv ≫ (g ▷ A.M) ≫ (α_ X.DF.obj X.DF.obj A.M).hom) := by
  unfold HostComm₂ at hg
  unfold ActComm₂
  rw [X.act₂_eq]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_hom_inv_assoc]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, ← hg,
    comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc]

/-- Two-letter descent commutes with adjoints. -/
theorem descend₂_adjoint (he : A.EvNorm) {G : X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M)}
    (hG : X.ActComm₂ G) (hG' : X.ActComm₂ (d.adjoint G)) :
    X.descend₂ (d.adjoint G) = d.adjoint (X.descend₂ G) := by
  apply A.whiskerLeft_injective he
  rw [X.whiskerLeft_descend₂ he hG', ← d.adjoint_whiskerLeft, X.whiskerLeft_descend₂ he hG, d.adjoint_comp,
    d.adjoint_comp, d.adjoint_adjoint, Category.assoc]

/-- The map of `D (D M)` of a map of the two letters. -/
def letters₂ (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    X.DF.obj ⊗ (X.DF.obj ⊗ A.M) ⟶ X.DF.obj ⊗ (X.DF.obj ⊗ A.M) :=
  (α_ X.DF.obj X.DF.obj A.M).inv ≫ (g ▷ A.M) ≫ (α_ X.DF.obj X.DF.obj A.M).hom

/-- Reading on two letters preserves composites. -/
theorem letters₂_comp (g g' : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    X.letters₂ (g ≫ g') = X.letters₂ g ≫ X.letters₂ g' := by
  simp only [letters₂, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- Reading on two letters preserves the identity. -/
theorem letters₂_id : X.letters₂ (𝟙 _) = 𝟙 _ := by
  simp only [letters₂, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- Reading on two letters commutes with adjoints. -/
theorem letters₂_adjoint (g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj) :
    X.letters₂ (d.adjoint g) = d.adjoint (X.letters₂ g) := by
  simp only [letters₂, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv,
    Category.assoc]

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
