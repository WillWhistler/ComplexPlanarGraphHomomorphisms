module

public import SymPlGH.Evaluation.Odd.Detectors.PowerReads
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation
public import SymPlGH.Evaluation.Odd.Record.NestedPairProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# Padded presentations restricted to sub-pads (Lemma 15.16 and Section 15)

Lemma 15.16 (an equation between such lifted maps holds when it holds at the matching cut, since both sides
intertwine the passage through `eW` and tensoring with `eW` is faithful; the free presentations through the pads
`M := pW`, `H := Wᵛp`), Section 15 (the pads `S := eF_A(V)` and `Sᵛ = F_A(V)ᵛ e` at the matching cut `e`).

For padded presentations `Pr` of a probe `X` with the pads `M`, `H`, and `Pr'` with sub-pads `M'`, `H'` (isometries
`i : M' → M`, `i' : H' → H`):

* `restrictPad`: the inclusion `(M' A) H' → (M A) H` of the padded objects, isometric and natural in `A`;
* `RestrictsL`, `RestrictsR`: the presentations of `Pr'` are those of `Pr` restricted to the sub-pads, up to a change
  `x` of the coordinates of the probe;
* `readsL_of_restrictsL`, `readsR_of_restrictsR`: **a map read by `Pr` as `Φ` is read by `Pr'` as `x Φ x^*`**;
  `readsL₂_of_restrictsL`: the same for a map between two presented objects, as `x Φ y^*`;
* `restrictsL_unit`, `restrictsL_tensor`, `restrictsL_power` (and the right forms): the restriction passes to the unit,
  to tensor products of probes and to the powers of a probe;
* `ReadsL₂`, `ReadsR₂`: **a map between two presented objects read by their presentations**; closed under
  composition, tensor products, whiskers, identities, adjoints and linear combinations, containing the associators
  and unitors (read as those of the coordinates), and determining the map (`readsL₂_unique`);
* `listObj`, `listPres`: the word of a list of presented objects and its presentations (the tensor products of those
  of its letters); `readsL₂_listAppend`: **the concatenation of words is read as that of their coordinates**;
* `readsL₂_pairMul`: the product of the pair algebra `P ⊗ P` for a read cap is read as that of the coordinates;
* `restrictChi`, `restrictMate` (with `_unitary`): the Morita factor `χ : D M → M X` of a probe and its mate
  `χ' : H D → X H` restricted to sub-pads whose range projections they commute with;
* `wordPadding_restrictsL`, `wordPadding_restrictsR`: **the padded presentations of a probe letter with the restricted
  Morita factor and mate are the restrictions of those with the Morita factor and mate**, with the same coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H M' H' : C}

/-- **The inclusion of the padded object at the sub-pads**: `(M' A) H' → (M A) H` through `i : M' → M` and
`i' : H' → H`. -/
def restrictPad (i : M' ⟶ M) (i' : H' ⟶ H) (A : C) : (M' ⊗ A) ⊗ H' ⟶ (M ⊗ A) ⊗ H :=
  ((i ▷ A) ▷ H') ≫ ((M ⊗ A) ◁ i')

/-- Restriction to sub-pads is natural. -/
theorem restrictPad_natural (i : M' ⟶ M) (i' : H' ⟶ H) {A B : C} (f : A ⟶ B) :
    restrictPad i i' A ≫ ((M ◁ f) ▷ H) = ((M' ◁ f) ▷ H') ≫ restrictPad i i' B := by
  unfold restrictPad
  rw [Category.assoc, whisker_exchange (M ◁ f) i', ← comp_whiskerRight_assoc, ← whisker_exchange i f,
    comp_whiskerRight_assoc]

/-- The adjoint of the restriction to sub-pads is the composite of the adjoint inclusions. -/
theorem adjoint_restrictPad (i : M' ⟶ M) (i' : H' ⟶ H) (A : C) :
    d.adjoint (restrictPad i i' A) = ((M ⊗ A) ◁ d.adjoint i') ≫ ((d.adjoint i ▷ A) ▷ H') := by
  unfold restrictPad
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_whiskerRight]

/-- **The inclusion of the padded object at isometric sub-pads is an isometry.** -/
theorem restrictPad_iso {i : M' ⟶ M} {i' : H' ⟶ H} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hi' : i' ≫ d.adjoint i' = 𝟙 H') (A : C) :
    restrictPad i i' A ≫ d.adjoint (restrictPad i i' A) = 𝟙 _ := by
  rw [adjoint_restrictPad]
  unfold restrictPad
  rw [Category.assoc, ← Category.assoc ((M ⊗ A) ◁ i'), ← MonoidalCategory.whiskerLeft_comp, hi',
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← comp_whiskerRight, ← comp_whiskerRight, hi,
    id_whiskerRight, id_whiskerRight]

/-- The inclusion at sub-pads of the padding of an associator. -/
theorem restrictPad_assoc (i : M' ⟶ M) (i' : H' ⟶ H) (X Y A : C) :
    restrictPad i i' ((X ⊗ Y) ⊗ A) ≫ ((M ◁ (α_ X Y A).hom) ▷ H) =
      ((M' ◁ (α_ X Y A).hom) ▷ H') ≫ restrictPad i i' (X ⊗ (Y ⊗ A)) :=
  restrictPad_natural i i' _

/-- **The presentations of `Pr'` are those of `Pr` restricted to the sub-pads** (left form), up to the coordinate
change `x`: `κ(ι_{X A}) Pr.presL = Pr'.presL (x ⊗ κ(ι_A))`. -/
def RestrictsL {X : C} (Pr : PaddingPresentations κ M H X) (Pr' : PaddingPresentations κ M' H' X)
    (i : M' ⟶ M) (i' : H' ⟶ H) (x : Pr'.Xo ⟶ Pr.Xo) : Prop :=
  ∀ A, κ.map (restrictPad i i' (X ⊗ A)) ≫ (Pr.presL A).hom =
    (Pr'.presL A).hom ≫ (x ⊗ₘ κ.map (restrictPad i i' A))

/-- **The presentations of `Pr'` are those of `Pr` restricted to the sub-pads** (right form). -/
def RestrictsR {X : C} (Pr : PaddingPresentations κ M H X) (Pr' : PaddingPresentations κ M' H' X)
    (i : M' ⟶ M) (i' : H' ⟶ H) (x : Pr'.Xo ⟶ Pr.Xo) : Prop :=
  ∀ A, κ.map (restrictPad i i' (A ⊗ X)) ≫ (Pr.presR A).hom =
    (Pr'.presR A).hom ≫ (κ.map (restrictPad i i' A) ⊗ₘ x)

/-- **A map read by the presentations is read by their restrictions to isometric sub-pads** (left form): as `x Φ x^*`.
-/
theorem readsL_of_restrictsL {X : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M' H' X}
    {i : M' ⟶ M} {i' : H' ⟶ H} {x : Pr'.Xo ⟶ Pr.Xo} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hi' : i' ≫ d.adjoint i' = 𝟙 H') (h : RestrictsL Pr Pr' i i' x) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (hr : Pr.ReadsL φ Φ) : Pr'.ReadsL φ (x ≫ Φ ≫ Coord.dagger.adjoint x) := by
  intro A
  have e1 : (M' ◁ (φ ▷ A)) ▷ H' =
      restrictPad i i' (X ⊗ A) ≫ ((M ◁ (φ ▷ A)) ▷ H) ≫ d.adjoint (restrictPad i i' (X ⊗ A)) := by
    rw [reassoc_of% (restrictPad_natural i i' (φ ▷ A)), restrictPad_iso hi hi', Category.comp_id]
  have e2 : (Pr.presL A).inv ≫ κ.map (d.adjoint (restrictPad i i' (X ⊗ A))) =
      (Coord.dagger.adjoint x ⊗ₘ κ.map (d.adjoint (restrictPad i i' A))) ≫ (Pr'.presL A).inv := by
    have e := congrArg Coord.dagger.adjoint (h A)
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, ← κ.map_adjoint, Pr.presL_unitary A,
      Pr'.presL_unitary A, Chains.ReadWords.adjoint_tensorHom' (d := Coord.dagger), ← κ.map_adjoint] at e
    exact e
  rw [e1, κ.map_comp, κ.map_comp, hr A]
  simp only [Category.assoc]
  rw [e2, reassoc_of% (h A)]
  congr 1
  have hc : κ.map (restrictPad i i' A) ≫ κ.map (d.adjoint (restrictPad i i' A)) = 𝟙 _ := by
    rw [← κ.map_comp, restrictPad_iso hi hi', κ.map_id]
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, hc, Category.assoc]

/-- **A map read by the presentations is read by their restrictions to isometric sub-pads** (right form). -/
theorem readsR_of_restrictsR {X : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M' H' X}
    {i : M' ⟶ M} {i' : H' ⟶ H} {x : Pr'.Xo ⟶ Pr.Xo} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hi' : i' ≫ d.adjoint i' = 𝟙 H') (h : RestrictsR Pr Pr' i i' x) {φ : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (hr : Pr.ReadsR φ Φ) : Pr'.ReadsR φ (x ≫ Φ ≫ Coord.dagger.adjoint x) := by
  intro A
  have e1 : (M' ◁ (A ◁ φ)) ▷ H' =
      restrictPad i i' (A ⊗ X) ≫ ((M ◁ (A ◁ φ)) ▷ H) ≫ d.adjoint (restrictPad i i' (A ⊗ X)) := by
    rw [reassoc_of% (restrictPad_natural i i' (A ◁ φ)), restrictPad_iso hi hi', Category.comp_id]
  have e2 : (Pr.presR A).inv ≫ κ.map (d.adjoint (restrictPad i i' (A ⊗ X))) =
      (κ.map (d.adjoint (restrictPad i i' A)) ⊗ₘ Coord.dagger.adjoint x) ≫ (Pr'.presR A).inv := by
    have e := congrArg Coord.dagger.adjoint (h A)
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, ← κ.map_adjoint, Pr.presR_unitary A,
      Pr'.presR_unitary A, Chains.ReadWords.adjoint_tensorHom' (d := Coord.dagger), ← κ.map_adjoint] at e
    exact e
  rw [e1, κ.map_comp, κ.map_comp, hr A]
  simp only [Category.assoc]
  rw [e2, reassoc_of% (h A)]
  congr 1
  have hc : κ.map (restrictPad i i' A) ≫ κ.map (d.adjoint (restrictPad i i' A)) = 𝟙 _ := by
    rw [← κ.map_comp, restrictPad_iso hi hi', κ.map_id]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, hc, Category.assoc]

/-- **The presentations of the unit restrict** (left form), with the identity of the coordinates. -/
theorem restrictsL_unit (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)
    (lc' : ∀ {A B : C} {f g : A ⟶ B}, M' ◁ f = M' ◁ g → f = g)
    (rc' : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H' = g ▷ H' → f = g) (i : M' ⟶ M) (i' : H' ⟶ H) :
    RestrictsL (unit (κ := κ) lc rc) (unit (κ := κ) lc' rc') i i' (𝟙 _) := by
  intro A
  change κ.map (restrictPad i i' (𝟙_ C ⊗ A)) ≫ (κ.map ((M ◁ (λ_ A).hom) ▷ H) ≫ (λ_ _).inv) =
    (κ.map ((M' ◁ (λ_ A).hom) ▷ H') ≫ (λ_ _).inv) ≫ (𝟙 (𝟙_ Coord) ⊗ₘ κ.map (restrictPad i i' A))
  rw [← Category.assoc, ← κ.map_comp, restrictPad_natural, κ.map_comp]
  simp only [Category.assoc, id_tensorHom, leftUnitor_inv_naturality, MonoidalCategory.whiskerLeft_comp]

/-- **The presentations of the unit restrict** (right form). -/
theorem restrictsR_unit (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)
    (lc' : ∀ {A B : C} {f g : A ⟶ B}, M' ◁ f = M' ◁ g → f = g)
    (rc' : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H' = g ▷ H' → f = g) (i : M' ⟶ M) (i' : H' ⟶ H) :
    RestrictsR (unit (κ := κ) lc rc) (unit (κ := κ) lc' rc') i i' (𝟙 _) := by
  intro A
  change κ.map (restrictPad i i' (A ⊗ 𝟙_ C)) ≫ (κ.map ((M ◁ (ρ_ A).hom) ▷ H) ≫ (ρ_ _).inv) =
    (κ.map ((M' ◁ (ρ_ A).hom) ▷ H') ≫ (ρ_ _).inv) ≫ (κ.map (restrictPad i i' A) ⊗ₘ 𝟙 (𝟙_ Coord))
  rw [← Category.assoc, ← κ.map_comp, restrictPad_natural, κ.map_comp]
  simp only [Category.assoc, tensorHom_id, rightUnitor_inv_naturality, comp_whiskerRight]

/-- **Restriction passes to tensor products of probes** (left form): the coordinate changes are tensored. -/
theorem restrictsL_tensor {X₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁} {P₂ : PaddingPresentations κ M H X₂}
    {P₁' : PaddingPresentations κ M' H' X₁} {P₂' : PaddingPresentations κ M' H' X₂} {i : M' ⟶ M} {i' : H' ⟶ H}
    {x₁ : P₁'.Xo ⟶ P₁.Xo} {x₂ : P₂'.Xo ⟶ P₂.Xo} (h₁ : RestrictsL P₁ P₁' i i' x₁)
    (h₂ : RestrictsL P₂ P₂' i i' x₂) : RestrictsL (tensor P₁ P₂) (tensor P₁' P₂') i i' (x₁ ⊗ₘ x₂) := by
  intro A
  simp only [tensor, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [← Category.assoc, ← κ.map_comp, restrictPad_assoc, κ.map_comp, Category.assoc, reassoc_of% (h₁ (X₂ ⊗ A))]
  congr 2
  have e : (x₁ ⊗ₘ κ.map (restrictPad i i' (X₂ ⊗ A))) ≫ (P₁.Xo ◁ (P₂.presL A).hom) =
      (P₁'.Xo ◁ (P₂'.presL A).hom) ≫ (x₁ ⊗ₘ (x₂ ⊗ₘ κ.map (restrictPad i i' A))) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, h₂ A]
  rw [reassoc_of% e, associator_inv_naturality]

/-- **Restriction passes to tensor products of probes** (right form). -/
theorem restrictsR_tensor {X₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁} {P₂ : PaddingPresentations κ M H X₂}
    {P₁' : PaddingPresentations κ M' H' X₁} {P₂' : PaddingPresentations κ M' H' X₂} {i : M' ⟶ M} {i' : H' ⟶ H}
    {x₁ : P₁'.Xo ⟶ P₁.Xo} {x₂ : P₂'.Xo ⟶ P₂.Xo} (h₁ : RestrictsR P₁ P₁' i i' x₁)
    (h₂ : RestrictsR P₂ P₂' i i' x₂) : RestrictsR (tensor P₁ P₂) (tensor P₁' P₂') i i' (x₁ ⊗ₘ x₂) := by
  intro A
  simp only [tensor, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc]
  rw [← Category.assoc, ← κ.map_comp, restrictPad_natural, κ.map_comp, Category.assoc,
    reassoc_of% (h₂ (A ⊗ X₁))]
  congr 2
  have e : (κ.map (restrictPad i i' (A ⊗ X₁)) ⊗ₘ x₂) ≫ ((P₁.presR A).hom ▷ P₂.Xo) =
      ((P₁'.presR A).hom ▷ P₂'.Xo) ≫ ((κ.map (restrictPad i i' A) ⊗ₘ x₁) ⊗ₘ x₂) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, h₁ A]
  rw [reassoc_of% e, associator_naturality]

section Power

variable {act : Structure.ActualClass d} {D : Chains.ChainData d act} (s : D.ProbeSide)

/-- The coordinate change of the powers of a probe: the tensor powers of the coordinate change of the probe. -/
def powerCoord {Pr : PaddingPresentations κ M H s.probe.obj} {Pr' : PaddingPresentations κ M' H' s.probe.obj}
    (x : Pr'.Xo ⟶ Pr.Xo) : ∀ n, (power s Pr' n).Xo ⟶ (power s Pr n).Xo
  | 0 => 𝟙 _
  | n + 1 => x ⊗ₘ powerCoord x n

/-- **Restriction passes to the powers of a probe** (left form). -/
theorem restrictsL_power {Pr : PaddingPresentations κ M H s.probe.obj}
    {Pr' : PaddingPresentations κ M' H' s.probe.obj} {i : M' ⟶ M} {i' : H' ⟶ H} {x : Pr'.Xo ⟶ Pr.Xo}
    (h : RestrictsL Pr Pr' i i' x) : ∀ n, RestrictsL (power s Pr n) (power s Pr' n) i i' (powerCoord s x n)
  | 0 => restrictsL_unit Pr.left_cancel Pr.right_cancel Pr'.left_cancel Pr'.right_cancel i i'
  | n + 1 => restrictsL_tensor h (restrictsL_power h n)

/-- **Restriction passes to the powers of a probe** (right form). -/
theorem restrictsR_power {Pr : PaddingPresentations κ M H s.probe.obj}
    {Pr' : PaddingPresentations κ M' H' s.probe.obj} {i : M' ⟶ M} {i' : H' ⟶ H} {x : Pr'.Xo ⟶ Pr.Xo}
    (h : RestrictsR Pr Pr' i i' x) : ∀ n, RestrictsR (power s Pr n) (power s Pr' n) i i' (powerCoord s x n)
  | 0 => restrictsR_unit Pr.left_cancel Pr.right_cancel Pr'.left_cancel Pr'.right_cancel i i'
  | n + 1 => restrictsR_tensor h (restrictsR_power h n)

end Power

/-! ### Maps between probes read by two presentations -/

/-- **A map between probes read by their presentations** (left form): for every `A`, the padded map
`1_M (φ ⊗ 1_A) 1_H` is `Φ ⊗ 1` between the presentation of the source and that of the target. -/
def ReadsL₂ {X Y : C} (Pr : PaddingPresentations κ M H X) (Pr' : PaddingPresentations κ M H Y) (φ : X ⟶ Y)
    (Φ : Pr.Xo ⟶ Pr'.Xo) : Prop :=
  ∀ A, κ.map ((M ◁ (φ ▷ A)) ▷ H) = (Pr.presL A).hom ≫ (Φ ▷ _) ≫ (Pr'.presL A).inv

/-- **A map between probes read by their presentations** (right form). -/
def ReadsR₂ {X Y : C} (Pr : PaddingPresentations κ M H X) (Pr' : PaddingPresentations κ M H Y) (φ : X ⟶ Y)
    (Φ : Pr.Xo ⟶ Pr'.Xo) : Prop :=
  ∀ A, κ.map ((M ◁ (A ◁ φ)) ▷ H) = (Pr.presR A).hom ≫ (_ ◁ Φ) ≫ (Pr'.presR A).inv

/-- A two-sided left reading against the same presentation is a left reading. -/
theorem readsL₂_self_iff {X : C} (Pr : PaddingPresentations κ M H X) (φ : X ⟶ X) (Φ : Pr.Xo ⟶ Pr.Xo) :
    ReadsL₂ Pr Pr φ Φ ↔ Pr.ReadsL φ Φ := Iff.rfl

/-- **A reading from an intertwining** (left form): the padded map followed by the presentation of the target is the
presentation of the source followed by `Φ ⊗ 1`. -/
theorem readsL₂_of_hom {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ : Pr.Xo ⟶ Pr'.Xo}
    (h : ∀ A, κ.map ((M ◁ (φ ▷ A)) ▷ H) ≫ (Pr'.presL A).hom = (Pr.presL A).hom ≫ (Φ ▷ _)) :
    ReadsL₂ Pr Pr' φ Φ := fun A => by
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr (h A)

/-- **Readings compose** (left form). -/
theorem readsL₂_comp {X Y Z : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {Pr'' : PaddingPresentations κ M H Z} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {Φ : Pr.Xo ⟶ Pr'.Xo} {Ψ : Pr'.Xo ⟶ Pr''.Xo}
    (h : ReadsL₂ Pr Pr' φ Φ) (h' : ReadsL₂ Pr' Pr'' ψ Ψ) : ReadsL₂ Pr Pr'' (φ ≫ ψ) (Φ ≫ Ψ) := by
  intro A
  rw [comp_whiskerRight, ← κ.map_pad_comp, h A, h' A]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight]

/-- **The presentations read the tensor product of read maps** (left form). -/
theorem readsL₂_tensor {X₁ X₂ Y₁ Y₂ : C} {P₁ : PaddingPresentations κ M H X₁}
    {P₂ : PaddingPresentations κ M H X₂} {Q₁ : PaddingPresentations κ M H Y₁}
    {Q₂ : PaddingPresentations κ M H Y₂} {φ₁ : X₁ ⟶ Y₁} {φ₂ : X₂ ⟶ Y₂} {Φ₁ : P₁.Xo ⟶ Q₁.Xo}
    {Φ₂ : P₂.Xo ⟶ Q₂.Xo} (h₁ : ReadsL₂ P₁ Q₁ φ₁ Φ₁) (h₂ : ReadsL₂ P₂ Q₂ φ₂ Φ₂) :
    ReadsL₂ (tensor P₁ P₂) (tensor Q₁ Q₂) (φ₁ ⊗ₘ φ₂) (Φ₁ ⊗ₘ Φ₂) := by
  intro A
  have e : (φ₁ ⊗ₘ φ₂) ▷ A =
      (α_ X₁ X₂ A).hom ≫ (φ₁ ▷ (X₂ ⊗ A)) ≫ (Y₁ ◁ (φ₂ ▷ A)) ≫ (α_ Y₁ Y₂ A).inv := by
    rw [MonoidalCategory.tensorHom_def]; monoidal
  have nat := Q₁.presL_natural (φ₂ ▷ A)
  simp only [tensor, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PadCoordReading.mapIso_hom,
    PadCoordReading.mapIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc]
  rw [e, ← κ.map_pad_comp, ← κ.map_pad_comp, ← κ.map_pad_comp, h₁, nat, h₂]
  have key : Φ₁ ▷ (P₂.Xo ⊗ κ.obj ((M ⊗ A) ⊗ H)) ≫ Q₁.Xo ◁ (Φ₂ ▷ κ.obj ((M ⊗ A) ⊗ H)) =
      (α_ P₁.Xo P₂.Xo (κ.obj ((M ⊗ A) ⊗ H))).inv ≫ ((Φ₁ ⊗ₘ Φ₂) ▷ κ.obj ((M ⊗ A) ⊗ H)) ≫
        (α_ Q₁.Xo Q₂.Xo (κ.obj ((M ⊗ A) ⊗ H))).hom := by
    rw [MonoidalCategory.tensorHom_def]; monoidal
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, reassoc_of% key]

/-- **The reading of a map determines it** (left form): the presentations are unitary, the coordinate reading is
faithful and the pads cancel. -/
theorem readsL₂_unique {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ ψ : X ⟶ Y} {Φ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (h' : ReadsL₂ Pr Pr' ψ Φ) : φ = ψ := by
  have e := Pr.left_cancel (Pr.right_cancel (κ.map_injective ((h (𝟙_ C)).trans (h' (𝟙_ C)).symm)))
  rw [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id, cancel_epi, cancel_mono] at e
  exact e

/-! ### Closure of the readings under identities, adjoints, linear combinations and the coherence maps -/

/-- **The identity is read as the identity.** -/
theorem readsL₂_id {X : C} (Pr : PaddingPresentations κ M H X) : ReadsL₂ Pr Pr (𝟙 X) (𝟙 Pr.Xo) := by
  intro A
  rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
    κ.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id]

/-- **Readings pass to adjoints** (the presentations are unitary). -/
theorem readsL₂_adjoint {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) :
    ReadsL₂ Pr' Pr (d.adjoint φ) (Coord.dagger.adjoint Φ) := by
  intro A
  have hu : Coord.dagger.adjoint (Pr'.presL A).inv = (Pr'.presL A).hom := by
    rw [← Pr'.presL_unitary A, Coord.dagger.adjoint_adjoint]
  have e := congrArg (fun t => Coord.dagger.adjoint t) (h A)
  simp only [Coord.dagger.adjoint_comp, Pr.presL_unitary A, hu, Coord.dagger.adjoint_whiskerRight,
    ← κ.map_adjoint, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, Category.assoc] at e
  exact e

/-- **Readings are linear**: scalar multiples. -/
theorem readsL₂_smul {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ : Pr.Xo ⟶ Pr'.Xo} (c : ℂ) (h : ReadsL₂ Pr Pr' φ Φ) : ReadsL₂ Pr Pr' (c • φ) (c • Φ) := by
  intro A
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    map_smul, h A, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **Readings are linear**: sums. -/
theorem readsL₂_add {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ ψ : X ⟶ Y} {Φ Ψ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (h' : ReadsL₂ Pr Pr' ψ Ψ) :
    ReadsL₂ Pr Pr' (φ + ψ) (Φ + Ψ) := by
  intro A
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
    MonoidalPreadditive.add_whiskerRight, map_add, h A, h' A, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

/-- **The associator is read as the associator of the coordinates.** -/
theorem readsL₂_assoc {X₁ X₂ X₃ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂)
    (P₃ : PaddingPresentations κ M H X₃) :
    ReadsL₂ (tensor (tensor P₁ P₂) P₃) (tensor P₁ (tensor P₂ P₃)) (α_ X₁ X₂ X₃).hom (α_ P₁.Xo P₂.Xo P₃.Xo).hom := by
  intro A
  have nat := P₁.presL_natural (α_ X₂ X₃ A).hom
  have pent : κ.map ((M ◁ ((α_ X₁ X₂ X₃).hom ▷ A)) ▷ H) ≫ κ.map ((M ◁ (α_ X₁ (X₂ ⊗ X₃) A).hom) ▷ H) ≫
      κ.map ((M ◁ (X₁ ◁ (α_ X₂ X₃ A).hom)) ▷ H) =
      κ.map ((M ◁ (α_ (X₁ ⊗ X₂) X₃ A).hom) ▷ H) ≫ κ.map ((M ◁ (α_ X₁ X₂ (X₃ ⊗ A)).hom) ▷ H) := by
    rw [κ.map_pad_comp, κ.map_pad_comp, κ.map_pad_comp, pentagon]
  have nat' : (P₁.presL ((X₂ ⊗ X₃) ⊗ A)).hom ≫ (P₁.Xo ◁ κ.map ((M ◁ (α_ X₂ X₃ A).hom) ▷ H)) =
      κ.map ((M ◁ (X₁ ◁ (α_ X₂ X₃ A).hom)) ▷ H) ≫ (P₁.presL (X₂ ⊗ (X₃ ⊗ A))).hom := by
    rw [nat]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  suffices key : κ.map ((M ◁ ((α_ X₁ X₂ X₃).hom ▷ A)) ▷ H) ≫ ((tensor P₁ (tensor P₂ P₃)).presL A).hom =
      ((tensor (tensor P₁ P₂) P₃).presL A).hom ≫ ((α_ P₁.Xo P₂.Xo P₃.Xo).hom ▷ _) by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr key
  simp only [tensor, padIso, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% nat', reassoc_of% pent]
  monoidal

/-- **The left unitor is read as the left unitor of the coordinates.** -/
theorem readsL₂_leftUnitor {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    ReadsL₂ (tensor (unit (κ := κ) lc rc) P) P (λ_ X).hom (λ_ P.Xo).hom := by
  intro A
  have coh : κ.map ((M ◁ (α_ (𝟙_ C) X A).hom) ▷ H) ≫ κ.map ((M ◁ (λ_ (X ⊗ A)).hom) ▷ H) =
      κ.map ((M ◁ ((λ_ X).hom ▷ A)) ▷ H) := by
    rw [κ.map_pad_comp, MonoidalCategory.leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]
  suffices key : κ.map ((M ◁ ((λ_ X).hom ▷ A)) ▷ H) ≫ (P.presL A).hom =
      ((tensor (unit (κ := κ) lc rc) P).presL A).hom ≫ ((λ_ P.Xo).hom ▷ _) by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr key
  simp only [tensor, unit, padIso, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% coh]
  monoidal

/-- **The right unitor is read as the right unitor of the coordinates.** -/
theorem readsL₂_rightUnitor {X : C} (P : PaddingPresentations κ M H X)
    (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
    (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) :
    ReadsL₂ (tensor P (unit (κ := κ) lc rc)) P (ρ_ X).hom (ρ_ P.Xo).hom := by
  intro A
  have nat := P.presL_natural (λ_ A).hom
  have nat' : (P.presL (𝟙_ C ⊗ A)).hom ≫ (P.Xo ◁ κ.map ((M ◁ (λ_ A).hom) ▷ H)) =
      κ.map ((M ◁ (X ◁ (λ_ A).hom)) ▷ H) ≫ (P.presL A).hom := by
    rw [nat]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have coh : κ.map ((M ◁ (α_ X (𝟙_ C) A).hom) ▷ H) ≫ κ.map ((M ◁ (X ◁ (λ_ A).hom)) ▷ H) =
      κ.map ((M ◁ ((ρ_ X).hom ▷ A)) ▷ H) := by
    rw [κ.map_pad_comp, MonoidalCategory.triangle]
  suffices key : κ.map ((M ◁ ((ρ_ X).hom ▷ A)) ▷ H) ≫ (P.presL A).hom =
      ((tensor P (unit (κ := κ) lc rc)).presL A).hom ≫ ((ρ_ P.Xo).hom ▷ _) by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr key
  simp only [tensor, unit, padIso, Iso.trans_hom, Iso.symm_hom, PadCoordReading.mapIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% nat', reassoc_of% coh]
  monoidal

/-- **A read map whiskered on the left is read whiskered on the left.** -/
theorem readsL₂_whiskerLeft {X₁ X₂ Y₂ : C} (P₁ : PaddingPresentations κ M H X₁)
    {P₂ : PaddingPresentations κ M H X₂} {Q₂ : PaddingPresentations κ M H Y₂} {φ : X₂ ⟶ Y₂}
    {Φ : P₂.Xo ⟶ Q₂.Xo} (h : ReadsL₂ P₂ Q₂ φ Φ) : ReadsL₂ (tensor P₁ P₂) (tensor P₁ Q₂) (X₁ ◁ φ) (P₁.Xo ◁ Φ) := by
  have h' := readsL₂_tensor (readsL₂_id P₁) h
  rwa [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at h'

/-- **A read map whiskered on the right is read whiskered on the right.** -/
theorem readsL₂_whiskerRight {X₁ Y₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁}
    {Q₁ : PaddingPresentations κ M H Y₁} (P₂ : PaddingPresentations κ M H X₂) {φ : X₁ ⟶ Y₁}
    {Φ : P₁.Xo ⟶ Q₁.Xo} (h : ReadsL₂ P₁ Q₁ φ Φ) : ReadsL₂ (tensor P₁ P₂) (tensor Q₁ P₂) (φ ▷ X₂) (Φ ▷ P₂.Xo) := by
  have h' := readsL₂_tensor h (readsL₂_id P₂)
  rwa [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h'

/-- **A map between probes read by the presentations is read by their restrictions to isometric sub-pads** (left
form): as `x Φ y^*`, `x`, `y` the coordinate changes of the source and of the target. -/
theorem readsL₂_of_restrictsL {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M' H' X}
    {Q : PaddingPresentations κ M H Y} {Q' : PaddingPresentations κ M' H' Y} {i : M' ⟶ M} {i' : H' ⟶ H}
    {x : Pr'.Xo ⟶ Pr.Xo} {y : Q'.Xo ⟶ Q.Xo} (hi : i ≫ d.adjoint i = 𝟙 M') (hi' : i' ≫ d.adjoint i' = 𝟙 H')
    (hx : RestrictsL Pr Pr' i i' x) (hy : RestrictsL Q Q' i i' y) {φ : X ⟶ Y} {Φ : Pr.Xo ⟶ Q.Xo}
    (hr : ReadsL₂ Pr Q φ Φ) : ReadsL₂ Pr' Q' φ (x ≫ Φ ≫ Coord.dagger.adjoint y) := by
  intro A
  have e1 : (M' ◁ (φ ▷ A)) ▷ H' =
      restrictPad i i' (X ⊗ A) ≫ ((M ◁ (φ ▷ A)) ▷ H) ≫ d.adjoint (restrictPad i i' (Y ⊗ A)) := by
    rw [reassoc_of% (restrictPad_natural i i' (φ ▷ A)), restrictPad_iso hi hi', Category.comp_id]
  have e2 : (Q.presL A).inv ≫ κ.map (d.adjoint (restrictPad i i' (Y ⊗ A))) =
      (Coord.dagger.adjoint y ⊗ₘ κ.map (d.adjoint (restrictPad i i' A))) ≫ (Q'.presL A).inv := by
    have e := congrArg Coord.dagger.adjoint (hy A)
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, ← κ.map_adjoint, Q.presL_unitary A,
      Q'.presL_unitary A, Chains.ReadWords.adjoint_tensorHom' (d := Coord.dagger), ← κ.map_adjoint] at e
    exact e
  rw [e1, κ.map_comp, κ.map_comp, hr A]
  simp only [Category.assoc]
  rw [e2, reassoc_of% (hx A)]
  congr 1
  have hc : κ.map (restrictPad i i' A) ≫ κ.map (d.adjoint (restrictPad i i' A)) = 𝟙 _ := by
    rw [← κ.map_comp, restrictPad_iso hi hi', κ.map_id]
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, hc, Category.assoc]

/-! ### Words of presented objects -/

section Words

variable {ι : Type*}

/-- **The word of the objects `X i` along a list**, closed by the unit. -/
def listObj (X : ι → C) : List ι → C
  | [] => 𝟙_ C
  | i :: u => X i ⊗ listObj X u

variable {X : ι → C} (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
  (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g) (P : ∀ i, PaddingPresentations κ M H (X i))

/-- **The padded presentations of a word** (Lemma 15.16: the presentations iterate): the tensor
products of the presentations of its letters, closed by those of the unit. -/
def listPres : ∀ u : List ι, PaddingPresentations κ M H (listObj X u)
  | [] => unit lc rc
  | i :: u => tensor (P i) (listPres u)

end Words

/-! ### The pair algebra of a presented object -/

section Pair

variable {P : C} (Pr : PaddingPresentations κ M H P)
  (lc : ∀ {A B : C} {f g : A ⟶ B}, M ◁ f = M ◁ g → f = g)
  (rc : ∀ {A B : C} {f g : A ⟶ B}, f ▷ H = g ▷ H → f = g)

/-- A two-sided left reading is preserved along an equality of the outer maps. -/
theorem readsL₂_coord_congr {X Y : C} {Pr₁ : PaddingPresentations κ M H X} {Pr₂ : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ Φ' : Pr₁.Xo ⟶ Pr₂.Xo} (h : ReadsL₂ Pr₁ Pr₂ φ Φ) (e : Φ = Φ') : ReadsL₂ Pr₁ Pr₂ φ Φ' := e ▸ h

/-- **The inverse associator is read as the inverse associator of the coordinates.** -/
theorem readsL₂_assoc_inv {X₁ X₂ X₃ : C} (P₁ : PaddingPresentations κ M H X₁) (P₂ : PaddingPresentations κ M H X₂)
    (P₃ : PaddingPresentations κ M H X₃) :
    ReadsL₂ (tensor P₁ (tensor P₂ P₃)) (tensor (tensor P₁ P₂) P₃) (α_ X₁ X₂ X₃).inv (α_ P₁.Xo P₂.Xo P₃.Xo).inv := by
  have h := readsL₂_adjoint (readsL₂_assoc P₁ P₂ P₃)
  rw [d.adjoint_associator] at h
  exact readsL₂_coord_congr h (Coord.dagger.adjoint_associator P₁.Xo P₂.Xo P₃.Xo)

/-- **The product of the pair algebra of `P` for a cap read as `Φ` is read as that of the coordinates for `Φ`**
(the cap contracts the two middle letters). -/
theorem readsL₂_pairMul {cap : P ⊗ P ⟶ 𝟙_ C} {Φ : Pr.Xo ⊗ Pr.Xo ⟶ 𝟙_ Coord}
    (h : ReadsL₂ (tensor Pr Pr) (unit lc rc) cap Φ) :
    ReadsL₂ (tensor (tensor Pr Pr) (tensor Pr Pr)) (tensor Pr Pr) (Record.NestedPair.pairMul P P cap)
      (Record.NestedPair.pairMul Pr.Xo Pr.Xo Φ) := by
  have h₁ := readsL₂_assoc Pr Pr (tensor Pr Pr)
  have h₂ := readsL₂_whiskerLeft Pr (readsL₂_assoc_inv Pr Pr Pr)
  have h₃ := readsL₂_whiskerLeft Pr (readsL₂_whiskerRight Pr h)
  have h₄ := readsL₂_whiskerLeft Pr (readsL₂_leftUnitor Pr lc rc)
  have h₃₄ := readsL₂_comp h₃ h₄
  have h₂₃₄ := readsL₂_comp h₂ h₃₄
  have h₁₂₃₄ := readsL₂_comp h₁ h₂₃₄
  exact h₁₂₃₄

/-- **The cap `m u^*` of a read product and unit is read as `Φ_m Φ_u^*`.** -/
theorem readsL₂_cap {m : P ⊗ P ⟶ P} {u : 𝟙_ C ⟶ P} {Φm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} {Φu : 𝟙_ Coord ⟶ Pr.Xo}
    (hm : ReadsL₂ (tensor Pr Pr) Pr m Φm) (hu : ReadsL₂ (unit lc rc) Pr u Φu) :
    ReadsL₂ (tensor Pr Pr) (unit lc rc) (m ≫ d.adjoint u) (Φm ≫ Coord.dagger.adjoint Φu) := by
  have h := readsL₂_comp hm (readsL₂_adjoint hu)
  exact h

/-- **The cup `u m^*` of a read product and unit is read as `Φ_u Φ_m^*`.** -/
theorem readsL₂_cup {m : P ⊗ P ⟶ P} {u : 𝟙_ C ⟶ P} {Φm : Pr.Xo ⊗ Pr.Xo ⟶ Pr.Xo} {Φu : 𝟙_ Coord ⟶ Pr.Xo}
    (hm : ReadsL₂ (tensor Pr Pr) Pr m Φm) (hu : ReadsL₂ (unit lc rc) Pr u Φu) :
    ReadsL₂ (unit lc rc) (tensor Pr Pr) (u ≫ d.adjoint m) (Φu ≫ Coord.dagger.adjoint Φm) := by
  have h := readsL₂_comp hu (readsL₂_adjoint hm)
  exact h

/-- **A map of `P ⊗ (P ⊗ 1)` read as `Φ`, conjugated by the right unitor, is read as the conjugate of `Φ`.** -/
theorem readsL₂_rightUnitor_conj {f : P ⊗ (P ⊗ 𝟙_ C) ⟶ P ⊗ (P ⊗ 𝟙_ C)}
    {Φ : Pr.Xo ⊗ (Pr.Xo ⊗ 𝟙_ Coord) ⟶ Pr.Xo ⊗ (Pr.Xo ⊗ 𝟙_ Coord)}
    (h : ReadsL₂ (tensor Pr (tensor Pr (unit lc rc))) (tensor Pr (tensor Pr (unit lc rc))) f Φ) :
    ReadsL₂ (tensor Pr Pr) (tensor Pr Pr) ((P ◁ (ρ_ P).inv) ≫ f ≫ (P ◁ (ρ_ P).hom))
      ((Pr.Xo ◁ (ρ_ Pr.Xo).inv) ≫ Φ ≫ (Pr.Xo ◁ (ρ_ Pr.Xo).hom)) := by
  have hr := readsL₂_whiskerLeft Pr (readsL₂_rightUnitor Pr lc rc)
  have hri := readsL₂_adjoint hr
  rw [d.adjoint_whiskerLeft, d.adjoint_rightUnitor] at hri
  have e : Coord.dagger.adjoint (Pr.Xo ◁ (ρ_ Pr.Xo).hom) = Pr.Xo ◁ (ρ_ Pr.Xo).inv := by
    rw [Coord.dagger.adjoint_whiskerLeft, Coord.dagger.adjoint_rightUnitor]
  have h₁ := readsL₂_comp h hr
  have h₂ := readsL₂_comp (readsL₂_coord_congr hri e) h₁
  exact h₂

end Pair

end PaddingPresentations

/-! ### Restricted Morita factors -/

section Restrict

variable (d) {D M X M' : C}

/-- **The Morita factor restricted to a sub-pad** `i : M' → M`: `(1 ⊗ i) χ (i^* ⊗ 1)`. -/
def restrictChi (χ : D ⊗ M ⟶ M ⊗ X) (i : M' ⟶ M) : D ⊗ M' ⟶ M' ⊗ X :=
  (D ◁ i) ≫ χ ≫ (d.adjoint i ▷ X)

/-- **The mate restricted to a sub-pad** `i' : H' → H`: `(i' ⊗ 1) χ' (1 ⊗ i'^*)`. -/
def restrictMate {H H' : C} (χ' : H ⊗ D ⟶ X ⊗ H) (i' : H' ⟶ H) : H' ⊗ D ⟶ X ⊗ H' :=
  (i' ▷ D) ≫ χ' ≫ (X ◁ d.adjoint i')

variable {d}

/-- The adjoint of the restricted crossing is the inclusion, then the adjoint crossing, then the
adjoint inclusion. -/
theorem adjoint_restrictChi (χ : D ⊗ M ⟶ M ⊗ X) (i : M' ⟶ M) :
    d.adjoint (restrictChi d χ i) = (i ▷ X) ≫ d.adjoint χ ≫ (D ◁ d.adjoint i) := by
  simp only [restrictChi, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc]

/-- The adjoint of the restricted mate is the inclusion, then the adjoint mate, then the adjoint
inclusion. -/
theorem adjoint_restrictMate {H H' : C} (χ' : H ⊗ D ⟶ X ⊗ H) (i' : H' ⟶ H) :
    d.adjoint (restrictMate d χ' i') = (X ◁ i') ≫ d.adjoint χ' ≫ (d.adjoint i' ▷ D) := by
  simp only [restrictMate, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    Category.assoc]

private theorem iso_proj {Y Y' : C} {i : Y' ⟶ Y} (hi : i ≫ d.adjoint i = 𝟙 Y') :
    i ≫ (d.adjoint i ≫ i) = i := by
  rw [← Category.assoc, hi, Category.id_comp]

/-- The restricted Morita factor carries the inclusion: `χ_e^* (1 ⊗ i) = (i ⊗ 1) χ^*`, when `χ` commutes with the
range projection of `i`. -/
theorem adjoint_restrictChi_comp (χ : D ⊗ M ⟶ M ⊗ X) {i : M' ⟶ M} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hc : χ ≫ ((d.adjoint i ≫ i) ▷ X) = (D ◁ (d.adjoint i ≫ i)) ≫ χ) :
    d.adjoint (restrictChi d χ i) ≫ (D ◁ i) = (i ▷ X) ≫ d.adjoint χ := by
  have hp : d.adjoint (d.adjoint i ≫ i) = d.adjoint i ≫ i := by rw [d.adjoint_comp, d.adjoint_adjoint]
  have hc' : ((d.adjoint i ≫ i) ▷ X) ≫ d.adjoint χ = d.adjoint χ ≫ (D ◁ (d.adjoint i ≫ i)) := by
    have e := congrArg d.adjoint hc
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hp] at e
    exact e
  rw [adjoint_restrictChi, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← hc',
    ← Category.assoc, ← comp_whiskerRight, iso_proj hi]

/-- The restricted mate carries the inclusion: `χ'_e^* (i' ⊗ 1) = (1 ⊗ i') χ'^*`. -/
theorem adjoint_restrictMate_comp {H H' : C} (χ' : H ⊗ D ⟶ X ⊗ H) {i' : H' ⟶ H}
    (hi' : i' ≫ d.adjoint i' = 𝟙 H')
    (hc : χ' ≫ (X ◁ (d.adjoint i' ≫ i')) = ((d.adjoint i' ≫ i') ▷ D) ≫ χ') :
    d.adjoint (restrictMate d χ' i') ≫ (i' ▷ D) = (X ◁ i') ≫ d.adjoint χ' := by
  have hp : d.adjoint (d.adjoint i' ≫ i') = d.adjoint i' ≫ i' := by rw [d.adjoint_comp, d.adjoint_adjoint]
  have hc' : (X ◁ (d.adjoint i' ≫ i')) ≫ d.adjoint χ' = d.adjoint χ' ≫ ((d.adjoint i' ≫ i') ▷ D) := by
    have e := congrArg d.adjoint hc
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hp] at e
    exact e
  rw [adjoint_restrictMate, Category.assoc, Category.assoc, ← comp_whiskerRight, ← hc', ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, iso_proj hi']

/-- **The restricted Morita factor is unitary** when `χ` is and commutes with the range projection of `i`. -/
theorem restrictChi_unitary (χ : D ⊗ M ⟶ M ⊗ X) (hχ : χ ≫ d.adjoint χ = 𝟙 _ ∧ d.adjoint χ ≫ χ = 𝟙 _)
    {i : M' ⟶ M} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hc : χ ≫ ((d.adjoint i ≫ i) ▷ X) = (D ◁ (d.adjoint i ≫ i)) ≫ χ) :
    restrictChi d χ i ≫ d.adjoint (restrictChi d χ i) = 𝟙 _ ∧
      d.adjoint (restrictChi d χ i) ≫ restrictChi d χ i = 𝟙 _ := by
  constructor
  · rw [adjoint_restrictChi]
    unfold restrictChi
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, reassoc_of% hc, reassoc_of% hχ.1, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, iso_proj hi, hi, MonoidalCategory.whiskerLeft_id]
  · have e := adjoint_restrictChi_comp χ hi hc
    change d.adjoint (restrictChi d χ i) ≫ ((D ◁ i) ≫ χ ≫ (d.adjoint i ▷ X)) = 𝟙 _
    rw [← Category.assoc, e, Category.assoc, reassoc_of% hχ.2, ← comp_whiskerRight, hi, id_whiskerRight]

/-- **The restricted mate is unitary** when `χ'` is and commutes with the range projection of `i'`. -/
theorem restrictMate_unitary {H H' : C} (χ' : H ⊗ D ⟶ X ⊗ H)
    (hχ : χ' ≫ d.adjoint χ' = 𝟙 _ ∧ d.adjoint χ' ≫ χ' = 𝟙 _) {i' : H' ⟶ H} (hi' : i' ≫ d.adjoint i' = 𝟙 H')
    (hc : χ' ≫ (X ◁ (d.adjoint i' ≫ i')) = ((d.adjoint i' ≫ i') ▷ D) ≫ χ') :
    restrictMate d χ' i' ≫ d.adjoint (restrictMate d χ' i') = 𝟙 _ ∧
      d.adjoint (restrictMate d χ' i') ≫ restrictMate d χ' i' = 𝟙 _ := by
  constructor
  · rw [adjoint_restrictMate]
    unfold restrictMate
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hc, reassoc_of% hχ.1, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight, iso_proj hi', hi', id_whiskerRight]
  · have e := adjoint_restrictMate_comp χ' hi' hc
    change d.adjoint (restrictMate d χ' i') ≫ ((i' ▷ D) ≫ χ' ≫ (X ◁ d.adjoint i')) = 𝟙 _
    rw [← Category.assoc, e, Category.assoc, reassoc_of% hχ.2, ← MonoidalCategory.whiskerLeft_comp, hi',
      MonoidalCategory.whiskerLeft_id]

/-- **The padded left map of the restricted Morita factor**: on the sub-pads it is the restriction of the padded left
map. -/
theorem restrictPad_padLeftMap (χ : D ⊗ M ⟶ M ⊗ X) {i : M' ⟶ M} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hc : χ ≫ ((d.adjoint i ≫ i) ▷ X) = (D ◁ (d.adjoint i ≫ i)) ≫ χ) {H H' : C} (i' : H' ⟶ H) (A : C) :
    PaddingPresentations.restrictPad i i' (X ⊗ A) ≫ Chains.padLeftMap d χ A H =
      Chains.padLeftMap d (restrictChi d χ i) A H' ≫ (D ◁ PaddingPresentations.restrictPad i i' A) := by
  have key := adjoint_restrictChi_comp χ hi hc
  calc PaddingPresentations.restrictPad i i' (X ⊗ A) ≫ Chains.padLeftMap d χ A H
      = (((α_ M' X A).inv ≫ (((i ▷ X) ≫ d.adjoint χ) ▷ A) ≫ (α_ D M A).hom) ▷ H') ≫
          ((D ⊗ (M ⊗ A)) ◁ i') ≫ (α_ D (M ⊗ A) H).hom := by
        unfold PaddingPresentations.restrictPad Chains.padLeftMap
        rw [Category.assoc, whisker_exchange_assoc ((α_ M X A).inv ≫ (d.adjoint χ ▷ A) ≫ (α_ D M A).hom) i']
        monoidal
    _ = (((α_ M' X A).inv ≫ ((d.adjoint (restrictChi d χ i) ≫ (D ◁ i)) ▷ A) ≫ (α_ D M A).hom) ▷ H') ≫
          ((D ⊗ (M ⊗ A)) ◁ i') ≫ (α_ D (M ⊗ A) H).hom := by rw [key]
    _ = Chains.padLeftMap d (restrictChi d χ i) A H' ≫ (D ◁ PaddingPresentations.restrictPad i i' A) := by
        unfold PaddingPresentations.restrictPad Chains.padLeftMap; monoidal

/-- **The padded right map of the restricted mate**: on the sub-pads it is the restriction of the padded right map. -/
theorem restrictPad_padRightMap {H H' : C} (χ' : H ⊗ D ⟶ X ⊗ H) {i' : H' ⟶ H} (hi' : i' ≫ d.adjoint i' = 𝟙 H')
    (hc : χ' ≫ (X ◁ (d.adjoint i' ≫ i')) = ((d.adjoint i' ≫ i') ▷ D) ≫ χ') (i : M' ⟶ M) (A : C) :
    PaddingPresentations.restrictPad i i' (A ⊗ X) ≫ Chains.padRightMap d χ' M A =
      Chains.padRightMap d (restrictMate d χ' i') M' A ≫ (PaddingPresentations.restrictPad i i' A ▷ D) := by
  have key := adjoint_restrictMate_comp χ' hi' hc
  calc PaddingPresentations.restrictPad i i' (A ⊗ X) ≫ Chains.padRightMap d χ' M A
      = ((α_ M' A X).inv ▷ H') ≫ (α_ (M' ⊗ A) X H').hom ≫ ((i ▷ A) ▷ (X ⊗ H')) ≫
          ((M ⊗ A) ◁ ((X ◁ i') ≫ d.adjoint χ')) ≫ (α_ (M ⊗ A) H D).inv := by
        unfold PaddingPresentations.restrictPad Chains.padRightMap; monoidal
    _ = ((α_ M' A X).inv ▷ H') ≫ (α_ (M' ⊗ A) X H').hom ≫ ((i ▷ A) ▷ (X ⊗ H')) ≫
          ((M ⊗ A) ◁ (d.adjoint (restrictMate d χ' i') ≫ (i' ▷ D))) ≫ (α_ (M ⊗ A) H D).inv := by rw [key]
    _ = ((α_ M' A X).inv ▷ H') ≫ (α_ (M' ⊗ A) X H').hom ≫ ((M' ⊗ A) ◁ d.adjoint (restrictMate d χ' i')) ≫
          ((i ▷ A) ▷ (H' ⊗ D)) ≫ ((M ⊗ A) ◁ (i' ▷ D)) ≫ (α_ (M ⊗ A) H D).inv := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← whisker_exchange_assoc (i ▷ A) (d.adjoint (restrictMate d χ' i'))]
    _ = Chains.padRightMap d (restrictMate d χ' i') M' A ≫ (PaddingPresentations.restrictPad i i' A ▷ D) := by
        unfold PaddingPresentations.restrictPad Chains.padRightMap; monoidal

end Restrict

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Detectors (restrictChi restrictMate restrictChi_unitary restrictMate_unitary)
open SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations (restrictPad RestrictsL RestrictsR)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)

section Padded

variable {D M H X M' H' : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)

/-- **The padded left presentation with the restricted Morita factor is the restriction of the padded left
presentation** to the sub-pads. -/
theorem padPresentL_restrict (χ : D ⊗ M ⟶ M ⊗ X) {i : M' ⟶ M} (hi : i ≫ BimCat.adj i = 𝟙 M')
    (hc : χ ≫ ((BimCat.adj i ≫ i) ▷ X) = (D ◁ (BimCat.adj i ≫ i)) ≫ χ) (i' : H' ⟶ H)
    (A : BimCat (cornerRefFrobenius hV)) :
    padPresentL R hV hp P pP ι χ A H * BimCat.mat (restrictPad i i' (X ⊗ A)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat (restrictPad i i' A)) *
        padPresentL R hV hp P pP ι (restrictChi BimCat.bimMonoidalDagger χ i) A H' := by
  have e : padMatL (padLeftMap BimCat.bimMonoidalDagger χ A H) * BimCat.mat (restrictPad i i' (X ⊗ A)) =
      BimCat.tmat (M := D) (M' := D) (1 : Matrix D.bim.ι D.bim.ι ℂ) (BimCat.mat (restrictPad i i' A)) *
        padMatL (padLeftMap BimCat.bimMonoidalDagger (restrictChi BimCat.bimMonoidalDagger χ i) A H') := by
    have e0 := congrArg BimCat.mat
      (Detectors.restrictPad_padLeftMap (d := BimCat.bimMonoidalDagger) χ hi hc i' A)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerLeft'] at e0
    exact e0
  unfold padPresentL
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, presentCut_natural, Matrix.mul_assoc]

/-- **The padded right presentation with the restricted mate is the restriction of the padded right presentation**
to the sub-pads. -/
theorem padPresentR_restrict (χ' : H ⊗ D ⟶ X ⊗ H) {i' : H' ⟶ H} (hi' : i' ≫ BimCat.adj i' = 𝟙 H')
    (hc : χ' ≫ (X ◁ (BimCat.adj i' ≫ i')) = ((BimCat.adj i' ≫ i') ▷ D) ≫ χ') (i : M' ⟶ M)
    (A : BimCat (cornerRefFrobenius hV)) :
    padPresentR R hV hp P pP ι χ' M A * BimCat.mat (restrictPad i i' (A ⊗ X)) =
      (BimCat.mat (restrictPad i i' A) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        padPresentR R hV hp P pP ι (restrictMate BimCat.bimMonoidalDagger χ' i') M' A := by
  have e : padMatR (padRightMap BimCat.bimMonoidalDagger χ' M A) * BimCat.mat (restrictPad i i' (A ⊗ X)) =
      BimCat.tmat (N := D) (N' := D) (BimCat.mat (restrictPad i i' A)) (1 : Matrix D.bim.ι D.bim.ι ℂ) *
        padMatR (padRightMap BimCat.bimMonoidalDagger (restrictMate BimCat.bimMonoidalDagger χ' i') M' A) := by
    have e0 := congrArg BimCat.mat
      (Detectors.restrictPad_padRightMap (d := BimCat.bimMonoidalDagger) χ' hi' hc i A)
    rw [BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_whiskerRight'] at e0
    exact e0
  unfold padPresentR
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, presentCutRight_natural, Matrix.mul_assoc]

end Padded

section WordPadding

open ReadWords Detectors

variable {D : BimCat (cornerRefFrobenius hV)} (pP : CPass R V P) (ι : D ⟶ FO R hV hp P pP)
  {z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))}
  {L : Type} {read : L → BimCat (cornerRefFrobenius hV)} {m h x m' h' : L}

/-- **The padded presentations of a probe letter with the restricted Morita factor and mate restrict those with the
Morita factor and mate** (left form), with the same coordinates (Lemma 15.16: the pads `eW`, `Wᵛe` inside
the pads of a shore). -/
theorem wordPadding_restrictsL (χ : D ⊗ read m ⟶ read m ⊗ read x)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)
    {i : read m' ⟶ read m} (hi : i ≫ BimCat.adj i = 𝟙 _)
    (hc : χ ≫ ((BimCat.adj i ≫ i) ▷ read x) = (D ◁ (BimCat.adj i ≫ i)) ≫ χ)
    {i' : read h' ⟶ read h} (hi' : i' ≫ BimCat.adj i' = 𝟙 _)
    (hc' : χ' ≫ (read x ◁ (BimCat.adj i' ≫ i')) = ((BimCat.adj i' ≫ i') ▷ D) ≫ χ')
    (hM' : unitLeft z (read m') = 𝟙 _) (hH' : unitRight z (read h') = 𝟙 _)
    (lc' : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m' ◁ f = .letter m' ◁ g → f = g)
    (rc' : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h' = g ▷ .letter h' → f = g) :
    RestrictsL (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι (restrictChi BimCat.bimMonoidalDagger χ i)
        (restrictChi_unitary (d := BimCat.bimMonoidalDagger) χ hχ hi hc)
        (restrictMate BimCat.bimMonoidalDagger χ' i')
        (restrictMate_unitary (d := BimCat.bimMonoidalDagger) χ' hχ' hi' hc') iso range pF hM' hH' lc' rc')
      (InducedCategory.homMk i : @Quiver.Hom (Words read) _ (.letter m') (.letter m))
      (InducedCategory.homMk i' : @Quiver.Hom (Words read) _ (.letter h') (.letter h)) (𝟙 _) := by
  intro A
  ext1
  change padPresentL R hV hp P pP ι χ (SymPlGH.Decision.Spaces.Words.real read A) (read h) *
      BimCat.mat (restrictPad i i' (read x ⊗ SymPlGH.Decision.Spaces.Words.real read A)) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ BimCat.mat (restrictPad i i' (SymPlGH.Decision.Spaces.Words.real read A))) *
      padPresentL R hV hp P pP ι (restrictChi BimCat.bimMonoidalDagger χ i)
        (SymPlGH.Decision.Spaces.Words.real read A) (read h')
  exact padPresentL_restrict R hV hp P pP ι χ hi hc i' _

/-- **The padded presentations of a probe letter with the restricted Morita factor and mate restrict those with the
Morita factor and mate** (right form). -/
theorem wordPadding_restrictsR (χ : D ⊗ read m ⟶ read m ⊗ read x)
    (hχ : χ ≫ BimCat.adj χ = 𝟙 _ ∧ BimCat.adj χ ≫ χ = 𝟙 _) (χ' : read h ⊗ D ⟶ read x ⊗ read h)
    (hχ' : χ' ≫ BimCat.adj χ' = 𝟙 _ ∧ BimCat.adj χ' ≫ χ' = 𝟙 _) (iso : ι ≫ BimCat.adj ι = 𝟙 D)
    (range : BimCat.adj ι ≫ ι = unitLeft z (FO R hV hp P pP)) (pF : UnitCommutes z (FO R hV hp P pP))
    (hM : unitLeft z (read m) = 𝟙 _) (hH : unitRight z (read h) = 𝟙 _)
    (lc : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m ◁ f = .letter m ◁ g → f = g)
    (rc : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h = g ▷ .letter h → f = g)
    {i : read m' ⟶ read m} (hi : i ≫ BimCat.adj i = 𝟙 _)
    (hc : χ ≫ ((BimCat.adj i ≫ i) ▷ read x) = (D ◁ (BimCat.adj i ≫ i)) ≫ χ)
    {i' : read h' ⟶ read h} (hi' : i' ≫ BimCat.adj i' = 𝟙 _)
    (hc' : χ' ≫ (read x ◁ (BimCat.adj i' ≫ i')) = ((BimCat.adj i' ≫ i') ▷ D) ≫ χ')
    (hM' : unitLeft z (read m') = 𝟙 _) (hH' : unitRight z (read h') = 𝟙 _)
    (lc' : ∀ {A B : Words read} {f g : A ⟶ B}, .letter m' ◁ f = .letter m' ◁ g → f = g)
    (rc' : ∀ {A B : Words read} {f g : A ⟶ B}, f ▷ .letter h' = g ▷ .letter h' → f = g) :
    RestrictsR (wordPadding R hV hp P pP ι χ hχ χ' hχ' iso range pF hM hH lc rc)
      (wordPadding R hV hp P pP ι (restrictChi BimCat.bimMonoidalDagger χ i)
        (restrictChi_unitary (d := BimCat.bimMonoidalDagger) χ hχ hi hc)
        (restrictMate BimCat.bimMonoidalDagger χ' i')
        (restrictMate_unitary (d := BimCat.bimMonoidalDagger) χ' hχ' hi' hc') iso range pF hM' hH' lc' rc')
      (InducedCategory.homMk i : @Quiver.Hom (Words read) _ (.letter m') (.letter m))
      (InducedCategory.homMk i' : @Quiver.Hom (Words read) _ (.letter h') (.letter h)) (𝟙 _) := by
  intro A
  ext1
  change padPresentR R hV hp P pP ι χ' (read m) (SymPlGH.Decision.Spaces.Words.real read A) *
      BimCat.mat (restrictPad i i' (SymPlGH.Decision.Spaces.Words.real read A ⊗ read x)) =
    (BimCat.mat (restrictPad i i' (SymPlGH.Decision.Spaces.Words.real read A)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      padPresentR R hV hp P pP ι (restrictMate BimCat.bimMonoidalDagger χ' i') (read m')
        (SymPlGH.Decision.Spaces.Words.real read A)
  exact padPresentR_restrict R hV hp P pP ι χ' hi' hc' i _

end WordPadding

end SymPlGH.Evaluation.Odd.Fine
