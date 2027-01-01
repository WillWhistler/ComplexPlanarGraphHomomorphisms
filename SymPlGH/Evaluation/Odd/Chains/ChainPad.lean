module

public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Chains.CornerSplitIso
public import SymPlGH.Evaluation.Odd.Chains.PaddingTwo

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain on the pad, and the descent of a crossing through the pads (Lemma 15.16)

See Lemma 15.16 and its proof (`χ(d ⊗ p v) = p v ⊗ u(d)` defines the seed gauge; through `W = Np ⊗_A M`
the chain is `b` on `N` and the corner passage on `M`; the padding `M := pW`, with the left presentation through
`χ`) and Lemma 15.17 (both sides intertwine the passage through `eW`).

* `coact`: the coaction `m ↦ Σ c₁ ⊗ c₂ m` of a special dagger Frobenius algebra `N` on a left module, through the
  coproduct of its unit; `pass2_coact`: a passage of `P` through `N` passing the unit and the coproduct, followed by a
  passage through the module natural for the action with that twist, passes the coaction;
* `MoritaWire.ι_adj_act`: for a dagger left action on `W` and a map `ι : M → W`, `ι` followed by the adjoint of the
  action of `N` on `M` is the coaction through the compressed action;
* `ChainSquares.whiskerLeft_chain_of_coact`, `ShoreData.whiskerLeft_chain_of_coact`: **the chain on the pad**: a map
  `j : M → W` carried by the splitting of the wire to a multiple of the coaction satisfies `(1_P ⊗ j) R = c (j ⊗ 1_P)`,
  `c = (u^* ⊗ 1) χ` the corner passage; `ShorePackages.cut_wireSplit`: the cut wire `M = zW` of a shore is such a map;
  `ShoreData.transport_whiskerLeft_chain`, `BimCat.shoreDataT_whiskerLeft_chain`: the same for a shore read on an
  isomorphic wire; `whiskerLeft_comp_pad`: the passage on a pad restricted to a sub-pad through the restricted factor;
* `padPair`, `tensorLeft_pad`, `descent_of_natural`: **the descent of a crossing through the pads**: for chains `R`, `S`
  of two probes `P`, `Q` whose restrictions to a pad `j : E → W` are `(u_P^* ⊗ 1) χ_P (j ⊗ 1)` and
  `(u_Q^* ⊗ 1) χ_Q (j ⊗ 1)`, a crossing `C : P ⊗ Q → Q ⊗ P` natural for the cabled chains satisfies
  `((u_P ⊗ u_Q) C (u_Q ⊗ u_P)^* ⊗ 1_E) χ_(QP) = χ_(PQ) (1_E ⊗ C)`, `χ_(PQ)` the cabled pad factors.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The coaction of `N` through the coproduct of its unit**: `m ↦ Σ c₁ ⊗ c₂ m` for a left action `la` of `N`. -/
def coact (N : FrobeniusAlgebra d) {Y : C} (la : N.obj ⊗ Y ⟶ Y) : Y ⟶ N.obj ⊗ Y :=
  (λ_ Y).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ Y) ≫ (α_ N.obj N.obj Y).hom ≫ (N.obj ◁ la)

/-- **A passage passes the coaction** (in the proof of Lemma 15.16): if `t` passes the unit and the coproduct of
`N`, and the passage `βY` is natural for the action with the twist `t`, the passage of `P` through `N ⊗ Y`
intertwines the coaction. -/
theorem pass2_coact {N : FrobeniusAlgebra d} {P Y : C} {t : P ⊗ N.obj ⟶ N.obj ⊗ P} {βY : P ⊗ Y ⟶ Y ⊗ P}
    {la : N.obj ⊗ Y ⟶ Y}
    (t_unit : (ρ_ P).inv ≫ (P ◁ N.unit) ≫ t = (λ_ P).inv ≫ (N.unit ▷ P))
    (t_comul : t ≫ (d.adjoint N.mul ▷ P) = (P ◁ d.adjoint N.mul) ≫ (α_ P N.obj N.obj).inv ≫
      (t ▷ N.obj) ≫ (α_ N.obj P N.obj).hom ≫ (N.obj ◁ t) ≫ (α_ N.obj N.obj P).inv)
    (hY : (P ◁ la) ≫ βY = pass2 t βY ≫ (la ▷ P)) :
    (P ◁ coact N la) ≫ pass2 t βY = βY ≫ (coact N la ▷ P) := by
  have tc : (ρ_ P).inv ≫ (P ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ P N.obj N.obj).inv ≫ (t ▷ N.obj) ≫
      (α_ N.obj P N.obj).hom ≫ (N.obj ◁ t) ≫ (α_ N.obj N.obj P).inv =
        (λ_ P).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ P) := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← t_comul, ← Category.assoc (P ◁ N.unit), ← Category.assoc, ← Category.assoc (ρ_ P).inv]
    simp only [Category.assoc]
    rw [reassoc_of% t_unit, MonoidalCategory.comp_whiskerRight]
  have hc : (P ◁ ((λ_ Y).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ Y) ≫ (α_ N.obj N.obj Y).hom)) ≫
      pass2 t (pass2 t βY) =
        βY ≫ (((λ_ Y).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ Y) ≫ (α_ N.obj N.obj Y).hom) ▷ P) := by
    calc (P ◁ ((λ_ Y).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ Y) ≫ (α_ N.obj N.obj Y).hom)) ≫
          pass2 t (pass2 t βY)
        = ((((ρ_ P).inv ≫ (P ◁ (N.unit ≫ d.adjoint N.mul)) ≫ (α_ P N.obj N.obj).inv ≫ (t ▷ N.obj) ≫
            (α_ N.obj P N.obj).hom ≫ (N.obj ◁ t) ≫ (α_ N.obj N.obj P).inv) ▷ Y) ≫
            (α_ (N.obj ⊗ N.obj) P Y).hom ≫ ((N.obj ⊗ N.obj) ◁ βY) ≫ (α_ (N.obj ⊗ N.obj) Y P).inv ≫
            ((α_ N.obj N.obj Y).hom ▷ P)) := by
          unfold pass2; monoidal
      _ = (((λ_ P).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ P)) ▷ Y) ≫ (α_ (N.obj ⊗ N.obj) P Y).hom ≫
            ((N.obj ⊗ N.obj) ◁ βY) ≫ (α_ (N.obj ⊗ N.obj) Y P).inv ≫ ((α_ N.obj N.obj Y).hom ▷ P) := by
          rw [tc]
      _ = (λ_ (P ⊗ Y)).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ (P ⊗ Y)) ≫ ((N.obj ⊗ N.obj) ◁ βY) ≫
            (α_ (N.obj ⊗ N.obj) Y P).inv ≫ ((α_ N.obj N.obj Y).hom ▷ P) := by monoidal
      _ = (λ_ (P ⊗ Y)).inv ≫ (𝟙_ C ◁ βY) ≫ ((N.unit ≫ d.adjoint N.mul) ▷ (Y ⊗ P)) ≫
            (α_ (N.obj ⊗ N.obj) Y P).inv ≫ ((α_ N.obj N.obj Y).hom ▷ P) := by
          rw [← MonoidalCategory.whisker_exchange_assoc]
      _ = _ := by
          rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]; monoidal
  have hY' := pass2_natR t la hY
  have e : coact N la =
      ((λ_ Y).inv ≫ ((N.unit ≫ d.adjoint N.mul) ▷ Y) ≫ (α_ N.obj N.obj Y).hom) ≫ (N.obj ◁ la) := by
    unfold coact; simp only [Category.assoc]
  rw [e, MonoidalCategory.whiskerLeft_comp, Category.assoc, hY', reassoc_of% hc,
    ← MonoidalCategory.comp_whiskerRight]

/-- **The pad factors of two letters, cabled**: `(D₁ ⊗ D₂) ⊗ E → D₁ ⊗ (E ⊗ X₂) → (E ⊗ X₁) ⊗ X₂`. -/
def padPair {D₁ D₂ E X₁ X₂ : C} (χ₁ : D₁ ⊗ E ⟶ E ⊗ X₁) (χ₂ : D₂ ⊗ E ⟶ E ⊗ X₂) :
    (D₁ ⊗ D₂) ⊗ E ⟶ E ⊗ (X₁ ⊗ X₂) :=
  (α_ D₁ D₂ E).hom ≫ (D₁ ◁ χ₂) ≫ (α_ D₁ E X₂).inv ≫ (χ₁ ▷ X₂) ≫ (α_ E X₁ X₂).hom

/-- **The cabled chains on a pad** (Lemma 15.16): if the chains of `P` and `Q` restricted to the pad `j` are the pad
factors after the adjoint gauges, so is the passage of `P ⊗ Q`, with the cabled pad factors. -/
theorem tensorLeft_pad {P Q W E D₁ D₂ : C} (R : Passage d P W) (S : Passage d Q W) {j : E ⟶ W}
    {u₁ : D₁ ⟶ P} {u₂ : D₂ ⟶ Q} {χ₁ : D₁ ⊗ E ⟶ E ⊗ P} {χ₂ : D₂ ⊗ E ⟶ E ⊗ Q}
    (h₁ : (P ◁ j) ≫ R.map = (d.adjoint u₁ ▷ E) ≫ χ₁ ≫ (j ▷ P))
    (h₂ : (Q ◁ j) ≫ S.map = (d.adjoint u₂ ▷ E) ≫ χ₂ ≫ (j ▷ Q)) :
    ((P ⊗ Q) ◁ j) ≫ (R.tensorLeft S).map =
      ((d.adjoint u₁ ⊗ₘ d.adjoint u₂) ▷ E) ≫ padPair χ₁ χ₂ ≫ (j ▷ (P ⊗ Q)) := by
  calc ((P ⊗ Q) ◁ j) ≫ (R.tensorLeft S).map
      = (α_ P Q E).hom ≫ (P ◁ ((Q ◁ j) ≫ S.map)) ≫ (α_ P W Q).inv ≫ (R.map ▷ Q) ≫ (α_ W P Q).hom := by
        simp only [Passage.tensorLeft]; monoidal
    _ = (α_ P Q E).hom ≫ (P ◁ (d.adjoint u₂ ▷ E)) ≫ (P ◁ χ₂) ≫ (α_ P E Q).inv ≫
          (((P ◁ j) ≫ R.map) ▷ Q) ≫ (α_ W P Q).hom := by
        rw [h₂]; monoidal
    _ = (α_ P Q E).hom ≫ (P ◁ (d.adjoint u₂ ▷ E)) ≫ ((P ◁ χ₂) ≫ (d.adjoint u₁ ▷ (E ⊗ Q))) ≫
          (α_ D₁ E Q).inv ≫ (χ₁ ▷ Q) ≫ (α_ E P Q).hom ≫ (j ▷ (P ⊗ Q)) := by
        rw [h₁]; monoidal
    _ = (α_ P Q E).hom ≫ (P ◁ (d.adjoint u₂ ▷ E)) ≫ ((d.adjoint u₁ ▷ (D₂ ⊗ E)) ≫ (D₁ ◁ χ₂)) ≫
          (α_ D₁ E Q).inv ≫ (χ₁ ▷ Q) ≫ (α_ E P Q).hom ≫ (j ▷ (P ⊗ Q)) := by
        rw [MonoidalCategory.whisker_exchange]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def']; unfold padPair; monoidal

/-- **The descent of a crossing through the pads** (Lemmas 15.17 and 15.16): if the chains of two probes restricted to a
pad are the pad factors after the adjoint gauges, a crossing natural for the cabled chains is carried by the cabled
pad factors to its compression by the gauges, tensored with the pad. -/
theorem descent_of_natural {P Q W E D₁ D₂ : C} (R : Passage d P W) (S : Passage d Q W) {j : E ⟶ W}
    (hj : j ≫ d.adjoint j = 𝟙 E) {u₁ : D₁ ⟶ P} {u₂ : D₂ ⟶ Q} (hu₁ : u₁ ≫ d.adjoint u₁ = 𝟙 D₁)
    (hu₂ : u₂ ≫ d.adjoint u₂ = 𝟙 D₂) {χ₁ : D₁ ⊗ E ⟶ E ⊗ P} {χ₂ : D₂ ⊗ E ⟶ E ⊗ Q}
    (h₁ : (P ◁ j) ≫ R.map = (d.adjoint u₁ ▷ E) ≫ χ₁ ≫ (j ▷ P))
    (h₂ : (Q ◁ j) ≫ S.map = (d.adjoint u₂ ▷ E) ≫ χ₂ ≫ (j ▷ Q))
    {c : P ⊗ Q ⟶ Q ⊗ P} (hc : Detectors.ObjNatural (R.tensorLeft S) (S.tensorLeft R) c) :
    (((u₁ ⊗ₘ u₂) ≫ c ≫ (d.adjoint u₂ ⊗ₘ d.adjoint u₁)) ▷ E) ≫ padPair χ₂ χ₁ =
      padPair χ₁ χ₂ ≫ (E ◁ c) := by
  have hPQ := tensorLeft_pad R S h₁ h₂
  have hQP := tensorLeft_pad S R h₂ h₁
  have key : ((c ▷ E) ≫ ((d.adjoint u₂ ⊗ₘ d.adjoint u₁) ▷ E) ≫ padPair χ₂ χ₁) ≫ (j ▷ (Q ⊗ P)) =
      (((d.adjoint u₁ ⊗ₘ d.adjoint u₂) ▷ E) ≫ padPair χ₁ χ₂ ≫ (E ◁ c)) ≫ (j ▷ (Q ⊗ P)) := by
    have e := congrArg (((P ⊗ Q) ◁ j) ≫ ·) hc
    calc ((c ▷ E) ≫ ((d.adjoint u₂ ⊗ₘ d.adjoint u₁) ▷ E) ≫ padPair χ₂ χ₁) ≫ (j ▷ (Q ⊗ P))
        = (c ▷ E) ≫ ((Q ⊗ P) ◁ j) ≫ (S.tensorLeft R).map := by
          rw [hQP]; simp only [Category.assoc]
      _ = ((P ⊗ Q) ◁ j) ≫ (c ▷ W) ≫ (S.tensorLeft R).map := by
          rw [← MonoidalCategory.whisker_exchange_assoc]
      _ = ((P ⊗ Q) ◁ j) ≫ (R.tensorLeft S).map ≫ (W ◁ c) := e
      _ = ((d.adjoint u₁ ⊗ₘ d.adjoint u₂) ▷ E) ≫ padPair χ₁ χ₂ ≫ (j ▷ (P ⊗ Q)) ≫ (W ◁ c) := by
          rw [reassoc_of% hPQ]
      _ = (((d.adjoint u₁ ⊗ₘ d.adjoint u₂) ▷ E) ≫ padPair χ₁ χ₂ ≫ (E ◁ c)) ≫ (j ▷ (Q ⊗ P)) := by
          rw [← MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
  have cancel : ∀ {Y X : C} (f g : Y ⟶ E ⊗ X), f ≫ (j ▷ X) = g ≫ (j ▷ X) → f = g := by
    intro Y X f g h
    have e := congrArg (· ≫ (d.adjoint j ▷ X)) h
    simp only [Category.assoc] at e
    rwa [← MonoidalCategory.comp_whiskerRight, hj, MonoidalCategory.id_whiskerRight, Category.comp_id,
      Category.comp_id] at e
  have key' := cancel _ _ key
  have hu : (u₁ ⊗ₘ u₂) ≫ (d.adjoint u₁ ⊗ₘ d.adjoint u₂) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hu₁, hu₂, MonoidalCategory.id_tensorHom_id]
  calc (((u₁ ⊗ₘ u₂) ≫ c ≫ (d.adjoint u₂ ⊗ₘ d.adjoint u₁)) ▷ E) ≫ padPair χ₂ χ₁
      = ((u₁ ⊗ₘ u₂) ▷ E) ≫ ((c ▷ E) ≫ ((d.adjoint u₂ ⊗ₘ d.adjoint u₁) ▷ E) ≫ padPair χ₂ χ₁) := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = ((u₁ ⊗ₘ u₂) ▷ E) ≫ ((d.adjoint u₁ ⊗ₘ d.adjoint u₂) ▷ E) ≫ padPair χ₁ χ₂ ≫ (E ◁ c) := by
        rw [key']
    _ = padPair χ₁ χ₂ ≫ (E ◁ c) := by
        rw [← MonoidalCategory.comp_whiskerRight_assoc, hu, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- **A passage on a pad, restricted to a sub-pad** (Lemma 15.16): if the passage `R` on the pad `j` is
`(u^* ⊗ 1) χ (j ⊗ 1)` and `χ` commutes with the range projection of an isometry `i`, the passage on `i j` is
`(u^* ⊗ 1) χ_i (i j ⊗ 1)` with the restricted factor `χ_i = (1 ⊗ i) χ (i^* ⊗ 1)`.
-/
theorem whiskerLeft_comp_pad {P M M' W D : C} {R : P ⊗ W ⟶ W ⊗ P} {j : M ⟶ W} {i : M' ⟶ M} {u : D ⟶ P}
    {χ : D ⊗ M ⟶ M ⊗ P} (hi : i ≫ d.adjoint i = 𝟙 M')
    (hcomm : χ ≫ ((d.adjoint i ≫ i) ▷ P) = (D ◁ (d.adjoint i ≫ i)) ≫ χ)
    (h : (P ◁ j) ≫ R = ((d.adjoint u ▷ M) ≫ χ) ≫ (j ▷ P)) {k : M' ⟶ W} (hk : i ≫ j = k)
    {χ' : D ⊗ M' ⟶ M' ⊗ P} (hχ' : (D ◁ i) ≫ χ ≫ (d.adjoint i ▷ P) = χ') :
    (P ◁ k) ≫ R = (d.adjoint u ▷ M') ≫ χ' ≫ (k ▷ P) := by
  subst hk hχ'
  have e1 : (D ◁ i) ≫ χ = ((D ◁ i) ≫ χ ≫ (d.adjoint i ▷ P)) ≫ (i ▷ P) := by
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight, hcomm, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← Category.assoc i, hi, Category.id_comp]
  calc (P ◁ (i ≫ j)) ≫ R = (P ◁ i) ≫ ((P ◁ j) ≫ R) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = ((P ◁ i) ≫ (d.adjoint u ▷ M)) ≫ χ ≫ (j ▷ P) := by rw [h]; simp only [Category.assoc]
    _ = (d.adjoint u ▷ M') ≫ ((D ◁ i) ≫ χ) ≫ (j ▷ P) := by
        rw [MonoidalCategory.whisker_exchange]; simp only [Category.assoc]
    _ = _ := by rw [e1]; simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **A pad on which a central idempotent acts as the identity absorbs it on two letters commuting with it**:
`(e_{D₁} ⊗ e_{D₂}) ⊗ 1_E = 1` when `e` acts as the identity on the left of `E`. -/
theorem tensorHom_unitLeft_whiskerRight {D₁ D₂ E : C} {e : 𝟙_ C ⟶ 𝟙_ C} (h₁ : UnitCommutes e D₁)
    (h₂ : UnitCommutes e D₂) (hE : unitLeft e E = 𝟙 E) :
    (unitLeft e D₁ ⊗ₘ unitLeft e D₂) ▷ E = 𝟙 _ := by
  have a : unitLeft e D₂ ▷ E = 𝟙 _ := by
    rw [unitLeft_eq_unitRight h₂, MoritaWire.unitRight_whisker, hE, MonoidalCategory.whiskerLeft_id]
  have b : unitLeft e D₁ ▷ (D₂ ⊗ E) = 𝟙 _ := by
    rw [unitLeft_eq_unitRight h₁, MoritaWire.unitRight_whisker, MoritaWire.unitLeft_tensor, a,
      MonoidalCategory.whiskerLeft_id]
  calc (unitLeft e D₁ ⊗ₘ unitLeft e D₂) ▷ E
      = (α_ D₁ D₂ E).hom ≫ (unitLeft e D₁ ▷ (D₂ ⊗ E)) ≫ (D₁ ◁ (unitLeft e D₂ ▷ E)) ≫ (α_ D₁ D₂ E).inv := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ := by
        rw [a, b, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp, Iso.hom_inv_id]

/-- Maps with equal cuts by projections absorbed by a pad are equal after tensoring with the pad. -/
theorem whiskerRight_eq_of_cut {X Y E : C} {π : X ⟶ X} {π' : Y ⟶ Y} (hπ : π ▷ E = 𝟙 _) (hπ' : π' ▷ E = 𝟙 _)
    {f g : X ⟶ Y} (h : π ≫ f ≫ π' = π ≫ g ≫ π') : f ▷ E = g ▷ E := by
  calc f ▷ E = (π ▷ E) ≫ (f ▷ E) ≫ (π' ▷ E) := by rw [hπ, hπ', Category.id_comp, Category.comp_id]
    _ = (π ≫ f ≫ π') ▷ E := by simp only [MonoidalCategory.comp_whiskerRight]
    _ = (π ≫ g ≫ π') ▷ E := by rw [h]
    _ = g ▷ E := by
        simp only [MonoidalCategory.comp_whiskerRight]; rw [hπ, hπ', Category.id_comp, Category.comp_id]

/-- **The cut of a crossing through the corners, read through gauges** (Lemma 15.16: `eP = e calA`):
for a crossing `c` whose restriction to the corners `A`, `B` is the cut
`(s₁ ⊗ s₂) T (s₂^* ⊗ s₁^*)` of `T`, and gauges `u_i` whose composites with the corner inclusions are those of the
isometries `k_i` and the corners `s_i`, the cuts by `e` of `(u₁ ⊗ u₂) c (u₂ ⊗ u₁)^*` and of `(k₁ ⊗ k₂) T (k₂ ⊗ k₁)^*`
agree. -/
theorem corner_cut_eq {P Q D₁ D₂ A B Z₁ Z₂ : C} {iA : A ⟶ P} {iB : B ⟶ Q} {u₁ : D₁ ⟶ P} {u₂ : D₂ ⟶ Q}
    {k₁ : D₁ ⟶ Z₁} {k₂ : D₂ ⟶ Z₂} {s₁ : A ⟶ Z₁} {s₂ : B ⟶ Z₂} {T : Z₁ ⊗ Z₂ ⟶ Z₂ ⊗ Z₁} {c : P ⊗ Q ⟶ Q ⊗ P}
    {e : 𝟙_ C ⟶ 𝟙_ C} (he : e ≫ e = e) (hea : d.adjoint e = e)
    (hc : (iA ⊗ₘ iB) ≫ c = ((s₁ ⊗ₘ s₂) ≫ T ≫ (d.adjoint s₂ ⊗ₘ d.adjoint s₁)) ≫ (iB ⊗ₘ iA))
    (h₁ : u₁ ≫ d.adjoint iA = unitLeft e D₁ ≫ k₁ ≫ d.adjoint s₁)
    (h₂ : u₂ ≫ d.adjoint iB = unitLeft e D₂ ≫ k₂ ≫ d.adjoint s₂)
    (hA : d.adjoint iA ≫ iA = unitLeft e P) (hB : d.adjoint iB ≫ iB = unitLeft e Q)
    (hs₁ : d.adjoint s₁ ≫ s₁ = unitLeft e Z₁) (hs₂ : d.adjoint s₂ ≫ s₂ = unitLeft e Z₂) :
    (unitLeft e D₁ ⊗ₘ unitLeft e D₂) ≫ ((u₁ ⊗ₘ u₂) ≫ c ≫ (d.adjoint u₂ ⊗ₘ d.adjoint u₁)) ≫
        (unitLeft e D₂ ⊗ₘ unitLeft e D₁) =
      (unitLeft e D₁ ⊗ₘ unitLeft e D₂) ≫ ((k₁ ⊗ₘ k₂) ≫ T ≫ (d.adjoint k₂ ⊗ₘ d.adjoint k₁)) ≫
        (unitLeft e D₂ ⊗ₘ unitLeft e D₁) := by
  have h₁' : iA ≫ d.adjoint u₁ = s₁ ≫ d.adjoint k₁ ≫ unitLeft e D₁ := by
    have t := congrArg d.adjoint h₁
    simp only [d.adjoint_comp, d.adjoint_adjoint, unitLeft_adjoint, hea, Category.assoc] at t
    exact t
  have h₂' : iB ≫ d.adjoint u₂ = s₂ ≫ d.adjoint k₂ ≫ unitLeft e D₂ := by
    have t := congrArg d.adjoint h₂
    simp only [d.adjoint_comp, d.adjoint_adjoint, unitLeft_adjoint, hea, Category.assoc] at t
    exact t
  have p₁ : unitLeft e D₁ ≫ u₁ = (unitLeft e D₁ ≫ k₁ ≫ d.adjoint s₁) ≫ iA := by
    rw [unitLeft_natural, ← hA, ← Category.assoc, h₁]
  have p₂ : unitLeft e D₂ ≫ u₂ = (unitLeft e D₂ ≫ k₂ ≫ d.adjoint s₂) ≫ iB := by
    rw [unitLeft_natural, ← hB, ← Category.assoc, h₂]
  have q₁ : iA ≫ d.adjoint u₁ ≫ unitLeft e D₁ = s₁ ≫ d.adjoint k₁ ≫ unitLeft e D₁ := by
    rw [← Category.assoc, h₁', Category.assoc, Category.assoc, unitLeft_idem' he]
  have q₂ : iB ≫ d.adjoint u₂ ≫ unitLeft e D₂ = s₂ ≫ d.adjoint k₂ ≫ unitLeft e D₂ := by
    rw [← Category.assoc, h₂', Category.assoc, Category.assoc, unitLeft_idem' he]
  have l₁ : (unitLeft e D₁ ≫ k₁ ≫ d.adjoint s₁) ≫ s₁ = unitLeft e D₁ ≫ k₁ := by
    rw [Category.assoc, Category.assoc, hs₁, ← unitLeft_natural, ← Category.assoc, unitLeft_idem' he]
  have l₂ : (unitLeft e D₂ ≫ k₂ ≫ d.adjoint s₂) ≫ s₂ = unitLeft e D₂ ≫ k₂ := by
    rw [Category.assoc, Category.assoc, hs₂, ← unitLeft_natural, ← Category.assoc, unitLeft_idem' he]
  have r₁ : d.adjoint s₁ ≫ s₁ ≫ d.adjoint k₁ ≫ unitLeft e D₁ = d.adjoint k₁ ≫ unitLeft e D₁ := by
    rw [← Category.assoc, hs₁, ← Category.assoc, unitLeft_natural, Category.assoc, unitLeft_idem' he]
  have r₂ : d.adjoint s₂ ≫ s₂ ≫ d.adjoint k₂ ≫ unitLeft e D₂ = d.adjoint k₂ ≫ unitLeft e D₂ := by
    rw [← Category.assoc, hs₂, ← Category.assoc, unitLeft_natural, Category.assoc, unitLeft_idem' he]
  calc (unitLeft e D₁ ⊗ₘ unitLeft e D₂) ≫ ((u₁ ⊗ₘ u₂) ≫ c ≫ (d.adjoint u₂ ⊗ₘ d.adjoint u₁)) ≫
        (unitLeft e D₂ ⊗ₘ unitLeft e D₁)
      = ((unitLeft e D₁ ≫ u₁) ⊗ₘ (unitLeft e D₂ ≫ u₂)) ≫ c ≫
          ((d.adjoint u₂ ≫ unitLeft e D₂) ⊗ₘ (d.adjoint u₁ ≫ unitLeft e D₁)) := by
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]
    _ = ((unitLeft e D₁ ≫ k₁ ≫ d.adjoint s₁) ⊗ₘ (unitLeft e D₂ ≫ k₂ ≫ d.adjoint s₂)) ≫
          ((iA ⊗ₘ iB) ≫ c) ≫ ((d.adjoint u₂ ≫ unitLeft e D₂) ⊗ₘ (d.adjoint u₁ ≫ unitLeft e D₁)) := by
        rw [p₁, p₂, ← MonoidalCategory.tensorHom_comp_tensorHom]; simp only [Category.assoc]
    _ = ((unitLeft e D₁ ≫ k₁ ≫ d.adjoint s₁) ⊗ₘ (unitLeft e D₂ ≫ k₂ ≫ d.adjoint s₂)) ≫ (s₁ ⊗ₘ s₂) ≫ T ≫
          (d.adjoint s₂ ⊗ₘ d.adjoint s₁) ≫
          ((iB ≫ d.adjoint u₂ ≫ unitLeft e D₂) ⊗ₘ (iA ≫ d.adjoint u₁ ≫ unitLeft e D₁)) := by
        rw [hc]
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    _ = ((unitLeft e D₁ ≫ k₁) ⊗ₘ (unitLeft e D₂ ≫ k₂)) ≫ T ≫
          ((d.adjoint k₂ ≫ unitLeft e D₂) ⊗ₘ (d.adjoint k₁ ≫ unitLeft e D₁)) := by
        rw [q₁, q₂, MonoidalCategory.tensorHom_comp_tensorHom_assoc, l₁, l₂,
          MonoidalCategory.tensorHom_comp_tensorHom, r₁, r₂]
    _ = _ := by
        simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The cabled pad factors are unitary** when the pad factors are. -/
theorem padPair_unitary {D₁ D₂ E X₁ X₂ : C} {χ₁ : D₁ ⊗ E ⟶ E ⊗ X₁} {χ₂ : D₂ ⊗ E ⟶ E ⊗ X₂}
    (hχ₁ : χ₁ ≫ d.adjoint χ₁ = 𝟙 _ ∧ d.adjoint χ₁ ≫ χ₁ = 𝟙 _)
    (hχ₂ : χ₂ ≫ d.adjoint χ₂ = 𝟙 _ ∧ d.adjoint χ₂ ≫ χ₂ = 𝟙 _) :
    padPair χ₁ χ₂ ≫ d.adjoint (padPair χ₁ χ₂) = 𝟙 _ ∧ d.adjoint (padPair χ₁ χ₂) ≫ padPair χ₁ χ₂ = 𝟙 _ := by
  constructor
  · simp only [padPair, Detectors.LiftDagger.adjoint_comp', Detectors.LiftDagger.adjoint_whiskerLeft',
      Detectors.LiftDagger.adjoint_whiskerRight', Detectors.LiftDagger.adjoint_associator_hom,
      Detectors.LiftDagger.adjoint_associator_inv, Category.assoc]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hχ₁.1,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hχ₂.1, MonoidalCategory.whiskerLeft_id, Iso.hom_inv_id]
  · simp only [padPair, Detectors.LiftDagger.adjoint_comp', Detectors.LiftDagger.adjoint_whiskerLeft',
      Detectors.LiftDagger.adjoint_whiskerRight', Detectors.LiftDagger.adjoint_associator_hom,
      Detectors.LiftDagger.adjoint_associator_inv, Category.assoc]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hχ₂.2,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hχ₁.2, MonoidalCategory.id_whiskerRight, Iso.inv_hom_id]

/-- **The two-letter left padding change through two pad factors is the adjoint of their cable** between coherence
isomorphisms (Lemma 15.16). -/
theorem padLeftMap_pair_eq {M D₁ D₂ X₁ X₂ : C} (χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁) (χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂) (W H : C) :
    ((M ◁ (α_ X₁ X₂ W).hom) ▷ H) ≫ padLeftMap d χ₁ (X₂ ⊗ W) H ≫ (D₁ ◁ padLeftMap d χ₂ W H) =
      ((α_ M (X₁ ⊗ X₂) W).inv ▷ H) ≫ ((d.adjoint (padPair χ₁ χ₂) ▷ W) ▷ H) ≫
        ((α_ (D₁ ⊗ D₂) M W).hom ▷ H) ≫ (α_ (D₁ ⊗ D₂) (M ⊗ W) H).hom ≫ (α_ D₁ D₂ ((M ⊗ W) ⊗ H)).hom := by
  simp only [padLeftMap, padPair, Detectors.LiftDagger.adjoint_comp', Detectors.LiftDagger.adjoint_whiskerLeft',
    Detectors.LiftDagger.adjoint_whiskerRight', Detectors.LiftDagger.adjoint_associator_hom,
    Detectors.LiftDagger.adjoint_associator_inv, Category.assoc]
  monoidal

/-- **A crossing descended through the cabled pad factors is carried by the two-letter left padding changes**
(Lemmas 15.16 and 15.17): if `(g ⊗ 1_M) χ_(21) = χ_(12) (1_M ⊗ c)` with unitary pad factors, the padded
`c` is carried by the two-letter padding changes to `g`. -/
theorem padLeftMap_pair_descent {M D₁ D₂ X₁ X₂ : C} {χ₁ : D₁ ⊗ M ⟶ M ⊗ X₁} {χ₂ : D₂ ⊗ M ⟶ M ⊗ X₂}
    (hχ₁ : χ₁ ≫ d.adjoint χ₁ = 𝟙 _ ∧ d.adjoint χ₁ ≫ χ₁ = 𝟙 _)
    (hχ₂ : χ₂ ≫ d.adjoint χ₂ = 𝟙 _ ∧ d.adjoint χ₂ ≫ χ₂ = 𝟙 _)
    {c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁} {g : D₁ ⊗ D₂ ⟶ D₂ ⊗ D₁}
    (h : (g ▷ M) ≫ padPair χ₂ χ₁ = padPair χ₁ χ₂ ≫ (M ◁ c)) (W H : C) :
    ((M ◁ (c ▷ W)) ▷ H) ≫
        (((M ◁ (α_ X₂ X₁ W).hom) ▷ H) ≫ padLeftMap d χ₂ (X₁ ⊗ W) H ≫ (D₂ ◁ padLeftMap d χ₁ W H)) =
      (((M ◁ (α_ X₁ X₂ W).hom) ▷ H) ≫ padLeftMap d χ₁ (X₂ ⊗ W) H ≫ (D₁ ◁ padLeftMap d χ₂ W H)) ≫
        (α_ D₁ D₂ ((M ⊗ W) ⊗ H)).inv ≫ (g ▷ ((M ⊗ W) ⊗ H)) ≫ (α_ D₂ D₁ ((M ⊗ W) ⊗ H)).hom := by
  have u₁₂ := padPair_unitary (d := d) hχ₁ hχ₂
  have u₂₁ := padPair_unitary (d := d) hχ₂ hχ₁
  have key : (M ◁ c) ≫ d.adjoint (padPair χ₂ χ₁) = d.adjoint (padPair χ₁ χ₂) ≫ (g ▷ M) := by
    calc (M ◁ c) ≫ d.adjoint (padPair χ₂ χ₁)
        = d.adjoint (padPair χ₁ χ₂) ≫ (padPair χ₁ χ₂ ≫ (M ◁ c)) ≫ d.adjoint (padPair χ₂ χ₁) := by
          simp only [Category.assoc]; rw [reassoc_of% u₁₂.2]
      _ = d.adjoint (padPair χ₁ χ₂) ≫ (g ▷ M) ≫ padPair χ₂ χ₁ ≫ d.adjoint (padPair χ₂ χ₁) := by
          rw [← h]; simp only [Category.assoc]
      _ = d.adjoint (padPair χ₁ χ₂) ≫ (g ▷ M) := by rw [u₂₁.1, Category.comp_id]
  rw [padLeftMap_pair_eq, padLeftMap_pair_eq]
  have e1 : ((M ◁ (c ▷ W)) ▷ H) ≫ ((α_ M (X₂ ⊗ X₁) W).inv ▷ H) =
      ((α_ M (X₁ ⊗ X₂) W).inv ▷ H) ≫ (((M ◁ c) ▷ W) ▷ H) := by
    rw [← MonoidalCategory.comp_whiskerRight, MonoidalCategory.associator_inv_naturality_middle,
      MonoidalCategory.comp_whiskerRight]
  have e2 : (((M ◁ c) ▷ W) ▷ H) ≫ ((d.adjoint (padPair χ₂ χ₁) ▷ W) ▷ H) =
      ((d.adjoint (padPair χ₁ χ₂) ▷ W) ▷ H) ≫ (((g ▷ M) ▷ W) ▷ H) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, key,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight]
  rw [reassoc_of% e1, reassoc_of% e2]
  monoidal

/-- **A twist compressed by two isometries keeps their ranges** when each position commutes with the other carrier:
`(k₁ ⊗ k₂) T (k₂ ⊗ k₁)^* (k₂ ⊗ k₁) = (k₁ ⊗ k₂) T` for isometries `k_i` onto the cuts by `p_i`. -/
theorem twist_cut_range {D₁ D₂ Z₁ Z₂ : C} {k₁ : D₁ ⟶ Z₁} {k₂ : D₂ ⟶ Z₂} (T : Z₁ ⊗ Z₂ ⟶ Z₂ ⊗ Z₁)
    {p₁ p₂ : 𝟙_ C ⟶ 𝟙_ C} (hk₁ : k₁ ≫ d.adjoint k₁ = 𝟙 D₁) (hk₂ : k₂ ≫ d.adjoint k₂ = 𝟙 D₂)
    (hr₁ : d.adjoint k₁ ≫ k₁ = unitLeft p₁ Z₁) (hr₂ : d.adjoint k₂ ≫ k₂ = unitLeft p₂ Z₂)
    (c₁₂ : UnitCommutes p₁ Z₂) (c₂₁ : UnitCommutes p₂ Z₁) :
    ((k₁ ⊗ₘ k₂) ≫ T ≫ (d.adjoint k₂ ⊗ₘ d.adjoint k₁)) ≫ (k₂ ⊗ₘ k₁) = (k₁ ⊗ₘ k₂) ≫ T := by
  have r₁ : k₁ ≫ unitLeft p₁ Z₁ = k₁ := by rw [← hr₁, ← Category.assoc, hk₁, Category.id_comp]
  have r₂ : k₂ ≫ unitLeft p₂ Z₂ = k₂ := by rw [← hr₂, ← Category.assoc, hk₂, Category.id_comp]
  have e : (d.adjoint k₂ ⊗ₘ d.adjoint k₁) ≫ (k₂ ⊗ₘ k₁) = unitLeft p₂ (Z₂ ⊗ Z₁) ≫ unitLeft p₁ (Z₂ ⊗ Z₁) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hr₂, hr₁, MonoidalCategory.tensorHom_def,
      unitLeft_whiskerRight, ← MoritaWire.unitRight_whisker, ← unitLeft_eq_unitRight c₁₂, unitLeft_whiskerRight]
  have f₂ : (k₁ ⊗ₘ k₂) ≫ unitLeft p₂ (Z₁ ⊗ Z₂) = k₁ ⊗ₘ k₂ := by
    rw [← unitLeft_whiskerRight, unitLeft_eq_unitRight c₂₁, MoritaWire.unitRight_whisker,
      MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, r₂]
  have f₁ : (k₁ ⊗ₘ k₂) ≫ unitLeft p₁ (Z₁ ⊗ Z₂) = k₁ ⊗ₘ k₂ := by
    rw [← unitLeft_whiskerRight, MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, r₁]
  calc ((k₁ ⊗ₘ k₂) ≫ T ≫ (d.adjoint k₂ ⊗ₘ d.adjoint k₁)) ≫ (k₂ ⊗ₘ k₁)
      = (k₁ ⊗ₘ k₂) ≫ T ≫ unitLeft p₂ (Z₂ ⊗ Z₁) ≫ unitLeft p₁ (Z₂ ⊗ Z₁) := by
        rw [Category.assoc, Category.assoc, e]
    _ = ((k₁ ⊗ₘ k₂) ≫ unitLeft p₂ (Z₁ ⊗ Z₂)) ≫ unitLeft p₁ (Z₁ ⊗ Z₂) ≫ T := by
        have n₁ : T ≫ unitLeft p₂ (Z₂ ⊗ Z₁) = unitLeft p₂ (Z₁ ⊗ Z₂) ≫ T := (unitLeft_natural p₂ T).symm
        have n₂ : T ≫ unitLeft p₁ (Z₂ ⊗ Z₁) = unitLeft p₁ (Z₁ ⊗ Z₂) ≫ T := (unitLeft_natural p₁ T).symm
        rw [reassoc_of% n₁, n₂]; simp only [Category.assoc]
    _ = (k₁ ⊗ₘ k₂) ≫ T := by rw [f₂, ← Category.assoc, f₁]

namespace MoritaWire

variable {N : FrobeniusAlgebra d} {W M : C} {lam : N.obj ⊗ W ⟶ W}

/-- **The splitting of the wire on `M`** (Lemma 15.16): for a dagger left action of `N` on `W` and a map
`ι : M → W`, `ι` followed by the adjoint of the action of `N` on `M` is the coaction through the compressed action,
`m ↦ Σ c₁ ⊗ Γ(c₂ ⊗ m)`. -/
theorem ι_adj_act (ld : LeftDagger N lam) (ι : M ⟶ W) :
    ι ≫ d.adjoint (act N lam ι) = coact N (gam N lam ι) := by
  unfold LeftDagger at ld
  unfold gam
  unfold act coact
  rw [d.adjoint_comp, d.adjoint_whiskerLeft, ld]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_right_assoc]

end MoritaWire

namespace EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs}
  {G : X.SeedData} {Rd : X.RightActionData}

/-- **The chain on the pad** (Lemma 15.16): if the splitting of the wire carries `j : M → W` to a multiple of the
coaction of `N` through the compressed action, the chain restricted to `j` is the corner passage `(u^* ⊗ 1) χ`
followed by `j`. -/
theorem ChainSquares.whiskerLeft_chain_of_coact {Wi : WireData d} (CS : ChainSquares G Rd Wi)
    (hu : Rd.b ≫ d.adjoint Rd.b = 𝟙 _ ∧ d.adjoint Rd.b ≫ Rd.b = 𝟙 _) {j : A.M ⟶ Wi.W} {κ : ℂ}
    (hj : j ≫ CS.ι = κ • coact Rd.N CS.Γ) :
    (X.P ◁ j) ≫ CS.chain = G.cornerPass ≫ (j ▷ X.P) := by
  have hY : (X.P ◁ CS.Γ) ≫ G.cornerPass = pass2 Rd.b G.cornerPass ≫ (CS.Γ ▷ X.P) := by
    rw [CS.hΓ]; unfold pass2; simp only [Category.assoc]
  have hc := pass2_coact Rd.b_unitN (by rw [Rd.b_comulN hu]; rfl) hY
  have h1 : (X.P ◁ (j ≫ CS.ι)) ≫ chainPass G Rd = G.cornerPass ≫ ((j ≫ CS.ι) ▷ X.P) := by
    rw [hj, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    exact congrArg (κ • ·) hc
  calc (X.P ◁ j) ≫ CS.chain = (X.P ◁ (j ≫ CS.ι)) ≫ chainPass G Rd ≫ (d.adjoint CS.ι ▷ X.P) := by
        simp only [ChainSquares.chain, chainMap, restrictSplit, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = G.cornerPass ≫ ((j ≫ CS.ι) ▷ X.P) ≫ (d.adjoint CS.ι ▷ X.P) := by rw [reassoc_of% h1]
    _ = G.cornerPass ≫ (j ▷ X.P) := by
        rw [← MonoidalCategory.comp_whiskerRight, Category.assoc, CS.ι_iso, Category.comp_id]

end EndAlgebra.FrobeniusProbe

/-- **Two identifications of central corners composed** (Lemma 15.16): for an isometry `u : D → P` and a map
`k : D → Z`, `u` followed by the adjoint of `(j_D u j_P^*)^* (j_D k j_Z^*)` read into `P` is the cut by `e` followed by
`k j_Z^*`. -/
theorem splitIso_adjoint_comp {D P Z : FrobeniusAlgebra d} {e : 𝟙_ C ⟶ 𝟙_ C} (SD : CentralSplit D)
    (SP : CentralSplit P) (SZ : CentralSplit Z) {u : D.obj ⟶ P.obj} {k : D.obj ⟶ Z.obj}
    (hu : u ≫ d.adjoint u = 𝟙 D.obj) (rD : d.adjoint SD.j ≫ SD.j = unitLeft e D.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e P.obj) :
    u ≫ d.adjoint (d.adjoint (d.adjoint (splitIso SD SP u) ≫ splitIso SD SZ k) ≫ SP.j) =
      unitLeft e D.obj ≫ k ≫ d.adjoint SZ.j := by
  have hidem : unitLeft e D.obj ≫ unitLeft e D.obj = unitLeft e D.obj := by
    rw [← rD, Category.assoc, ← Category.assoc SD.j, SD.iso, Category.id_comp]
  unfold splitIso
  simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  rw [← Category.assoc (d.adjoint SP.j), rP, ← Category.assoc (d.adjoint SD.j), rD, ← Category.assoc u,
    ← unitLeft_natural, Category.assoc, ← Category.assoc u, hu, Category.id_comp, ← Category.assoc, hidem]

namespace EndAlgebra.FrobeniusProbe.SeedData

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (G : X.SeedData)

/-- **The seed gauge read on the corner through the corner inclusion** (Lemma 15.16: `u : D → pP`, `eP = e calA`):
the gauge followed by the adjoint of the inclusion of `e Z` into the descended probe is the cut by `e` followed by
`k` and the adjoint of the inclusion of `e Z`. -/
theorem gauge_adjoint_probeFineIncl (he : A.EvNorm) {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj}
    {e : 𝟙_ C ⟶ 𝟙_ C} (SD : CentralSplit X.DF) (SP : CentralSplit (X.toFrobeniusP' he)) (SZ : CentralSplit Z)
    (rD : d.adjoint SD.j ≫ SD.j = unitLeft e X.DF.obj)
    (rP : d.adjoint SP.j ≫ SP.j = unitLeft e (X.toFrobeniusP' he).obj) :
    G.gauge ≫ d.adjoint (probeFineIncl he G SD SP SZ (k := k)) = unitLeft e X.DF.obj ≫ k ≫ d.adjoint SZ.j :=
  splitIso_adjoint_comp (P := X.toFrobeniusP' he) SD SP SZ G.gauge_isometry rD rP

end EndAlgebra.FrobeniusProbe.SeedData

namespace ShoreData

variable {act : ActualClass d} {Wi : WireData d} {dim : DimData d} {ho hp : ℕ}
  {own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)} {opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)}

/-- **The chain of a shore on the pad** (Lemma 15.16): a map `j : M → W` carried by the splitting of the wire to a
multiple of the coaction restricts the chain to the corner passage. -/
theorem whiskerLeft_chain_of_coact (S : ShoreData act Wi dim own opp) {j : S.A.M ⟶ Wi.W} {κ : ℂ}
    (hj : j ≫ S.CS.ι = κ • coact S.Rd.N S.CS.Γ) :
    (S.probe.obj ◁ j) ≫ S.chainPassage.map = S.G.cornerPass ≫ (j ▷ S.probe.obj) :=
  S.CS.whiskerLeft_chain_of_coact S.b_unitary hj

/-- **The chain of a shore read on an isomorphic wire, on the pad**: the pad of the shore carried along the unitary of
the wires. -/
theorem transport_whiskerLeft_chain {Wi' : WireData d} (S : ShoreData act Wi' dim own opp) (u : Wi'.W ⟶ Wi.W)
    (ud : Wi'.Wd ⟶ Wi.Wd) (hu : u ≫ d.adjoint u = 𝟙 Wi'.W) (hu' : d.adjoint u ≫ u = 𝟙 Wi.W)
    (hud : ud ≫ d.adjoint ud = 𝟙 Wi'.Wd) (hud' : d.adjoint ud ≫ ud = 𝟙 Wi.Wd)
    (hseed : Wi'.seed ≫ u = Wi.seed) (hcup : Wi.cup = Wi'.cup ≫ (ud ⊗ₘ u))
    (hact : d.adjoint u ≫ S.CS.ι ∈ act.actual) {j : S.A.M ⟶ Wi'.W} {κ : ℂ}
    (hj : j ≫ S.CS.ι = κ • coact S.Rd.N S.CS.Γ) :
    (S.probe.obj ◁ (j ≫ u)) ≫ (S.transport u ud hu hu' hud hud' hseed hcup hact).chainPassage.map =
      S.G.cornerPass ≫ ((j ≫ u) ▷ S.probe.obj) := by
  refine (S.transport u ud hu hu' hud hud' hseed hcup hact).whiskerLeft_chain_of_coact (κ := κ) ?_
  change (j ≫ u) ≫ (d.adjoint u ≫ S.CS.ι) = κ • coact S.Rd.N S.CS.Γ
  rw [Category.assoc, ← Category.assoc u, hu, Category.id_comp, hj]

end ShoreData

end Generic

namespace BimCat.ShorePackages

open SymPlGH.Evaluation.Odd.Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z : K} {hz : ∀ a, z * a = a * z} {W : BimCat F} {hidem : z * z = z} {hstar : star z = z}
  {c : ℂ} {seed : 𝟙_ (BimCat F) ⟶ W} {dim : DimData (bimMonoidalDagger (F := F))} {ho hq : ℕ}
  {own : Fin ho → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {opp : Fin hq → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  (S : ShorePackages z hz W hidem hstar c seed dim own opp)

/-- **The splitting of the wire on the cut wire** (Lemma 15.16): the inclusion of `M = zW` followed by the splitting
`W = Np ⊗_A M` is `c_W` times the coaction of `N` through the compressed action. -/
theorem cut_wireSplit :
    cutι z hz W hidem hstar ≫ S.wireSplit =
      S.cW • coact (d := bimMonoidalDagger (F := F)) S.N (MoritaWire.gam S.N S.lamW (cutι z hz W hidem hstar)) := by
  have h := MoritaWire.ι_adj_act (d := bimMonoidalDagger (F := F)) S.ld (cutι z hz W hidem hstar)
  exact (Linear.comp_smul _ _ _ (cutι z hz W hidem hstar) S.cW _).trans (congrArg (S.cW • ·) h)

end BimCat.ShorePackages

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {W W' : BimCat F} {seed : 𝟙_ (BimCat F) ⟶ W} {seed' : 𝟙_ (BimCat F) ⟶ W'}
  {dim : DimData (bimMonoidalDagger (F := F))}
  {hL hR : ℕ} {zL : Fin hL → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))} {zR : Fin hR → (𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))}
  {xL : K} {hxL : ∀ a, xL * a = a * xL} {iL : xL * xL = xL} {sL : star xL = xL} {cR : ℂ}

/-- **The chain of the mirror shore on its pad**, read on the wire `W` along the source identification `u`
(Lemma 15.16): the cut wire of the mirror shore followed by `u` restricts the chain to the corner passage. -/
theorem shoreDataT_whiskerLeft_chain (SR : ShorePackages xL hxL W' iL sL cR seed' dim zR zL) (QR : ShoreSquares SR)
    (u : W' ⟶ W) (hu : u ≫ adj u = 𝟙 W') (hu' : adj u ≫ u = 𝟙 W) (hseed : seed' ≫ u = seed)
    (hs : seed ≫ bimMonoidalDagger.adjoint seed = 𝟙 (𝟙_ (BimCat F))) :
    ((shoreDataT SR QR u hu hu' hseed hs).probe.obj ◁ (cutι xL hxL W' iL sL ≫ u)) ≫
        (shoreDataT SR QR u hu hu' hseed hs).chainPassage.map =
      (shoreDataT SR QR u hu hu' hseed hs).G.cornerPass ≫
        ((cutι xL hxL W' iL sL ≫ u) ▷ (shoreDataT SR QR u hu hu' hseed hs).probe.obj) :=
  ShoreData.transport_whiskerLeft_chain (Wi := wireDataOf W seed hs) (SR.toShoreData QR) u (conjHom u) hu hu'
    (conjHom_iso u hu)
    (conjHom_coiso u hu') hseed (cup_conj u hu hu') (allMaps_mem _) SR.cut_wireSplit

end BimCat

end SymPlGH.Evaluation.Odd.Chains
