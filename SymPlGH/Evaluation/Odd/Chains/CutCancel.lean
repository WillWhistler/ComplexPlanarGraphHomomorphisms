module

public import SymPlGH.Core.MonoidalUnitDaggerAlgebra
public import SymPlGH.Evaluation.Odd.Chains.JointCorner
public import SymPlGH.Evaluation.Odd.Chains.WordsPowers

/-!
# Cancellation through the cut wire (Lemma 15.16)

See the proof of Lemma 15.16 (for `K`-bimodules `X` and `Y` and `a : L X -> L Y`, `b : X H -> Y H` bimodule maps with
`a (x) 1_H = 1_L (x) b` on `L X H`. Then `a = 1_L (x) d` and `b = d (x) 1_H` for a unique `K`-bimodule map
`d : X -> Y`, with `L := eW` and `H := W^v e` faithful on the `K` side), in a `ℂ`-linear
monoidal dagger category with a duality `cup : 1 → Wᵛ ⊗ W`, `cap : W ⊗ Wᵛ → 1` and a central projection `e` of the
unit, with the cut wires kept uncut: `L` is `W` cut by `e` on the left and `H` is `Wᵛ` cut by `e` on the right.

* `eta = cup (1 ⊗ e_W)`: the cup cut by `e` between its legs, and its Gram `gram = eta^* eta`, a scalar;
* `gram_ne`: if `e W k ≠ 0` for every nonzero self-adjoint idempotent scalar `k`, then `k gram ≠ 0` for every such
  `k`, by the snake of `W` (`snake_cut`);
* `scalar_inverse`: in a finite unit algebra with faithful Gram, a scalar that no nonzero projection kills is
  invertible (the unit algebra is the function algebra on its characters, `MonoidalUnit.scalarCharacterSpectrum`);
* `cancelL`, `cancelR`: the contractions by the cut cup on the left and on the right; they invert
  `f ↦ (e_W ⊗ 1)(1 ⊗ f)` and `f ↦ (1 ⊗ e_{Wᵛ})(f ⊗ 1)` up to the Gram (`left_faithful`, `right_faithful`);
* `exists_of_twoSided`: **the cancellation lemma**: a left-cut `a` and a right-cut `b` with `a ⊗ 1 = 1 ⊗ b` on the
  two-sided cut are `1 ⊗ c` and `c ⊗ 1` for one `c`.

At a chain datum over the words read in the bimodules over the reference, the unit algebra is finite
(`ReadWords.finiteDimensional_endUnit`) and the Gram of the cut cup of a joint corner is invertible
(`ChainData.JointCorner.gram_inverse`), from the faithfulness of `eW` on the right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.CutCancel

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### Invertible scalars -/

/-- An idempotent scalar is self-adjoint when the Gram is faithful: with `a^* a` commuting,
`(a - a^* a)(a - a^* a)^* = 0`. -/
theorem adjoint_eq_of_idem_scalar (pos : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≫ d.adjoint f = 0 → f = 0)
    {k : 𝟙_ C ⟶ 𝟙_ C} (hk : k ≫ k = k) : d.adjoint k = k := by
  have comm : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, a ≫ b = b ≫ a := SymPlGH.MonoidalUnit.scalar_comp_comm
  have hs : d.adjoint k ≫ d.adjoint k = d.adjoint k := by rw [← adjoint_comp', hk]
  have h0 : (k - k ≫ d.adjoint k) ≫ d.adjoint (k - k ≫ d.adjoint k) = 0 := by
    simp only [map_sub, adjoint_comp', adjoint_adjoint', Preadditive.sub_comp, Preadditive.comp_sub,
      Category.assoc]
    have e1 : k ≫ k ≫ d.adjoint k = k ≫ d.adjoint k := by rw [← Category.assoc, hk]
    have e2 : k ≫ d.adjoint k ≫ k ≫ d.adjoint k = k ≫ d.adjoint k := by
      rw [← Category.assoc (d.adjoint k) k, comm (d.adjoint k) k, Category.assoc, ← Category.assoc k k, hk, hs]
    have e3 : k ≫ d.adjoint k ≫ d.adjoint k = k ≫ d.adjoint k := by rw [hs]
    rw [e2, e1, e3]
    abel
  have h1 : k = k ≫ d.adjoint k := sub_eq_zero.mp (pos _ h0)
  calc d.adjoint k = d.adjoint (k ≫ d.adjoint k) := by rw [← h1]
    _ = k ≫ d.adjoint k := by rw [adjoint_comp', adjoint_adjoint', comm]
    _ = k := h1.symm

/-- **A scalar killed by no nonzero projection is invertible**, in a finite unit algebra with faithful Gram. -/
theorem scalar_inverse [FiniteDimensional ℂ (End (𝟙_ C))]
    (pos : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≫ d.adjoint f = 0 → f = 0) (x : 𝟙_ C ⟶ 𝟙_ C)
    (hx : ∀ k : 𝟙_ C ⟶ 𝟙_ C, k ≫ k = k → d.adjoint k = k → k ≠ 0 → k ≫ x ≠ 0) :
    ∃ y : 𝟙_ C ⟶ 𝟙_ C, x ≫ y = 𝟙 _ := by
  classical
  let _ : CommRing (End (𝟙_ C)) := SymPlGH.MonoidalUnit.scalarCommRing
  let _ : Algebra ℂ (End (𝟙_ C)) := SymPlGH.MonoidalUnit.scalarAlgebra
  let Φ := SymPlGH.MonoidalUnit.scalarCharacterSpectrum d pos
  have hne : ∀ m, Φ (End.of x) m ≠ 0 := by
    intro m h0
    let f : End (𝟙_ C) := Φ.symm (Pi.single m 1)
    have hf_idem : f * f = f := by
      apply Φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      funext m'
      by_cases h : m' = m
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    have hf_ne : f ≠ 0 := by
      intro hf
      have := congrArg Φ hf
      rw [AlgEquiv.apply_symm_apply, map_zero] at this
      have := congrFun this m
      simp at this
    have hfx : End.of x * f = 0 := by
      apply Φ.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, map_zero]
      funext m'
      by_cases h : m' = m
      · subst h; simp [h0]
      · simp [Pi.single_eq_of_ne h]
    have k_idem : f.asHom ≫ f.asHom = f.asHom := congrArg End.asHom hf_idem
    apply hx f.asHom k_idem (adjoint_eq_of_idem_scalar pos k_idem)
    · intro h; exact hf_ne (End.ext h)
    · exact congrArg End.asHom hfx
  let yv : MaximalSpectrum (End (𝟙_ C)) → ℂ := fun m => (Φ (End.of x) m)⁻¹
  refine ⟨(Φ.symm yv).asHom, ?_⟩
  have hmul : Φ.symm yv * End.of x = 1 := by
    apply Φ.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one]
    funext m
    simp [yv, inv_mul_cancel₀ (hne m)]
  exact congrArg End.asHom hmul

/-! ### The cut cup and its Gram -/

section Wire

variable {W Wd : C} (cup : 𝟙_ C ⟶ Wd ⊗ W) (cap : W ⊗ Wd ⟶ 𝟙_ C) (e : 𝟙_ C ⟶ 𝟙_ C)

/-- The cup cut by `e` between its legs. -/
def eta : 𝟙_ C ⟶ Wd ⊗ W := cup ≫ (Wd ◁ lact e W)

/-- The Gram of the cut cup, a scalar. -/
def gram : 𝟙_ C ⟶ 𝟙_ C := eta cup e ≫ d.adjoint (eta cup e)

/-- **The contraction on the left** by the cut cup. -/
def cancelL {X Y : C} (F : W ⊗ X ⟶ W ⊗ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (eta cup e ▷ X) ≫ (α_ Wd W X).hom ≫ (Wd ◁ F) ≫ (α_ Wd W Y).inv ≫
    (d.adjoint (eta cup e) ▷ Y) ≫ (λ_ Y).hom

/-- **The contraction on the right** by the cut cup. -/
def cancelR {X Y : C} (F : X ⊗ Wd ⟶ Y ⊗ Wd) : X ⟶ Y :=
  (ρ_ X).inv ≫ (X ◁ eta cup e) ≫ (α_ X Wd W).inv ≫ (F ▷ W) ≫ (α_ Y Wd W).hom ≫
    (Y ◁ d.adjoint (eta cup e)) ≫ (ρ_ Y).hom

variable {cup cap e}

/-- The cut cup is fixed by the left cut of the wire. -/
theorem eta_lact (he : e ≫ e = e) : eta cup e ≫ (Wd ◁ lact e W) = eta cup e := by
  unfold eta
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, CornerCross.lact_idem e he]

/-- The cut cup is fixed by the right cut of the dual wire. -/
theorem eta_ract (he : e ≫ e = e) : eta cup e ≫ (ract e Wd ▷ W) = eta cup e := by
  rw [← whiskerLeft_lact, eta_lact he]

/-- **The snake with the cut cup**: bending `k ≫ eta` back through the cap is `W` acted on by `k` on the right and
by `e` on the left. -/
theorem snake_cut (snake : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
    (k : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ W).inv ≫ (W ◁ (k ≫ eta cup e)) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = ract k W ≫ lact e W := by
  have h1 : W ◁ (Wd ◁ lact e W) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom =
      (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom ≫ lact e W := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have h2 : (ρ_ W).inv ≫ (W ◁ k) = ract k W ≫ (ρ_ W).inv := by
    unfold ract; simp
  calc (ρ_ W).inv ≫ (W ◁ (k ≫ eta cup e)) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom
      = ract k W ≫ ((ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom) ≫ lact e W := by
        unfold eta
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [h1, ← Category.assoc (ρ_ W).inv, h2]
        simp only [Category.assoc]
    _ = ract k W ≫ lact e W := by rw [snake, Category.id_comp]

/-- **The Gram is nondegenerate on projections** when `e W k ≠ 0` for every nonzero projection `k`. -/
theorem gram_ne (snake : (ρ_ W).inv ≫ (W ◁ cup) ≫ (α_ W Wd W).inv ≫ (cap ▷ W) ≫ (λ_ W).hom = 𝟙 W)
    (pos : ∀ {X Y : C} (f : X ⟶ Y), f ≫ d.adjoint f = 0 → f = 0)
    (faith : ∀ k : 𝟙_ C ⟶ 𝟙_ C, k ≫ k = k → d.adjoint k = k → k ≠ 0 → lact e W ≫ ract k W ≠ 0)
    (k : 𝟙_ C ⟶ 𝟙_ C) (hk : k ≫ k = k) (hks : d.adjoint k = k) (hk0 : k ≠ 0) : k ≫ gram (d := d) cup e ≠ 0 := by
  intro h0
  have hz : k ≫ eta cup e = 0 := by
    apply pos
    have e1 : (k ≫ eta cup e) ≫ d.adjoint (k ≫ eta cup e) = (k ≫ gram (d := d) cup e) ≫ k := by
      rw [adjoint_comp', hks]
      unfold gram
      simp only [Category.assoc]
    rw [e1, h0, Limits.zero_comp]
  apply faith k hk hks hk0
  rw [lact_natural, ← snake_cut snake k, hz]
  simp

/-! ### Contractions by the cut cup -/

/-- Left cancellation through the cut wire is natural for whiskered maps. -/
theorem cancelL_whisker (he : e ≫ e = e) {X Y : C} (f : X ⟶ Y) :
    cancelL (d := d) cup e ((lact e W ▷ X) ≫ (W ◁ f)) = lact (gram (d := d) cup e) X ≫ f := by
  calc cancelL (d := d) cup e ((lact e W ▷ X) ≫ (W ◁ f))
      = (λ_ X).inv ≫ ((eta cup e ≫ (Wd ◁ lact e W)) ▷ X) ≫ ((Wd ⊗ W) ◁ f) ≫
          (d.adjoint (eta cup e) ▷ Y) ≫ (λ_ Y).hom := by
        unfold cancelL; monoidal
    _ = (λ_ X).inv ≫ (𝟙_ C ◁ f) ≫ (eta cup e ▷ Y) ≫ (d.adjoint (eta cup e) ▷ Y) ≫ (λ_ Y).hom := by
        rw [eta_lact he, ← whisker_exchange_assoc]
    _ = f ≫ lact (gram (d := d) cup e) Y := by
        rw [← leftUnitor_inv_naturality_assoc, ← comp_whiskerRight_assoc]
        rfl
    _ = lact (gram (d := d) cup e) X ≫ f := (lact_natural _ _).symm

/-- Right cancellation through the cut wire is natural for whiskered maps. -/
theorem cancelR_whisker (he : e ≫ e = e) {X Y : C} (f : X ⟶ Y) :
    cancelR (d := d) cup e ((f ▷ Wd) ≫ (Y ◁ ract e Wd)) = ract (gram (d := d) cup e) X ≫ f := by
  calc cancelR (d := d) cup e ((f ▷ Wd) ≫ (Y ◁ ract e Wd))
      = (ρ_ X).inv ≫ (X ◁ eta cup e) ≫ (f ▷ (Wd ⊗ W)) ≫ (Y ◁ (ract e Wd ▷ W)) ≫
          (Y ◁ d.adjoint (eta cup e)) ≫ (ρ_ Y).hom := by
        unfold cancelR; monoidal
    _ = (ρ_ X).inv ≫ (f ▷ 𝟙_ C) ≫ (Y ◁ (eta cup e ≫ (ract e Wd ▷ W))) ≫
          (Y ◁ d.adjoint (eta cup e)) ≫ (ρ_ Y).hom := by
        rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = f ≫ ract (gram (d := d) cup e) Y := by
        rw [eta_ract he, ← rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
    _ = ract (gram (d := d) cup e) X ≫ f := (ract_natural _ _).symm

variable (hgram : ∃ y : 𝟙_ C ⟶ 𝟙_ C, gram (d := d) cup e ≫ y = 𝟙 _)
include hgram

/-- Maps agreeing after left cancellation by the Gram agree on the left cut. -/
theorem lact_cancel {X Y : C} {f g : X ⟶ Y} (h : lact (gram (d := d) cup e) X ≫ f = lact (gram (d := d) cup e) X ≫ g) :
    f = g := by
  obtain ⟨y, hy⟩ := hgram
  calc f = lact (gram (d := d) cup e ≫ y) X ≫ f := by
        rw [hy]; unfold lact; simp
    _ = lact (gram (d := d) cup e) X ≫ f ≫ lact y Y := by rw [← lact_comp, Category.assoc, lact_natural y f]
    _ = lact (gram (d := d) cup e) X ≫ g ≫ lact y Y := by rw [reassoc_of% h]
    _ = g := by
        rw [← lact_natural, ← Category.assoc, lact_comp, hy]
        unfold lact; simp

/-- Maps agreeing after right cancellation by the Gram agree on the right cut. -/
theorem ract_cancel {X Y : C} {f g : X ⟶ Y} (h : ract (gram (d := d) cup e) X ≫ f = ract (gram (d := d) cup e) X ≫ g) :
    f = g := by
  obtain ⟨y, hy⟩ := hgram
  calc f = ract (gram (d := d) cup e ≫ y) X ≫ f := by
        rw [hy]; unfold ract; simp
    _ = ract (gram (d := d) cup e) X ≫ f ≫ ract y Y := by rw [← ract_comp, Category.assoc, ract_natural y f]
    _ = ract (gram (d := d) cup e) X ≫ g ≫ ract y Y := by rw [reassoc_of% h]
    _ = g := by
        rw [← ract_natural, ← Category.assoc, ract_comp, hy]
        unfold ract; simp

/-- **Tensoring with the left-cut wire is faithful.** -/
theorem left_faithful (he : e ≫ e = e) {X Y : C} {f g : X ⟶ Y}
    (h : (lact e W ▷ X) ≫ (W ◁ f) = (lact e W ▷ X) ≫ (W ◁ g)) : f = g := by
  apply lact_cancel hgram
  rw [← cancelL_whisker (d := d) he, ← cancelL_whisker (d := d) he, h]

/-- **Tensoring with the right-cut dual wire is faithful.** -/
theorem right_faithful (he : e ≫ e = e) {X Y : C} {f g : X ⟶ Y}
    (h : (f ▷ Wd) ≫ (Y ◁ ract e Wd) = (g ▷ Wd) ≫ (Y ◁ ract e Wd)) : f = g := by
  apply ract_cancel hgram
  rw [← cancelR_whisker (d := d) he, ← cancelR_whisker (d := d) he, h]

omit hgram in
/-- The cut by `e` of the two outer legs of `(W ⊗ X) ⊗ Wᵛ` in whiskered form. -/
theorem cut_whiskered {X : C} :
    lact e ((W ⊗ X) ⊗ Wd) ≫ ract e ((W ⊗ X) ⊗ Wd) =
      ((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) := by
  rw [lact_natural, lact_tensor, lact_tensor, ract_tensor]

/-- **The cancellation lemma** (Lemma 15.16): a left-cut `a : W X → W Y` and a right-cut `b : X Wᵛ → Y Wᵛ` with
`a ⊗ 1 = 1 ⊗ b` on the two-sided cut of `(W ⊗ X) ⊗ Wᵛ` are `1 ⊗ c` and `c ⊗ 1` for one `c : X → Y`, cut by `e`
on the outer legs. -/
theorem exists_of_twoSided (he : e ≫ e = e) {X Y : C} (a : W ⊗ X ⟶ W ⊗ Y) (b : X ⊗ Wd ⟶ Y ⊗ Wd)
    (ha : lact e (W ⊗ X) ≫ a = a) (hb : b ≫ ract e (Y ⊗ Wd) = b)
    (h6 : lact e ((W ⊗ X) ⊗ Wd) ≫ ract e ((W ⊗ X) ⊗ Wd) ≫ (a ▷ Wd) ≫ (α_ W Y Wd).hom =
      lact e ((W ⊗ X) ⊗ Wd) ≫ ract e ((W ⊗ X) ⊗ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ b)) :
    ∃ c : X ⟶ Y, a = lact e (W ⊗ X) ≫ (W ◁ c) ∧ b = (c ▷ Wd) ≫ ract e (Y ⊗ Wd) := by
  obtain ⟨y, hy⟩ := id hgram
  have ha' : (lact e W ▷ X) ≫ a = a := by rw [← lact_tensor]; exact ha
  have h6' : ((W ⊗ X) ◁ ract e Wd) ≫ (a ▷ Wd) ≫ (α_ W Y Wd).hom =
      ((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ b) := by
    have h := h6
    rw [← Category.assoc (lact e _), ← Category.assoc (lact e _), cut_whiskered, Category.assoc,
      ← comp_whiskerRight_assoc, ha'] at h
    rw [h, Category.assoc]
  let c' : X ⟶ Y := cancelR (d := d) cup e b
  have key : a ≫ ract (gram (d := d) cup e) (W ⊗ Y) = (lact e W ▷ X) ≫ (W ◁ c') := by
    calc a ≫ ract (gram (d := d) cup e) (W ⊗ Y)
        = 𝟙 (W ⊗ X) ⊗≫ (W ⊗ X) ◁ eta cup e ⊗≫ ((a ▷ Wd) ≫ (α_ W Y Wd).hom) ▷ W ⊗≫
            W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          unfold ract gram
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          monoidal
      _ = 𝟙 (W ⊗ X) ⊗≫ (W ⊗ X) ◁ (eta cup e ≫ (ract e Wd ▷ W)) ⊗≫ ((a ▷ Wd) ≫ (α_ W Y Wd).hom) ▷ W ⊗≫
            W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          rw [eta_ract he]
      _ = 𝟙 (W ⊗ X) ⊗≫ (W ⊗ X) ◁ eta cup e ⊗≫
            (((W ⊗ X) ◁ ract e Wd) ≫ (a ▷ Wd) ≫ (α_ W Y Wd).hom) ▷ W ⊗≫
            W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          monoidal
      _ = 𝟙 (W ⊗ X) ⊗≫ (W ⊗ X) ◁ eta cup e ⊗≫
            (((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ b)) ▷ W ⊗≫
            W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          rw [h6']
      _ = 𝟙 (W ⊗ X) ⊗≫ ((W ⊗ X) ◁ (eta cup e ≫ (ract e Wd ▷ W)) ≫ (lact e W ▷ X) ▷ (Wd ⊗ W)) ⊗≫
            W ◁ (b ▷ W) ⊗≫ W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          monoidal
      _ = 𝟙 (W ⊗ X) ⊗≫ ((W ⊗ X) ◁ eta cup e ≫ (lact e W ▷ X) ▷ (Wd ⊗ W)) ⊗≫
            W ◁ (b ▷ W) ⊗≫ W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          rw [eta_ract he]
      _ = 𝟙 (W ⊗ X) ⊗≫ ((lact e W ▷ X) ▷ 𝟙_ C ≫ (W ⊗ X) ◁ eta cup e) ⊗≫
            W ◁ (b ▷ W) ⊗≫ W ◁ Y ◁ d.adjoint (eta cup e) ⊗≫ 𝟙 (W ⊗ Y) := by
          rw [whisker_exchange]
      _ = (lact e W ▷ X) ≫ (W ◁ c') := by
          unfold c' cancelR
          monoidal
  have hc : a = (lact e W ▷ X) ≫ (W ◁ (c' ≫ ract y Y)) := by
    calc a = a ≫ ract (gram (d := d) cup e ≫ y) (W ⊗ Y) := by
          rw [hy]; unfold ract; simp
      _ = (a ≫ ract (gram (d := d) cup e) (W ⊗ Y)) ≫ ract y (W ⊗ Y) := by
          rw [← ract_comp, Category.assoc]
      _ = (lact e W ▷ X) ≫ (W ◁ (c' ≫ ract y Y)) := by
          rw [key, ract_tensor, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine ⟨c' ≫ ract y Y, ?_, ?_⟩
  · rw [lact_tensor]
    exact hc
  · set c := c' ≫ ract y Y with hcdef
    have hrw : ∀ g : X ⊗ Wd ⟶ Y ⊗ Wd,
        ((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ g) =
          (α_ W X Wd).hom ≫ (lact e W ▷ (X ⊗ Wd)) ≫ (W ◁ ((X ◁ ract e Wd) ≫ g)) := by
      intro g
      rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
      monoidal
    have e2 : ((W ◁ c) ▷ Wd) ≫ (α_ W Y Wd).hom = (α_ W X Wd).hom ≫ (W ◁ (c ▷ Wd)) := by
      monoidal
    have h2 : ((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ (c ▷ Wd)) =
        ((W ⊗ X) ◁ ract e Wd) ≫ ((lact e W ▷ X) ▷ Wd) ≫ (α_ W X Wd).hom ≫ (W ◁ b) := by
      rw [← e2]
      have h := h6'
      rw [hc, comp_whiskerRight] at h
      simpa only [Category.assoc] using h
    rw [hrw, hrw] at h2
    have h3 := (cancel_epi (α_ W X Wd).hom).mp h2
    have h4 := left_faithful hgram he h3
    have hb' : (X ◁ ract e Wd) ≫ b = b := by rw [← ract_tensor, ract_natural, hb]
    calc b = (X ◁ ract e Wd) ≫ b := hb'.symm
      _ = (X ◁ ract e Wd) ≫ (c ▷ Wd) := h4.symm
      _ = (c ▷ Wd) ≫ ract e (Y ⊗ Wd) := by rw [whisker_exchange, ract_tensor]

end Wire

/-! ### The words read in the bimodules -/

section Words

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type} {read : L → BimCat F}
  {act : ActualClass (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F)))}

/-- The unit algebra of the words read in the bimodules is finite-dimensional. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.finiteDimensional_endUnit :
    FiniteDimensional ℂ (End (𝟙_ (ReadWords.Words read))) := by
  let rd : End (𝟙_ (ReadWords.Words read)) →ₗ[ℂ]
      Matrix (SymPlGH.Decision.Spaces.Words.real read (𝟙_ (ReadWords.Words read))).bim.ι
        (SymPlGH.Decision.Spaces.Words.real read (𝟙_ (ReadWords.Words read))).bim.ι ℂ :=
    { toFun := fun f => ReadWords.wordMat f.asHom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective rd
  intro f g h
  exact End.ext (ReadWords.wordMat_injective h)

/-- **The Gram of the cut cup of a joint corner is invertible**: `eW` is faithful on the right. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.JointCorner.gram_inverse
    {D : ChainData (ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) act} (J : D.JointCorner) :
    ∃ y : 𝟙_ (ReadWords.Words read) ⟶ 𝟙_ (ReadWords.Words read),
      gram (d := ReadWords.dagger read (BimCat.bimMonoidalDagger (F := F))) D.cup J.e ≫ y = 𝟙 _ := by
  have := ReadWords.finiteDimensional_endUnit (read := read)
  apply scalar_inverse (fun f h => ReadWords.eq_zero_of_comp_adjoint f h)
  intro k hk hks hk0
  exact gram_ne D.snake_W (fun f h => ReadWords.eq_zero_of_comp_adjoint f h) J.faith_W k hk hks hk0

end Words

end SymPlGH.Evaluation.Odd.Chains.CutCancel
