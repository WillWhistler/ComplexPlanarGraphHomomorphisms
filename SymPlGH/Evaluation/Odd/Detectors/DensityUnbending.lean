module

public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Detectors.Rules
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import SymPlGH.Literature.CompactOpeningStructuralLabels

/-!
# Unbending a literal density passage (Lemma 15.16, Step 4)

Lemma 15.16: write `R_X = (I_Y ⊗ c_Xᵛ)(c_X ⊗ I_(Yᵛ))`, `c_Xᵛ` the genuine mate, and
`p_t = (t ⊗ t̄) / |t|^2` in `C`; then `R_X(x ⊗ t ⊗ t̄)` equals `t ⊗ t̄ ⊗ x`, so `c_X(x ⊗ t) = t ⊗ U_t x`, and
`U_t` is isometric, hence unitary.

In a monoidal dagger category, for passages `c`, `cᵛ` of `X` through `Y`, `Yᵛ` and states `t`, `t̄`
of squared norms `a`, `b` (nonzero scalars):

* `unbend_half`: if `t ⊗ t̄` passes the cable of `c`, `cᵛ` literally, then
  `c(x ⊗ t) = t ⊗ U x` with `U = b⁻¹ (t̄^* ⊗ 1) cᵛ^* (t̄ ⊗ 1)`-type isometry (`U^* U = 1`);
* `unbend`: if moreover `t̄ ⊗ t` passes the cable of `cᵛ`, `c` literally, then `U` is unitary: the
  isometry `U'` obtained for `t̄` is a left inverse of `U`, so `U = U'^*`. This replaces the finite
  dimension used by the text ("isometric, hence unitary") by the density of the conjugate state.

For a total-zero lift, with the conjugate state `t̄ = (1 ⊗ t^*) η` of a carrier duality
(`CarrierDual.bar`), `DensityPasses` (the density `t ⊗ t̄` passes literally, the conclusion of
Step 3) gives Lemma 15.16 (`TotalZeroLift.stateNeutral_of_densityPasses`), over a scalar-simple unit
with a faithful state on it (one common unit component).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

section General

variable {X : C}

/-- A state of squared norm `c` sandwiches a map as `c` times it. -/
theorem state_sandwich {Z : C} (s : 𝟙_ C ⟶ Z) {c : ℂ} (hc : s ≫ d.adjoint s = c • 𝟙 _)
    (W : X ⟶ X) : (λ_ X).inv ≫ s ▷ X ≫ Z ◁ W ≫ d.adjoint s ▷ X ≫ (λ_ X).hom = c • W := by
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hc, MonoidalLinear.smul_whiskerRight]
  simp

/-- Bending a state of norm `a` through a passage gives a map of norm `a`. -/
theorem state_norm {Y : C} (c : Passage d X Y) (t : 𝟙_ C ⟶ Y) {a : ℂ}
    (ha : t ≫ d.adjoint t = a • 𝟙 _) :
    ((ρ_ X).inv ≫ X ◁ t ≫ c.map) ≫ d.adjoint ((ρ_ X).inv ≫ X ◁ t ≫ c.map) = a • 𝟙 X := by
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_rightUnitor_inv, Category.assoc]
  rw [reassoc_of% c.unitary_left, ← MonoidalCategory.whiskerLeft_comp_assoc, ha,
    MonoidalLinear.whiskerLeft_smul]
  simp

/-- **Half of the unbending**: a literal passage of `t ⊗ t̄` gives `c(x ⊗ t) = t ⊗ U x` with `U`
an isometry. -/
theorem unbend_half {Y Yd : C} (c : Passage d X Y) (cd : Passage d X Yd) (t : 𝟙_ C ⟶ Y)
    (tb : 𝟙_ C ⟶ Yd) {a b : ℂ} (ha : t ≫ d.adjoint t = a • 𝟙 _)
    (hb : tb ≫ d.adjoint tb = b • 𝟙 _) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : (c.cable cd).Transparent ((λ_ _).inv ≫ (t ⊗ₘ tb))) :
    ∃ U : X ⟶ X, U ≫ d.adjoint U = 𝟙 X ∧
      (ρ_ X).inv ≫ X ◁ t ≫ c.map = (λ_ X).inv ≫ t ▷ X ≫ Y ◁ U := by
  set V := (ρ_ X).inv ≫ X ◁ t ≫ c.map with hV
  set V' := (ρ_ X).inv ≫ X ◁ tb ≫ cd.map with hV'
  have h1 : V ≫ Y ◁ V' = (λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X) := by
    unfold Passage.Transparent at hp
    rw [tensorHom_def] at hp
    have e1 : (ρ_ X).inv ≫ X ◁ ((λ_ _).inv ≫ (t ▷ 𝟙_ C ≫ Y ◁ tb)) ≫ (c.cable cd).map =
        (V ≫ Y ◁ V') ≫ (α_ Y Yd X).inv := by
      calc _ = 𝟙 _ ⊗≫ X ◁ t ⊗≫ ((X ⊗ Y) ◁ tb ≫ c.map ▷ Yd) ⊗≫ Y ◁ cd.map ⊗≫
            𝟙 ((Y ⊗ Yd) ⊗ X) := by simp only [Passage.cable]; monoidal
        _ = 𝟙 _ ⊗≫ X ◁ t ⊗≫ (c.map ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ tb) ⊗≫ Y ◁ cd.map ⊗≫
            𝟙 ((Y ⊗ Yd) ⊗ X) := by rw [whisker_exchange]
        _ = _ := by rw [hV, hV']; monoidal
    have e2 : (λ_ X).inv ≫ ((λ_ _).inv ≫ (t ▷ 𝟙_ C ≫ Y ◁ tb)) ▷ X =
        ((λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X)) ≫ (α_ Y Yd X).inv := by monoidal
    rw [e1, e2] at hp
    exact (cancel_mono _).1 hp
  have hVV' := state_norm cd tb hb
  rw [← hV'] at hVV'
  set U₀ := (λ_ X).inv ≫ tb ▷ X ≫ d.adjoint V' with hU₀
  have h2 : b • V = (λ_ X).inv ≫ t ▷ X ≫ Y ◁ U₀ := by
    calc b • V = V ≫ Y ◁ (V' ≫ d.adjoint V') := by
          rw [hVV', MonoidalLinear.whiskerLeft_smul]; simp
      _ = (V ≫ Y ◁ V') ≫ Y ◁ d.adjoint V' := by
          rw [MonoidalCategory.whiskerLeft_comp]; simp only [hV, Category.assoc]
      _ = _ := by rw [h1, hU₀]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine ⟨b⁻¹ • U₀, ?_, ?_⟩
  · have h_vv := state_norm c t ha
    rw [← hV] at h_vv
    have eV : V = (λ_ X).inv ≫ t ▷ X ≫ Y ◁ (b⁻¹ • U₀) := by
      rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← h2, smul_smul,
        inv_mul_cancel₀ hb0, one_smul]
    have e3 : V ≫ d.adjoint V = a • ((b⁻¹ • U₀) ≫ d.adjoint (b⁻¹ • U₀)) := by
      rw [eV]
      simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_leftUnitor_inv,
        Category.assoc]
      rw [← state_sandwich t ha]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h_vv] at e3
    have e4 := congrArg (fun k => a⁻¹ • k) e3
    simp only [smul_smul, inv_mul_cancel₀ ha0, one_smul] at e4
    exact e4.symm
  · rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← h2, smul_smul,
      inv_mul_cancel₀ hb0, one_smul]

/-- **The unbending of Step 4**: literal passages of `t ⊗ t̄` and of `t̄ ⊗ t` give
`c(x ⊗ t) = t ⊗ U x` with `U` unitary. -/
theorem unbend {Y Yd : C} (c : Passage d X Y) (cd : Passage d X Yd) (t : 𝟙_ C ⟶ Y)
    (tb : 𝟙_ C ⟶ Yd) {a b : ℂ} (ha : t ≫ d.adjoint t = a • 𝟙 _)
    (hb : tb ≫ d.adjoint tb = b • 𝟙 _) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hp : (c.cable cd).Transparent ((λ_ _).inv ≫ (t ⊗ₘ tb)))
    (hp' : (cd.cable c).Transparent ((λ_ _).inv ≫ (tb ⊗ₘ t))) :
    ∃ U : X ⟶ X, d.adjoint U ≫ U = 𝟙 X ∧ U ≫ d.adjoint U = 𝟙 X ∧
      (ρ_ X).inv ≫ X ◁ t ≫ c.map = (λ_ X).inv ≫ t ▷ X ≫ Y ◁ U := by
  obtain ⟨U, hU, eU⟩ := unbend_half c cd t tb ha hb ha0 hb0 hp
  obtain ⟨U', hU', eU'⟩ := unbend_half cd c tb t hb ha hb0 ha0 hp'
  -- the density passage, read through `U` and `U'`
  have h1 : ((ρ_ X).inv ≫ X ◁ t ≫ c.map) ≫ Y ◁ ((ρ_ X).inv ≫ X ◁ tb ≫ cd.map) =
      (λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X) := by
    unfold Passage.Transparent at hp
    rw [tensorHom_def] at hp
    have e1 : (ρ_ X).inv ≫ X ◁ ((λ_ _).inv ≫ (t ▷ 𝟙_ C ≫ Y ◁ tb)) ≫ (c.cable cd).map =
        (((ρ_ X).inv ≫ X ◁ t ≫ c.map) ≫ Y ◁ ((ρ_ X).inv ≫ X ◁ tb ≫ cd.map)) ≫
          (α_ Y Yd X).inv := by
      calc _ = 𝟙 _ ⊗≫ X ◁ t ⊗≫ ((X ⊗ Y) ◁ tb ≫ c.map ▷ Yd) ⊗≫ Y ◁ cd.map ⊗≫
            𝟙 ((Y ⊗ Yd) ⊗ X) := by simp only [Passage.cable]; monoidal
        _ = 𝟙 _ ⊗≫ X ◁ t ⊗≫ (c.map ▷ 𝟙_ C ≫ (Y ⊗ X) ◁ tb) ⊗≫ Y ◁ cd.map ⊗≫
            𝟙 ((Y ⊗ Yd) ⊗ X) := by rw [whisker_exchange]
        _ = _ := by monoidal
    have e2 : (λ_ X).inv ≫ ((λ_ _).inv ≫ (t ▷ 𝟙_ C ≫ Y ◁ tb)) ▷ X =
        ((λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X)) ≫ (α_ Y Yd X).inv := by monoidal
    rw [e1, e2] at hp
    exact (cancel_mono _).1 hp
  rw [eU, eU'] at h1
  have hn : Y ◁ U ≫ Y ◁ (λ_ X).inv ≫ Y ◁ (tb ▷ X) ≫ Y ◁ Yd ◁ U' =
      Y ◁ (λ_ X).inv ≫ Y ◁ (tb ▷ X) ≫ Y ◁ Yd ◁ U ≫ Y ◁ Yd ◁ U' := by
    have e : U ≫ (λ_ X).inv ≫ tb ▷ X = (λ_ X).inv ≫ tb ▷ X ≫ Yd ◁ U := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
    simp only [← MonoidalCategory.whiskerLeft_comp, ← Category.assoc]
    rw [Category.assoc U, e]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  have h2 : ((λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X)) ≫ Y ◁ Yd ◁ (U ≫ U') =
      (λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X) := by
    calc _ = ((λ_ X).inv ≫ t ▷ X ≫ Y ◁ U) ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X ≫ Yd ◁ U') := by
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]; rw [hn]
      _ = _ := h1
  -- cancel the faithful state `t ⊗ t̄`
  have key : ∀ W : X ⟶ X, ((λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X)) ≫
      Y ◁ Yd ◁ W ≫ Y ◁ (d.adjoint tb ▷ X ≫ (λ_ X).hom) ≫ d.adjoint t ▷ X ≫ (λ_ X).hom =
      (a * b) • W := by
    intro W
    have e : Y ◁ ((λ_ X).inv ≫ tb ▷ X) ≫ Y ◁ Yd ◁ W ≫ Y ◁ (d.adjoint tb ▷ X ≫ (λ_ X).hom) =
        Y ◁ (b • W) := by
      rw [← state_sandwich tb hb W]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    simp only [Category.assoc]
    rw [reassoc_of% e, state_sandwich t ha, smul_smul]
  have hUU : U ≫ U' = 𝟙 X := by
    set S := (λ_ X).inv ≫ t ▷ X ≫ Y ◁ ((λ_ X).inv ≫ tb ▷ X) with hS
    set R := Y ◁ (d.adjoint tb ▷ X ≫ (λ_ X).hom) ≫ d.adjoint t ▷ X ≫ (λ_ X).hom with hR
    have k1 : (S ≫ Y ◁ Yd ◁ (U ≫ U')) ≫ R = (a * b) • (U ≫ U') := by
      rw [Category.assoc]; exact key (U ≫ U')
    have k2 : S ≫ R = (a * b) • 𝟙 X := by
      have := key (𝟙 X)
      rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
      exact this
    rw [h2, k2] at k1
    have hab : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have := congrArg (fun k => (a * b)⁻¹ • k) k1
    simp only [smul_smul, inv_mul_cancel₀ hab, one_smul] at this
    exact this.symm
  have hadj : d.adjoint U' = U := by
    calc d.adjoint U' = (U ≫ U') ≫ d.adjoint U' := by rw [hUU, Category.id_comp]
      _ = U := by rw [Category.assoc, hU', Category.comp_id]
  refine ⟨U, ?_, hU, eU⟩
  rw [← hadj, d.adjoint_adjoint]; exact hU'

end General

section Lifts

variable {D : ChainData d act} {s : D.ProbeSide}

namespace CarrierDual

variable {Y : EligibleCarrier s} (E : CarrierDual Y)

/-- **The conjugate state** `t̄ = (1 ⊗ t^*) η` of a state of the carrier, a state of the dual
carrier (Lemma 15.16: `p_t = (t ⊗ t̄) / |t|^2`). -/
def bar (t : 𝟙_ C ⟶ Y.obj) : 𝟙_ C ⟶ E.dual.obj :=
  E.cup ≫ E.dual.obj ◁ d.adjoint t ≫ (ρ_ _).hom

end CarrierDual

namespace TotalZeroLift

variable (X : TotalZeroLift s)

/-- **The density passes literally** (the conclusion of Step 3 of the proof of Lemma 15.16): for
every eligible carrier with a duality and every actual state `t`, the density `t ⊗ t̄` of the cable
carrier `Y ⊗ Yᵛ` passes the passage of the range literally. -/
def DensityPasses : Prop :=
  ∀ (Y : EligibleCarrier s) (E : CarrierDual Y) (h : X.Passes Y.pass) (hd : X.Passes E.dual.pass)
    (t : 𝟙_ C ⟶ Y.obj), t ∈ act.actual →
    (X.through (Y.pass.cable E.dual.pass) (X.passes_cable h hd)).Transparent
      ((λ_ _).inv ≫ (t ⊗ₘ E.bar t))

end TotalZeroLift

end Lifts

end SymPlGH.Evaluation.Odd.Detectors
