module

public import SymPlGH.Evaluation.Odd.Chains.ChartPre

/-!
# The matching-corner maps from a corner chart (Section 44 and Lemma 15.16)

See Section 44: `z_c Y Yᵛ z_c` is the image under the chart of the product of the two matching fine
corners, which are the matching corners `e P` and `e Q` of the full chains of the two shores (Lemma 15.16).

On the inputs of Lemma 15.16 in any `ℂ`-linear monoidal dagger category, at the position `c₀` of the two shores:

* `SupportPairPre.PsiData`: maps `Ψ` of `Y Yᵛ` into the product of the descended probes of the two shores, supported on
  the corner `z_{c₀} Y Yᵛ z_{c₀}`, carrying the coevaluation to a multiple of the product of the units cut at `c₀`,
  and isometric up to a positive scalar on the corner;
* `SupportPairPre.CornerChart`: a chart `χ : P ⊗ Q → Y Yᵛ` (the product of the actions of the matching corners on the cut
  wire) which is unitary up to `κ > 0` from the cut of `P ⊗ Q` at `c₀` onto the cut of `Y Yᵛ` at `c₀`, and carries the
  product of the units to a nonzero multiple of the cut coevaluation;
* `SupportPairPre.CornerChart.psiData`: **the maps `Ψ` from a corner chart**: `Ψ` is the cut at `c₀` followed by the
  adjoint of the chart. A map out of the unit commutes with every scalar (`comp_lact_of_unit`), so the cut
  coevaluation is `z_{c₀}` times the coevaluation and the cut product of the units is `z_{c₀}` times the product of
  the units.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A map out of the unit takes the left action of a scalar to the scalar. -/
theorem comp_lact_of_unit {X : C} (f : 𝟙_ C ⟶ X) (z : 𝟙_ C ⟶ 𝟙_ C) : f ≫ lact z X = z ≫ f := by
  rw [← lact_natural z f, lact_unit]

/-- A map out of the unit takes the right action of a scalar to the scalar. -/
theorem comp_ract_of_unit {X : C} (f : 𝟙_ C ⟶ X) (z : 𝟙_ C ⟶ 𝟙_ C) : f ≫ ract z X = z ≫ f := by
  rw [← ract_natural z f, ract_unit]

/-- Left action by the zero unit endomorphism is zero. -/
theorem lact_zero' (X : C) : lact (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by
  simp [lact]

/-- The two-sided cut of an object by scalars. -/
def cut2 (z z' : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X := lact z X ≫ ract z' X

/-- Two-sided cuts multiply factorwise. -/
theorem cut2_mul (z z' w w' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    cut2 z z' X ≫ cut2 w w' X = cut2 (z ≫ w) (z' ≫ w') X := by
  unfold cut2
  rw [Category.assoc, ← Category.assoc (ract z' X), ← lact_natural w (ract z' X), Category.assoc,
    ← Category.assoc (lact z X), lact_comp, ract_comp]

/-- A state followed by a two-sided cut is the product of the cut scalars followed by the state. -/
theorem comp_cut2_of_unit {X : C} (f : 𝟙_ C ⟶ X) (z z' : 𝟙_ C ⟶ 𝟙_ C) : f ≫ cut2 z z' X = (z ≫ z') ≫ f := by
  unfold cut2
  rw [← Category.assoc, comp_lact_of_unit, Category.assoc, comp_ract_of_unit, Category.assoc]

/-- The adjoint of a two-sided cut is the two-sided cut of the adjoints. -/
theorem cut2_adjoint (z z' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    d.adjoint (cut2 z z' X) = cut2 (d.adjoint z) (d.adjoint z') X := by
  unfold cut2
  rw [d.adjoint_comp, ChainData.lact_adjoint', ChainData.ract_adjoint']
  exact (lact_natural (d.adjoint z) (ract (d.adjoint z') X)).symm

namespace ReadWords

variable {act' : ActualClass d} (I : SupportPairPre d act')

/-- The outer cut of the wire pair is the two-sided cut of the two letters. -/
theorem wire_outerCut_eq (b : Bool) (z z' : 𝟙_ C ⟶ 𝟙_ C) :
    I.Wi.outerCut b z z' = cut2 z z' (I.Wi.letter b ⊗ I.Wi.letter (!b)) := rfl

/-- The position of a pair of a left and a right position. -/
abbrev SupportPairPre.pos (c : Fin I.hL × Fin I.hR) : 𝟙_ C ⟶ 𝟙_ C := I.zL c.1 ≫ I.zR c.2

/-- The position projections are orthogonal idempotents. -/
theorem SupportPairPre.pos_mul (c c' : Fin I.hL × Fin I.hR) :
    I.pos c ≫ I.pos c' = if c = c' then I.pos c else 0 := by
  have e : (I.zL c.1 ≫ I.zR c.2) ≫ (I.zL c'.1 ≫ I.zR c'.2) =
      (I.zL c.1 ≫ I.zL c'.1) ≫ (I.zR c.2 ≫ I.zR c'.2) := by
    simp only [Category.assoc]
    rw [← Category.assoc (I.zR c.2), ChainData.unit_scalar_comm (I.zR c.2) (I.zL c'.1), Category.assoc]
  show (I.zL c.1 ≫ I.zR c.2) ≫ (I.zL c'.1 ≫ I.zR c'.2) = _
  rw [e, I.zL_idem, I.zR_idem]
  by_cases h1 : c.1 = c'.1 <;> by_cases h2 : c.2 = c'.2
  · have : c = c' := Prod.ext h1 h2
    simp [this]
  · have : c ≠ c' := fun h => h2 (congrArg Prod.snd h)
    simp [h2, this]
  · have : c ≠ c' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, this]
  · have : c ≠ c' := fun h => h1 (congrArg Prod.fst h)
    simp [h1, this]

/-- Each position projection is idempotent. -/
theorem SupportPairPre.pos_idem (c : Fin I.hL × Fin I.hR) : I.pos c ≫ I.pos c = I.pos c := by
  rw [I.pos_mul]; simp

/-- **The matching-corner maps at the inputs of Lemma 15.16** (Section 44 and Lemma 15.16), at the
position `c₀` of the two
shores: maps `Ψ` of `Y Yᵛ` into the product of the descended probes of the two shores, supported on the diagonal
corner `z_{c₀} Y Yᵛ z_{c₀}`, carrying the coevaluation to a nonzero multiple of the product of the units cut at `c₀`,
and isometric up to a positive scalar on the corner. -/
structure SupportPairPre.PsiData (c₀ : Fin I.hL × Fin I.hR) where
  Ψ : ∀ b : Bool, I.Wi.letter b ⊗ I.Wi.letter (!b) ⟶ I.left.probe.obj ⊗ I.right.probe.obj
  Ψ_supp : ∀ b, I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) ≫ Ψ b = Ψ b
  Ψ_coev : ∀ b, ∃ s : ℂ, s ≠ 0 ∧
    I.Wi.coev b ≫ Ψ b =
      s • ((I.zL c₀.1 ≫ I.zR c₀.2) ≫ (λ_ (𝟙_ C)).inv ≫ (I.left.probe.unit ⊗ₘ I.right.probe.unit))
  Ψ_iso : ∀ b : Bool, ∃ κ : ℝ, 0 < κ ∧
    I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) ≫ Ψ b ≫ d.adjoint (Ψ b) ≫
        I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2) =
      (κ : ℂ) • I.Wi.outerCut b (I.zL c₀.1 ≫ I.zR c₀.2) (I.zL c₀.1 ≫ I.zR c₀.2)

/-- The product of the units of the two probes. -/
abbrev SupportPairPre.unitPQ : 𝟙_ C ⟶ I.left.probe.obj ⊗ I.right.probe.obj :=
  (λ_ (𝟙_ C)).inv ≫ (I.left.probe.unit ⊗ₘ I.right.probe.unit)

/-- **A corner chart at `c₀`** (Lemma 15.16; the product `(j_P ⊗ j_Q) μ` of the actions of the matching corners on
the cut wire): a map `χ` of the product of the probes
into `Y Yᵛ`, unitary up to `κ > 0` from the cut of `P ⊗ Q` at `c₀` onto the cut of `Y Yᵛ` at `c₀`, carrying the
product of the units to a nonzero multiple of the cut coevaluation. -/
structure SupportPairPre.CornerChart (c₀ : Fin I.hL × Fin I.hR) where
  χ : ∀ b : Bool, I.left.probe.obj ⊗ I.right.probe.obj ⟶ I.Wi.letter b ⊗ I.Wi.letter (!b)
  κ : ℝ
  κ_pos : 0 < κ
  iso_left : ∀ b, χ b ≫ d.adjoint (χ b) = (κ : ℂ) • cut2 (I.pos c₀) (I.pos c₀) _
  iso_right : ∀ b, d.adjoint (χ b) ≫ χ b = (κ : ℂ) • I.Wi.outerCut b (I.pos c₀) (I.pos c₀)
  t : Bool → ℂ
  t_ne : ∀ b, t b ≠ 0
  unit : ∀ b, I.unitPQ ≫ χ b = t b • (I.Wi.coev b ≫ I.Wi.outerCut b (I.pos c₀) (I.pos c₀))

variable {I}

/-- **The map `Ψ` from a corner chart**: the cut at `c₀` followed by the adjoint of the chart. -/
def SupportPairPre.CornerChart.psi {c₀ : Fin I.hL × Fin I.hR} (K : I.CornerChart c₀) (b : Bool) :
    I.Wi.letter b ⊗ I.Wi.letter (!b) ⟶ I.left.probe.obj ⊗ I.right.probe.obj :=
  I.Wi.outerCut b (I.pos c₀) (I.pos c₀) ≫ d.adjoint (K.χ b)

/-- **The matching-corner maps from a corner chart** (Section 44 and Lemma 15.16), for self-adjoint positions. -/
def SupportPairPre.CornerChart.psiData {c₀ : Fin I.hL × Fin I.hR} (K : I.CornerChart c₀)
    (hsa : ∀ c, d.adjoint (I.pos c) = I.pos c) : I.PsiData c₀ where
  Ψ := K.psi
  Ψ_supp b := by
    show I.Wi.outerCut b (I.pos c₀) (I.pos c₀) ≫ I.Wi.outerCut b (I.pos c₀) (I.pos c₀) ≫ d.adjoint (K.χ b) =
      I.Wi.outerCut b (I.pos c₀) (I.pos c₀) ≫ d.adjoint (K.χ b)
    rw [← Category.assoc, wire_outerCut_eq, cut2_mul, I.pos_idem]
  Ψ_coev b := by
    refine ⟨(K.κ : ℂ) / K.t b, div_ne_zero (by exact_mod_cast K.κ_pos.ne') (K.t_ne b), ?_⟩
    have hu : I.unitPQ ≫ cut2 (I.pos c₀) (I.pos c₀) _ = I.pos c₀ ≫ I.unitPQ := by
      rw [comp_cut2_of_unit, I.pos_idem]
    have e : I.Wi.coev b ≫ I.Wi.outerCut b (I.pos c₀) (I.pos c₀) = (K.t b)⁻¹ • (I.unitPQ ≫ K.χ b) := by
      rw [K.unit b, smul_smul, inv_mul_cancel₀ (K.t_ne b), one_smul]
    show I.Wi.coev b ≫ I.Wi.outerCut b (I.pos c₀) (I.pos c₀) ≫ d.adjoint (K.χ b) =
      ((K.κ : ℂ) / K.t b) • (I.pos c₀ ≫ I.unitPQ)
    rw [← Category.assoc, e, Linear.smul_comp, Category.assoc, K.iso_left b, Linear.comp_smul, hu, smul_smul,
      div_eq_mul_inv, mul_comm]
  Ψ_iso b := by
    refine ⟨K.κ, K.κ_pos, ?_⟩
    set O := I.Wi.outerCut b (I.pos c₀) (I.pos c₀) with hO
    have hOO : O ≫ O = O := by rw [hO, wire_outerCut_eq, cut2_mul, I.pos_idem]
    have hOsa : d.adjoint O = O := by rw [hO, wire_outerCut_eq, cut2_adjoint, hsa]
    show O ≫ (O ≫ d.adjoint (K.χ b)) ≫ d.adjoint (O ≫ d.adjoint (K.χ b)) ≫ O = (K.κ : ℂ) • O
    rw [d.adjoint_comp, d.adjoint_adjoint, hOsa]
    calc O ≫ (O ≫ d.adjoint (K.χ b)) ≫ (K.χ b ≫ O) ≫ O
        = (O ≫ O) ≫ (d.adjoint (K.χ b) ≫ K.χ b) ≫ (O ≫ O) := by simp only [Category.assoc]
      _ = O ≫ ((K.κ : ℂ) • O) ≫ O := by rw [hOO, K.iso_right b]
      _ = (K.κ : ℂ) • O := by rw [Linear.smul_comp, Linear.comp_smul, hOO, hOO]

end ReadWords

end SymPlGH.Evaluation.Odd.Chains
