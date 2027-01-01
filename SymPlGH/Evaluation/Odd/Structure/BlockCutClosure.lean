module

public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block facts of a cut from closures (Lemma 15.17)

Lemma 15.17 (the block units of squared norm `d_B`; the centre projection `Z`; the cut of the lifted vacuum, in the
opening, by multiplication by its own lifted block unit).

Let a host `H` carry a product `μ` and a unit `η`, special and Frobenius on the range of a projection `e`, and let
`cl f = (η μ^*) (f ⊗ 1) (η μ^*)^*` be the closure by the Frobenius cup (`frobeniusClosure`; `frobeniusClosureRight`
on the second leg). For projections `Q_i` commuting with a projection `Z` that fixes the unit, central for the
coproduct on both legs, with `η Q_i η^* = b_i` a nonzero real multiple of the identity, the two block facts
`Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and `η Q_i η^* = d_B` follow from the count `cl (Z ∑ Q_i) = |ι|` and the centre
column `μ^* (1 ⊗ Z) μ = d_B⁻¹ e` (`blockCut_of_closures`), with no reading by blocks:

* the cup transposes `η Q` to itself on either leg when `Q` is central for the coproduct (`frobeniusCup_transpose`,
  `frobeniusCup_transposeRight`), so the projection `E_i = b_i⁻¹ (η Q_i)^* (η Q_i)` has closure `1` on both legs
  (`frobeniusClosure_rankOne`, `frobeniusClosureRight_rankOne`);
* `E_i` lies below `P_i = Z Q_i`, so `P_i - E_i` is a projection, and the closures of these projections sum to
  `cl (Z ∑ Q_i) - |ι| = 0`;
* the closure of a projection `D` under `e` is `g g^*` for `g = η μ^* (D ⊗ 1)`, so by the faithful positive states
  closures of projections that sum to zero vanish, and the zigzag of the cup recovers each projection from its `g`
  (`frobeniusCup_zigzag_comp`, `eq_zero_of_sum_frobeniusClosure`): `P_i = E_i`;
* the norm is `d_B` times the closure on the second leg (`unitNorm_eq_closureRight`), which is that of `E_i`, so
  `η Q_i η^* = d_B` and `b_i = d_B` on the image of `η Q_i`.

A map central for the product on both sides and natural for the self-passage `s` commutes with `Z = sepMorW d μ η s`
(`comp_sepMorW_comm`).

For a range vacuum with its centre projection (`RangeCentre`) the two facts follow with its `d_B` when `Z` is
idempotent and fixes the unit and the `Q_i` are central for the product on both sides
(`RangeCentre.blockCut_of_closures`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The closure by the Frobenius cup** `η μ^*` of an endomorphism, on the first leg. -/
def frobeniusClosure {H : C} (μ : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (f : H ⟶ H) : 𝟙_ C ⟶ 𝟙_ C :=
  (η ≫ d.adjoint μ) ≫ (f ▷ H) ≫ d.adjoint (η ≫ d.adjoint μ)

/-- **The closure by the Frobenius cup** `η μ^*` of an endomorphism, on the second leg. -/
def frobeniusClosureRight {H : C} (μ : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (f : H ⟶ H) : 𝟙_ C ⟶ 𝟙_ C :=
  (η ≫ d.adjoint μ) ≫ (H ◁ f) ≫ d.adjoint (η ≫ d.adjoint μ)

variable {d}

theorem adj_leftUnitor_inv (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

theorem adj_rightUnitor_inv (X : C) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

theorem adj_associator_inv (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

variable {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H}

/-- The Frobenius closure is additive. -/
theorem frobeniusClosure_add (f g : H ⟶ H) :
    frobeniusClosure d μ η (f + g) = frobeniusClosure d μ η f + frobeniusClosure d μ η g := by
  unfold frobeniusClosure
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The Frobenius closure is additive on differences. -/
theorem frobeniusClosure_sub (f g : H ⟶ H) :
    frobeniusClosure d μ η (f - g) = frobeniusClosure d μ η f - frobeniusClosure d μ η g := by
  rw [eq_sub_iff_add_eq, ← frobeniusClosure_add, sub_add_cancel]

/-- The Frobenius closure is homogeneous. -/
theorem frobeniusClosure_smul (c : ℂ) (f : H ⟶ H) :
    frobeniusClosure d μ η (c • f) = c • frobeniusClosure d μ η f := by
  unfold frobeniusClosure
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The Frobenius closure is additive over finite sums. -/
theorem frobeniusClosure_sum {ι : Type} (s : Finset ι) (f : ι → (H ⟶ H)) :
    frobeniusClosure d μ η (∑ i ∈ s, f i) = ∑ i ∈ s, frobeniusClosure d μ η (f i) := by
  unfold frobeniusClosure
  rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The right Frobenius closure is homogeneous. -/
theorem frobeniusClosureRight_smul (c : ℂ) (f : H ⟶ H) :
    frobeniusClosureRight d μ η (c • f) = c • frobeniusClosureRight d μ η f := by
  unfold frobeniusClosureRight
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

variable {e : H ⟶ H}
/-- **The cup transposes a central point to itself**: for `Q` central for the coproduct, the cup `η μ^*` closed on
its first leg against `(η Q)^*` is `η Q`, when `μ (η ⊗ 1) = e` and `η Q e = η Q`. -/
theorem frobeniusCup_transpose (hes : d.adjoint e = e) (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e)
    {Q : H ⟶ H} (hQs : d.adjoint Q = Q) (hQμ : Q ≫ d.adjoint μ = d.adjoint μ ≫ (Q ▷ H))
    (hQe : η ≫ Q ≫ e = η ≫ Q) :
    (η ≫ d.adjoint μ) ≫ (d.adjoint (η ≫ Q) ▷ H) ≫ (λ_ H).hom = η ≫ Q := by
  have hcounit : d.adjoint μ ≫ (d.adjoint η ▷ H) ≫ (λ_ H).hom = e := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerRight, adj_leftUnitor_inv, hes, Category.assoc] using
      congrArg d.adjoint hunitL
  rw [d.adjoint_comp, hQs, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint μ) (Q ▷ H), ← hQμ, Category.assoc, hcounit, hQe]

/-- **The cup transposes a central point to itself on its second leg**: for `Q` central for the coproduct on the
second leg, the cup closed on its second leg against `(η Q)^*` is `η Q`, when `μ (1 ⊗ η) = e` and `η Q e = η Q`. -/
theorem frobeniusCup_transposeRight (hes : d.adjoint e = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    {Q : H ⟶ H} (hQs : d.adjoint Q = Q) (hQr : Q ≫ d.adjoint μ = d.adjoint μ ≫ (H ◁ Q))
    (hQe : η ≫ Q ≫ e = η ≫ Q) :
    (η ≫ d.adjoint μ) ≫ (H ◁ d.adjoint (η ≫ Q)) ≫ (ρ_ H).hom = η ≫ Q := by
  have hcounitR : d.adjoint μ ≫ (H ◁ d.adjoint η) ≫ (ρ_ H).hom = e := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, adj_rightUnitor_inv, hes, Category.assoc] using
      congrArg d.adjoint hunitR
  rw [d.adjoint_comp, hQs, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint μ) (H ◁ Q), ← hQr, Category.assoc, hcounitR, hQe]

/-- **The closure of a rank-one map** `v^* v` is `t t^*` for the transpose `t` of `v` by the cup. -/
theorem frobeniusClosure_rankOne (v : 𝟙_ C ⟶ H) :
    frobeniusClosure d μ η (d.adjoint v ≫ v) =
      ((η ≫ d.adjoint μ) ≫ (d.adjoint v ▷ H) ≫ (λ_ H).hom) ≫
        d.adjoint ((η ≫ d.adjoint μ) ≫ (d.adjoint v ▷ H) ≫ (λ_ H).hom) := by
  unfold frobeniusClosure
  simp only [d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight, d.adjoint_adjoint,
    MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The closure on the second leg of a rank-one map** `v^* v` is `t t^*` for the transpose `t` of `v` by the cup
on that leg. -/
theorem frobeniusClosureRight_rankOne (v : 𝟙_ C ⟶ H) :
    frobeniusClosureRight d μ η (d.adjoint v ≫ v) =
      ((η ≫ d.adjoint μ) ≫ (H ◁ d.adjoint v) ≫ (ρ_ H).hom) ≫
        d.adjoint ((η ≫ d.adjoint μ) ≫ (H ◁ d.adjoint v) ≫ (ρ_ H).hom) := by
  unfold frobeniusClosureRight
  simp only [d.adjoint_comp, d.adjoint_rightUnitor, d.adjoint_whiskerLeft, d.adjoint_adjoint,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The zigzag of the Frobenius cup on the range of `e`**: `(1 ⊗ (η μ^*)^*) (η μ^* ⊗ 1) = e`. -/
theorem frobeniusCup_zigzag_range (he : e ≫ e = e) (hes : d.adjoint e = e)
    (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) :
    (λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ d.adjoint (η ≫ d.adjoint μ)) ≫
      (ρ_ H).hom = e := by
  have hmirror : (d.adjoint μ ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ) = μ ≫ d.adjoint μ := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, d.adjoint_adjoint,
      adj_associator_inv, Category.assoc] using congrArg d.adjoint hfrob
  have hcounitR : d.adjoint μ ≫ (H ◁ d.adjoint η) ≫ (ρ_ H).hom = e := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, adj_rightUnitor_inv, hes, Category.assoc] using
      congrArg d.adjoint hunitR
  calc (λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ d.adjoint (η ≫ d.adjoint μ)) ≫
        (ρ_ H).hom
      = ((λ_ H).inv ≫ (η ▷ H)) ≫ ((d.adjoint μ ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ μ)) ≫ (H ◁ d.adjoint η) ≫
          (ρ_ H).hom := by
        rw [d.adjoint_comp, d.adjoint_adjoint, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = ((λ_ H).inv ≫ (η ▷ H) ≫ μ) ≫ (d.adjoint μ ≫ (H ◁ d.adjoint η) ≫ (ρ_ H).hom) := by
        rw [hmirror]
        simp only [Category.assoc]
    _ = e := by rw [hunitL, hcounitR, he]

/-- **The zigzag recovers an endomorphism from the cup**: `(1 ⊗ (η μ^*)^*) ((η μ^* (f ⊗ 1)) ⊗ 1) = e f`. -/
theorem frobeniusCup_zigzag_comp (he : e ≫ e = e) (hes : d.adjoint e = e)
    (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) (f : H ⟶ H) :
    (λ_ H).inv ≫ (((η ≫ d.adjoint μ) ≫ (f ▷ H)) ▷ H) ≫ (α_ H H H).hom ≫
      (H ◁ d.adjoint (η ≫ d.adjoint μ)) ≫ (ρ_ H).hom = e ≫ f := by
  rw [← frobeniusCup_zigzag_range he hes hunitL hunitR hfrob,
    MonoidalCategory.comp_whiskerRight (η ≫ d.adjoint μ) (f ▷ H) H]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.rightUnitor_naturality]

/-- **Projections under `e` whose closures sum to zero are zero** (the faithful positive states and the zigzag of
the cup): the closure of a projection `D` under `e` is `g g^*` for `g = η μ^* (D ⊗ 1)`; a sum of such terms with
vanishing state has vanishing terms, so `g = 0`, and the zigzag recovers `D = e D` from `g`. -/
theorem eq_zero_of_sum_frobeniusClosure (rows : ∀ X : C, d.toComplexDagger.RowState X) (he : e ≫ e = e)
    (hes : d.adjoint e = e) (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) {ι : Type} (s : Finset ι)
    (D : ι → (H ⟶ H)) (hDD : ∀ i, D i ≫ D i = D i) (hDs : ∀ i, d.adjoint (D i) = D i)
    (hDe : ∀ i, e ≫ D i = D i) (h0 : ∑ i ∈ s, frobeniusClosure d μ η (D i) = 0) : ∀ i ∈ s, D i = 0 := by
  have hgg : ∀ i, ((η ≫ d.adjoint μ) ≫ (D i ▷ H)) ≫ d.adjoint ((η ≫ d.adjoint μ) ≫ (D i ▷ H)) =
      frobeniusClosure d μ η (D i) := by
    intro i
    rw [d.adjoint_comp (η ≫ d.adjoint μ) (D i ▷ H), d.adjoint_whiskerRight, hDs i]
    calc ((η ≫ d.adjoint μ) ≫ (D i ▷ H)) ≫ (D i ▷ H) ≫ d.adjoint (η ≫ d.adjoint μ)
        = (η ≫ d.adjoint μ) ≫ ((D i ≫ D i) ▷ H) ≫ d.adjoint (η ≫ d.adjoint μ) := by
          rw [MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
      _ = frobeniusClosure d μ η (D i) := by
          rw [hDD i]
          rfl
  have hpos : ∀ i ∈ s, 0 ≤ ((rows (𝟙_ C)).functional (frobeniusClosure d μ η (D i))).re := fun i _ => by
    rw [← hgg i]
    exact (rows (𝟙_ C)).positive (H ⊗ H) _
  have hsum : ∑ i ∈ s, ((rows (𝟙_ C)).functional (frobeniusClosure d μ η (D i))).re = 0 := by
    rw [← Complex.re_sum, ← map_sum, h0, map_zero, Complex.zero_re]
  intro i hi
  have hre := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hsum i hi
  have him : ((rows (𝟙_ C)).functional (frobeniusClosure d μ η (D i))).im = 0 := by
    have hs : d.adjoint (frobeniusClosure d μ η (D i)) = frobeniusClosure d μ η (D i) := by
      rw [← hgg i, d.adjoint_comp, d.adjoint_adjoint]
    have h := (rows (𝟙_ C)).hermitian (frobeniusClosure d μ η (D i))
    rw [hs, Complex.star_def] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hz : (rows (𝟙_ C)).functional (((η ≫ d.adjoint μ) ≫ (D i ▷ H)) ≫
      d.adjoint ((η ≫ d.adjoint μ) ≫ (D i ▷ H))) = 0 := by
    rw [hgg i]
    exact Complex.ext hre him
  have hg0 := (rows (𝟙_ C)).faithful (H ⊗ H) _ hz
  have hzz := frobeniusCup_zigzag_comp he hes hunitL hunitR hfrob (D i)
  rw [hg0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, hDe i] at hzz
  exact hzz.symm

/-- **The norm of the unit cut by a central projection is `d_B` times its closure** on the second leg, when `Z` has
the centre column `μ^* (1 ⊗ Z) μ = d_B⁻¹ e` and the unit lies in the range of `e`. -/
theorem unitNorm_eq_closureRight (hes : d.adjoint e = e) (hηe : η ≫ e = η) {Z : H ⟶ H} {dB : ℝ}
    (hdB : 0 < dB) (hcol : d.adjoint μ ≫ (H ◁ Z) ≫ μ = ((dB : ℂ))⁻¹ • e) {Q : H ⟶ H}
    (hQZ : Q ≫ Z = Z ≫ Q) (hQr : Q ≫ d.adjoint μ = d.adjoint μ ≫ (H ◁ Q)) :
    η ≫ Q ≫ d.adjoint η = (dB : ℂ) • frobeniusClosureRight d μ η (Z ≫ Q) := by
  have hdB0 : (dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdB.ne'
  have he : e = (dB : ℂ) • (d.adjoint μ ≫ (H ◁ Z) ≫ μ) := by
    rw [hcol, smul_smul, mul_inv_cancel₀ hdB0, one_smul]
  have heη : e ≫ d.adjoint η = d.adjoint η := by
    have h := congrArg d.adjoint hηe
    rwa [d.adjoint_comp, hes] at h
  unfold frobeniusClosureRight
  rw [d.adjoint_comp η (d.adjoint μ), d.adjoint_adjoint]
  calc η ≫ Q ≫ d.adjoint η = η ≫ Q ≫ e ≫ d.adjoint η := by rw [heη]
    _ = (dB : ℂ) • (η ≫ (Q ≫ d.adjoint μ) ≫ (H ◁ Z) ≫ μ ≫ d.adjoint η) := by
        rw [he]
        simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc]
    _ = (dB : ℂ) • ((η ≫ d.adjoint μ) ≫ (H ◁ (Z ≫ Q)) ≫ μ ≫ d.adjoint η) := by
        rw [hQr, ← hQZ, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]


/-- **A map central for the product on both sides and natural for the self-passage commutes with the separability
projection** `Z = sepMorW d μ η s`: `Z (Q x) = Σ e_i (s (f_i ⊗ Q x)) = Σ e_i (Q (s (f_i ⊗ x))) = Q (Z x)` for the cup
`Σ e_i ⊗ f_i`. -/
theorem comp_sepMorW_comm {s : H ⊗ H ⟶ H ⊗ H} {Q : H ⟶ H} (hzl : (Q ▷ H) ≫ μ = μ ≫ Q)
    (hzr : (H ◁ Q) ≫ μ = μ ≫ Q) (hs : (H ◁ Q) ≫ s = s ≫ (Q ▷ H)) :
    Q ≫ sepMorW d μ η s = sepMorW d μ η s ≫ Q := by
  have h1 : (H ◁ Q) ≫ s ≫ μ = (s ≫ μ) ≫ Q := by
    rw [← Category.assoc, hs, Category.assoc, hzl, Category.assoc]
  unfold sepMorW
  calc Q ≫ (λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (s ≫ μ)) ≫ μ
      = (λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((H ◁ Q) ≫ s ≫ μ)) ≫ μ := by
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ ((s ≫ μ) ≫ Q)) ≫ μ := by rw [h1]
    _ = ((λ_ H).inv ≫ ((η ≫ d.adjoint μ) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ (s ≫ μ)) ≫ μ) ≫ Q := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, hzr]
        simp only [Category.assoc]

/-- **The block facts of a cut from closures** (Lemma 15.17): let `μ`, `η` be special and Frobenius on the
range of a projection `e` with the centre column `μ^* (1 ⊗ Z) μ = d_B⁻¹ e`, `Z` a projection under `e` fixing the
unit, and `Q_i` projections commuting with `Z`, central for the coproduct on both legs, with `η Q_i η^*` a nonzero
real multiple of the identity. If the closure of `Z ∑ Q_i` is `|ι|`, then `Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and
`η Q_i η^* = d_B`. -/
theorem blockCut_of_closures (rows : ∀ X : C, d.toComplexDagger.RowState X) (he : e ≫ e = e)
    (hes : d.adjoint e = e) (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ)
    (Z : H ⟶ H) (hZZ : Z ≫ Z = Z) (hZs : d.adjoint Z = Z) (hηZ : η ≫ Z = η) (hZe : Z ≫ e = Z)
    {ι : Type} [Fintype ι] (Q : ι → (H ⟶ H)) (hQQ : ∀ i, Q i ≫ Q i = Q i)
    (hQs : ∀ i, d.adjoint (Q i) = Q i) (hQZ : ∀ i, Q i ≫ Z = Z ≫ Q i)
    (hQμ : ∀ i, Q i ≫ d.adjoint μ = d.adjoint μ ≫ (Q i ▷ H))
    (hQr : ∀ i, Q i ≫ d.adjoint μ = d.adjoint μ ≫ (H ◁ Q i))
    (b : ι → ℝ) (hb0 : ∀ i, b i ≠ 0) (hb : ∀ i, η ≫ Q i ≫ d.adjoint η = (b i : ℂ) • 𝟙 (𝟙_ C))
    (hcl : frobeniusClosure d μ η (Z ≫ ∑ i, Q i) = (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C))
    {dB : ℝ} (hdB : 0 < dB) (hcol : d.adjoint μ ≫ (H ◁ Z) ≫ μ = ((dB : ℂ))⁻¹ • e) (i : ι) :
    Q i ≫ Z ≫ Q i = ((dB : ℂ))⁻¹ • (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) ∧
      η ≫ Q i ≫ d.adjoint η = (dB : ℂ) • 𝟙 (𝟙_ C) := by
  have heZ : e ≫ Z = Z := by
    have h := congrArg d.adjoint hZe
    rwa [d.adjoint_comp, hZs, hes] at h
  have hηe : η ≫ e = η := by rw [← hηZ, Category.assoc, hZe]
  -- the unit cut by a block
  have hve : ∀ j, η ≫ Q j ≫ e = η ≫ Q j := fun j => by
    calc η ≫ Q j ≫ e = (η ≫ Z) ≫ Q j ≫ e := by rw [hηZ]
      _ = η ≫ (Z ≫ Q j) ≫ e := by simp only [Category.assoc]
      _ = η ≫ (Q j ≫ Z) ≫ e := by rw [hQZ j]
      _ = η ≫ Q j ≫ Z := by rw [Category.assoc, hZe]
      _ = η ≫ Z ≫ Q j := by rw [hQZ j]
      _ = η ≫ Q j := by rw [← Category.assoc, hηZ]
  have hvv : ∀ j, (η ≫ Q j) ≫ d.adjoint (η ≫ Q j) = (b j : ℂ) • 𝟙 (𝟙_ C) := fun j => by
    rw [d.adjoint_comp, hQs j, Category.assoc, ← Category.assoc (Q j) (Q j), hQQ j]
    exact hb j
  have hsq : ∀ j, (d.adjoint (η ≫ Q j) ≫ η ≫ Q j) ≫ d.adjoint (η ≫ Q j) ≫ η ≫ Q j =
      (b j : ℂ) • (d.adjoint (η ≫ Q j) ≫ η ≫ Q j) := fun j => by
    calc (d.adjoint (η ≫ Q j) ≫ η ≫ Q j) ≫ d.adjoint (η ≫ Q j) ≫ η ≫ Q j
        = d.adjoint (η ≫ Q j) ≫ ((η ≫ Q j) ≫ d.adjoint (η ≫ Q j)) ≫ η ≫ Q j := by
          simp only [Category.assoc]
      _ = (b j : ℂ) • (d.adjoint (η ≫ Q j) ≫ η ≫ Q j) := by
          rw [hvv j, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  -- the projection `E_j` onto the cut unit
  obtain ⟨E, hE⟩ : ∃ E : ι → (H ⟶ H), ∀ j, E j = ((b j : ℂ))⁻¹ • (d.adjoint (η ≫ Q j) ≫ η ≫ Q j) :=
    ⟨_, fun j => rfl⟩
  have hclE : ∀ j, frobeniusClosure d μ η (E j) = 𝟙 (𝟙_ C) := fun j => by
    have hb0' : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 j)
    rw [hE j, frobeniusClosure_smul, frobeniusClosure_rankOne,
      frobeniusCup_transpose hes hunitL (hQs j) (hQμ j) (hve j), hvv j, smul_smul, inv_mul_cancel₀ hb0',
      one_smul]
  have hclRE : ∀ j, frobeniusClosureRight d μ η (E j) = 𝟙 (𝟙_ C) := fun j => by
    have hb0' : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 j)
    rw [hE j, frobeniusClosureRight_smul, frobeniusClosureRight_rankOne,
      frobeniusCup_transposeRight hes hunitR (hQs j) (hQr j) (hve j), hvv j, smul_smul, inv_mul_cancel₀ hb0',
      one_smul]
  have hEE : ∀ j, E j ≫ E j = E j := fun j => by
    have hb0' : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 j)
    rw [hE j, Linear.smul_comp, Linear.comp_smul, smul_smul, hsq j, smul_smul, mul_assoc, inv_mul_cancel₀ hb0',
      mul_one]
  have hEs : ∀ j, d.adjoint (E j) = E j := fun j => by
    rw [hE j, map_smulₛₗ, d.adjoint_comp (d.adjoint (η ≫ Q j)) (η ≫ Q j), d.adjoint_adjoint, map_inv₀,
      Complex.conj_ofReal]
  -- `E_j` lies below `P_j = Z Q_j`
  have hP : ∀ j, Q j ≫ Z ≫ Q j = Z ≫ Q j := fun j => by
    rw [← Category.assoc, hQZ j, Category.assoc, hQQ j]
  have hPP : ∀ j, (Z ≫ Q j) ≫ (Z ≫ Q j) = Z ≫ Q j := fun j => by
    rw [Category.assoc, ← Category.assoc (Q j) Z, hQZ j, Category.assoc, hQQ j, ← Category.assoc, hZZ]
  have hPs : ∀ j, d.adjoint (Z ≫ Q j) = Z ≫ Q j := fun j => by
    rw [d.adjoint_comp, hQs j, hZs, hQZ j]
  have hvP : ∀ j, (η ≫ Q j) ≫ (Z ≫ Q j) = η ≫ Q j := fun j => by
    rw [Category.assoc, hP j, ← Category.assoc, hηZ]
  have hPv : ∀ j, (Z ≫ Q j) ≫ d.adjoint (η ≫ Q j) = d.adjoint (η ≫ Q j) := fun j => by
    have h := congrArg d.adjoint (hvP j)
    rwa [d.adjoint_comp (η ≫ Q j) (Z ≫ Q j), hPs j] at h
  have hPE : ∀ j, (Z ≫ Q j) ≫ E j = E j := fun j => by
    rw [hE j, Linear.comp_smul, ← Category.assoc (Z ≫ Q j) (d.adjoint (η ≫ Q j)), hPv j]
  have hEP : ∀ j, E j ≫ (Z ≫ Q j) = E j := fun j => by
    rw [hE j, Linear.smul_comp, Category.assoc, hvP j]
  have heP : ∀ j, e ≫ (Z ≫ Q j) = Z ≫ Q j := fun j => by rw [← Category.assoc, heZ]
  have heE : ∀ j, e ≫ E j = E j := fun j => by rw [← hPE j, ← Category.assoc, heP j]
  -- the projections `P_j - E_j` have closures summing to zero, so they vanish
  have hDD : ∀ j, (Z ≫ Q j - E j) ≫ (Z ≫ Q j - E j) = Z ≫ Q j - E j := fun j => by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hPP j, hPE j, hEP j, hEE j]
    abel
  have hDs : ∀ j, d.adjoint (Z ≫ Q j - E j) = Z ≫ Q j - E j := fun j => by
    rw [map_sub, hPs j, hEs j]
  have hDe : ∀ j, e ≫ (Z ≫ Q j - E j) = Z ≫ Q j - E j := fun j => by
    rw [Preadditive.comp_sub, heP j, heE j]
  have hsum0 : ∑ j, frobeniusClosure d μ η (Z ≫ Q j - E j) = 0 := by
    simp only [frobeniusClosure_sub]
    rw [Finset.sum_sub_distrib, ← frobeniusClosure_sum, ← Preadditive.comp_sum, hcl]
    simp only [hclE, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, sub_self]
  have hPEi : Z ≫ Q i = E i := sub_eq_zero.mp
    (eq_zero_of_sum_frobeniusClosure rows he hes hunitL hunitR hfrob Finset.univ (fun j => Z ≫ Q j - E j)
      hDD hDs hDe hsum0 i (Finset.mem_univ i))
  -- the norm
  have hnorm : η ≫ Q i ≫ d.adjoint η = (dB : ℂ) • 𝟙 (𝟙_ C) := by
    rw [unitNorm_eq_closureRight hes hηe hdB hcol (hQZ i) (hQr i), hPEi, hclRE i]
  refine ⟨?_, hnorm⟩
  -- `b_i = d_B` on the image of `η Q_i`
  have hvv' : (η ≫ Q i) ≫ d.adjoint (η ≫ Q i) = (dB : ℂ) • 𝟙 (𝟙_ C) := by
    rw [d.adjoint_comp, hQs i, Category.assoc, ← Category.assoc (Q i) (Q i), hQQ i]
    exact hnorm
  have hsq' : (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) ≫ d.adjoint (η ≫ Q i) ≫ η ≫ Q i =
      (dB : ℂ) • (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) := by
    calc (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) ≫ d.adjoint (η ≫ Q i) ≫ η ≫ Q i
        = d.adjoint (η ≫ Q i) ≫ ((η ≫ Q i) ≫ d.adjoint (η ≫ Q i)) ≫ η ≫ Q i := by
          simp only [Category.assoc]
      _ = (dB : ℂ) • (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) := by
          rw [hvv', Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have hdiff : ((b i : ℂ) - dB) • (d.adjoint (η ≫ Q i) ≫ η ≫ Q i) = 0 := by
    rw [sub_smul, ← hsq i, ← hsq', sub_self]
  rw [hP i, hPEi, hE i]
  by_cases hbd : (b i : ℂ) - dB = 0
  · rw [sub_eq_zero.mp hbd]
  · have hX : d.adjoint (η ≫ Q i) ≫ η ≫ Q i = 0 := by
      have h := congrArg (fun f => ((b i : ℂ) - dB)⁻¹ • f) hdiff
      simpa only [smul_smul, inv_mul_cancel₀ hbd, one_smul, smul_zero] using h
    rw [hX, smul_zero, smul_zero]

/-! ### The block facts of a range vacuum with its centre projection -/

namespace RangeCentre

variable (B : RangeCentre d H)

/-- **The block facts of a range vacuum from closures** (Lemma 15.17): for projections `Q_i` commuting
with the centre projection `Z = sepMorW d mul unit self`, central for the product on both sides, with `η Q_i η^*` a
nonzero real multiple of the identity, if `Z` is idempotent and fixes the unit and the closure of `Z ∑ Q_i` is
`|ι|`, then `Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and `η Q_i η^* = d_B`. -/
theorem blockCut_of_closures (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (hZZ : sepMorW d B.mul B.unit B.self ≫ sepMorW d B.mul B.unit B.self = sepMorW d B.mul B.unit B.self)
    (hηZ : B.unit ≫ sepMorW d B.mul B.unit B.self = B.unit)
    {ι : Type} [Fintype ι] (Q : ι → (H ⟶ H)) (hQQ : ∀ i, Q i ≫ Q i = Q i)
    (hQs : ∀ i, d.adjoint (Q i) = Q i)
    (hQZ : ∀ i, Q i ≫ sepMorW d B.mul B.unit B.self = sepMorW d B.mul B.unit B.self ≫ Q i)
    (hzl : ∀ i, (Q i ▷ H) ≫ B.mul = B.mul ≫ Q i) (hzr : ∀ i, (H ◁ Q i) ≫ B.mul = B.mul ≫ Q i)
    (b : ι → ℝ) (hb0 : ∀ i, b i ≠ 0) (hb : ∀ i, B.unit ≫ Q i ≫ d.adjoint B.unit = (b i : ℂ) • 𝟙 (𝟙_ C))
    (hcl : frobeniusClosure d B.mul B.unit (sepMorW d B.mul B.unit B.self ≫ ∑ i, Q i) =
      (Fintype.card ι : ℂ) • 𝟙 (𝟙_ C)) (i : ι) :
    Q i ≫ sepMorW d B.mul B.unit B.self ≫ Q i =
        ((B.dB : ℂ))⁻¹ • (d.adjoint (B.unit ≫ Q i) ≫ B.unit ≫ Q i) ∧
      B.unit ≫ Q i ≫ d.adjoint B.unit = (B.dB : ℂ) • 𝟙 (𝟙_ C) := by
  have hQμ : ∀ i, Q i ≫ d.adjoint B.mul = d.adjoint B.mul ≫ (Q i ▷ H) := fun i => by
    have h := congrArg d.adjoint (hzl i)
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hQs] at h
    exact h.symm
  have hQr : ∀ i, Q i ≫ d.adjoint B.mul = d.adjoint B.mul ≫ (H ◁ Q i) := fun i => by
    have h := congrArg d.adjoint (hzr i)
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hQs] at h
    exact h.symm
  have hZe : sepMorW d B.mul B.unit B.self ≫ B.e = sepMorW d B.mul B.unit B.self := by
    unfold sepMorW
    simp only [Category.assoc, B.mul_proj]
  exact SymPlGH.Evaluation.Odd.Structure.blockCut_of_closures rows B.e_idem B.e_adj B.unit_mul B.mul_unit
    B.frobenius _ hZZ B.centre_adjoint hηZ hZe Q hQQ hQs hQZ hQμ hQr b hb0 hb hcl B.dB_pos B.centre_column i

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
