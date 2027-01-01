module

public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre of a cut by a central projection is spanned by its unit, from the centre column (Lemma 15.17)

See Lemma 15.17.

Let a host `H` carry a product `μ` and a unit `η`, special and Frobenius on the range of a projection `e`, with a
self-adjoint idempotent `Z` and the centre column `μ^* (1 ⊗ Z) μ = b⁻¹ e`. Let `P` be a projection under `e`
commuting with the coproduct on the second leg, whose cut unit `c = η P` is fixed by `Z` and has the Gram
`c c^* = b o` for a closed arrow `o` acting trivially on `c`. Then `P Z P = b⁻¹ c^* c`
(`cutCentre_eq_of_column`): the centre of the cut is the line of its unit.

* The zigzag of the Frobenius cup on its second leg recovers an endomorphism from the cup
  (`frobeniusCup_zigzagRight_range`, `frobeniusCup_zigzagRight_comp`).
* Proof: the closure on the second leg of `P Z P` is `c μ^* (1 ⊗ Z) μ c^* = b⁻¹ c c^* = o` by the centre column,
  and that of `E = b⁻¹ c^* c` is `b⁻¹ t t^*` for the transpose `t = c` of `c^*` by the cup, also `o`. With the
  projection `T = Z - E` (`E` lies under `Z`) and `P E P = E`, `P Z P - E = (P T)(P T)^*`, whose closure is `g g^*` for
  `g = η μ^* (1 ⊗ P T)`. It vanishes, so `g = 0` by a faithful positive state, and the zigzag gives `P T = 0`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} {e : H ⟶ H}

private theorem adjoint_leftUnitor_inv' (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- **The zigzag of the Frobenius cup on its second leg, on the range of `e`**:
`((η μ^*)^* ⊗ 1)(1 ⊗ η μ^*) = e`. -/
theorem frobeniusCup_zigzagRight_range (he : e ≫ e = e) (hes : d.adjoint e = e)
    (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) :
    (ρ_ H).inv ≫ (H ◁ (η ≫ d.adjoint μ)) ≫ (α_ H H H).inv ≫ (d.adjoint (η ≫ d.adjoint μ) ▷ H) ≫
      (λ_ H).hom = e := by
  have hcounitL : d.adjoint μ ≫ (d.adjoint η ▷ H) ≫ (λ_ H).hom = e := by
    simpa only [d.adjoint_comp, d.adjoint_whiskerRight, adjoint_leftUnitor_inv', hes, Category.assoc] using
      congrArg d.adjoint hunitL
  calc (ρ_ H).inv ≫ (H ◁ (η ≫ d.adjoint μ)) ≫ (α_ H H H).inv ≫ (d.adjoint (η ≫ d.adjoint μ) ▷ H) ≫
        (λ_ H).hom
      = ((ρ_ H).inv ≫ (H ◁ η)) ≫ ((H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H)) ≫ (d.adjoint η ▷ H) ≫
          (λ_ H).hom := by
        rw [d.adjoint_comp, d.adjoint_adjoint, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = ((ρ_ H).inv ≫ (H ◁ η) ≫ μ) ≫ (d.adjoint μ ≫ (d.adjoint η ▷ H) ≫ (λ_ H).hom) := by
        rw [hfrob]
        simp only [Category.assoc]
    _ = e := by rw [hunitR, hcounitL, he]

/-- **The zigzag on the second leg recovers an endomorphism from the cup**:
`((η μ^*)^* ⊗ 1)(1 ⊗ (1 ⊗ f) η μ^*) = e f`. -/
theorem frobeniusCup_zigzagRight_comp (he : e ≫ e = e) (hes : d.adjoint e = e)
    (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) (f : H ⟶ H) :
    (ρ_ H).inv ≫ (H ◁ ((η ≫ d.adjoint μ) ≫ (H ◁ f))) ≫ (α_ H H H).inv ≫
      (d.adjoint (η ≫ d.adjoint μ) ▷ H) ≫ (λ_ H).hom = e ≫ f := by
  rw [← frobeniusCup_zigzagRight_range he hes hunitL hunitR hfrob, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.leftUnitor_naturality]

/-- **The centre of the cut by a central projection is the line of its unit** (Lemma 15.17): for a
projection `P` under `e`, commuting with the coproduct on the second leg, whose cut unit `c = η P` is fixed by a
self-adjoint idempotent `Z` with the centre column `μ^* (1 ⊗ Z) μ = b⁻¹ e`, and has the Gram `c c^* = b o` for a
closed arrow `o` with `o c = c`: `P Z P = b⁻¹ c^* c`. -/
theorem cutCentre_eq_of_column (φ : d.toComplexDagger.RowState (𝟙_ C)) (he : e ≫ e = e)
    (hes : d.adjoint e = e) (hunitL : (λ_ H).inv ≫ (η ▷ H) ≫ μ = e) (hunitR : (ρ_ H).inv ≫ (H ◁ η) ≫ μ = e)
    (hfrob : (H ◁ d.adjoint μ) ≫ (α_ H H H).inv ≫ (μ ▷ H) = μ ≫ d.adjoint μ) {Z : H ⟶ H} {b : ℝ} (hb : b ≠ 0)
    (hcol : d.adjoint μ ≫ (H ◁ Z) ≫ μ = ((b : ℂ))⁻¹ • e) (hZs : d.adjoint Z = Z) (hZZ : Z ≫ Z = Z)
    {P : H ⟶ H} (hPs : d.adjoint P = P) (hPP : P ≫ P = P) (hPe' : P ≫ e = P)
    (hPr : P ≫ d.adjoint μ = d.adjoint μ ≫ (H ◁ P)) (hcZ : (η ≫ P) ≫ Z = η ≫ P) {o : 𝟙_ C ⟶ 𝟙_ C}
    (hnorm : (η ≫ P) ≫ d.adjoint (η ≫ P) = (b : ℂ) • o) (hoc : o ≫ η ≫ P = η ≫ P) :
    P ≫ Z ≫ P = ((b : ℂ))⁻¹ • (d.adjoint (η ≫ P) ≫ η ≫ P) := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  obtain ⟨c, hc⟩ : ∃ c, c = η ≫ P := ⟨_, rfl⟩
  rw [← hc] at hcZ hnorm hoc ⊢
  -- the cut unit
  have hPe : e ≫ P = P := by
    have h := congrArg d.adjoint hPe'
    rwa [d.adjoint_comp, hes, hPs] at h
  have hcP : c ≫ P = c := by rw [hc, Category.assoc, hPP]
  have hce : c ≫ e = c := by rw [hc, Category.assoc, hPe']
  have hPc : P ≫ d.adjoint c = d.adjoint c := by
    have h := congrArg d.adjoint hcP
    rwa [d.adjoint_comp, hPs] at h
  have hZc : Z ≫ d.adjoint c = d.adjoint c := by
    have h := congrArg d.adjoint hcZ
    rwa [d.adjoint_comp, hZs] at h
  have hPr' : (H ◁ P) ≫ μ = μ ≫ P := by
    have h := congrArg d.adjoint hPr
    simp only [d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerLeft, hPs] at h
    exact h.symm
  have hcup : c ≫ d.adjoint μ = (η ≫ d.adjoint μ) ≫ (H ◁ P) := by
    rw [hc, Category.assoc, hPr, Category.assoc]
  have hcupA : (H ◁ P) ≫ μ ≫ d.adjoint η = μ ≫ d.adjoint c := by
    rw [← Category.assoc, hPr', Category.assoc, hc, d.adjoint_comp, hPs]
  have hcap : d.adjoint (η ≫ d.adjoint μ) = μ ≫ d.adjoint η := by rw [d.adjoint_comp, d.adjoint_adjoint]
  -- the closure of `P Z P`
  have hclZ : frobeniusClosureRight d μ η (P ≫ Z ≫ P) = o := by
    unfold frobeniusClosureRight
    rw [hcap]
    calc (η ≫ d.adjoint μ) ≫ (H ◁ (P ≫ Z ≫ P)) ≫ μ ≫ d.adjoint η
        = (c ≫ d.adjoint μ) ≫ (H ◁ Z) ≫ ((H ◁ P) ≫ μ ≫ d.adjoint η) := by
          rw [hcup]
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = c ≫ (d.adjoint μ ≫ (H ◁ Z) ≫ μ) ≫ d.adjoint c := by
          rw [hcupA]
          simp only [Category.assoc]
      _ = o := by
          rw [hcol, Linear.smul_comp, Linear.comp_smul, ← Category.assoc c e, hce, hnorm, smul_smul,
            inv_mul_cancel₀ hb', one_smul]
  -- the projection onto the line of the cut unit
  obtain ⟨E, hE⟩ : ∃ E, E = ((b : ℂ))⁻¹ • (d.adjoint c ≫ c) := ⟨_, rfl⟩
  have htr : (η ≫ d.adjoint μ) ≫ (H ◁ d.adjoint c) ≫ (ρ_ H).hom = c := by
    rw [hc]
    exact frobeniusCup_transposeRight hes hunitR hPs hPr (by rw [hPe'])
  have hclE : frobeniusClosureRight d μ η E = o := by
    rw [hE, frobeniusClosureRight_smul, frobeniusClosureRight_rankOne, htr, hnorm, smul_smul,
      inv_mul_cancel₀ hb', one_smul]
  have hEs : d.adjoint E = E := by
    rw [hE, LinearMap.map_smulₛₗ, d.adjoint_comp, d.adjoint_adjoint, map_inv₀, Complex.conj_ofReal]
  have hZE : Z ≫ E = E := by rw [hE, Linear.comp_smul, ← Category.assoc, hZc]
  have hEZ : E ≫ Z = E := by rw [hE, Linear.smul_comp, Category.assoc, hcZ]
  have hEE : E ≫ E = E := by
    have h2 : (d.adjoint c ≫ c) ≫ (d.adjoint c ≫ c) = (b : ℂ) • (d.adjoint c ≫ c) := by
      calc (d.adjoint c ≫ c) ≫ (d.adjoint c ≫ c) = d.adjoint c ≫ (c ≫ d.adjoint c) ≫ c := by
            simp only [Category.assoc]
        _ = (b : ℂ) • (d.adjoint c ≫ o ≫ c) := by rw [hnorm, Linear.smul_comp, Linear.comp_smul]
        _ = (b : ℂ) • (d.adjoint c ≫ c) := by rw [hoc]
    rw [hE, Linear.smul_comp, Linear.comp_smul, smul_smul, h2, smul_smul]
    congr 1
    field_simp
  have hPEP : P ≫ E ≫ P = E := by
    rw [hE, Linear.smul_comp, Linear.comp_smul, Category.assoc, hcP, ← Category.assoc, hPc]
  -- the complementary projection under `Z`
  obtain ⟨T, hT⟩ : ∃ T, T = Z - E := ⟨_, rfl⟩
  have hTT : T ≫ T = T := by
    rw [hT, Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, hZZ, hZE, hEZ, hEE]
    abel
  have hTs : d.adjoint T = T := by rw [hT, map_sub, hZs, hEs]
  have hsplit : P ≫ Z ≫ P = P ≫ T ≫ P + E := by
    rw [hT, Preadditive.sub_comp, Preadditive.comp_sub, hPEP, sub_add_cancel]
  -- the closure of `P T P` vanishes
  have hclT : frobeniusClosureRight d μ η (P ≫ T ≫ P) = 0 := by
    have hadd : frobeniusClosureRight d μ η (P ≫ T ≫ P + E) =
        frobeniusClosureRight d μ η (P ≫ T ≫ P) + frobeniusClosureRight d μ η E := by
      unfold frobeniusClosureRight
      rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
    rw [← hsplit, hclZ, hclE] at hadd
    exact add_right_cancel (hadd.symm.trans (zero_add o).symm)
  obtain ⟨g, hg⟩ : ∃ g, g = (η ≫ d.adjoint μ) ≫ (H ◁ (P ≫ T)) := ⟨_, rfl⟩
  have hgg : g ≫ d.adjoint g = frobeniusClosureRight d μ η (P ≫ T ≫ P) := by
    have hPTs : d.adjoint (P ≫ T) = T ≫ P := by rw [d.adjoint_comp, hTs, hPs]
    unfold frobeniusClosureRight
    rw [hg, d.adjoint_comp ((η ≫ d.adjoint μ)) (H ◁ (P ≫ T)), d.adjoint_whiskerLeft, hPTs]
    calc ((η ≫ d.adjoint μ) ≫ (H ◁ (P ≫ T))) ≫ (H ◁ (T ≫ P)) ≫ d.adjoint (η ≫ d.adjoint μ)
        = (η ≫ d.adjoint μ) ≫ (H ◁ (P ≫ (T ≫ T) ≫ P)) ≫ d.adjoint (η ≫ d.adjoint μ) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by rw [hTT]
  have hg0 : g = 0 := φ.faithful _ g (by rw [hgg, hclT, map_zero])
  -- the zigzag recovers `P T`
  have hzz := frobeniusCup_zigzagRight_comp he hes hunitL hunitR hfrob (P ≫ T)
  rw [← hg, hg0, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero, ← Category.assoc,
    hPe] at hzz
  rw [hsplit, ← Category.assoc, ← hzz, Limits.zero_comp, zero_add, hE]
