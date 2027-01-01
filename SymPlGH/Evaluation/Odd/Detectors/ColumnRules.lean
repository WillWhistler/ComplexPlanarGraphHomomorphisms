module

public import SymPlGH.Evaluation.Odd.Detectors.Rules
public import SymPlGH.Evaluation.Odd.Detectors.Neutrality
public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import SymPlGH.Decision.Spaces.Pair.ColumnTable

/-!
# The Gram and the projection rule of the columns of a table (Section 44)

Section 44 (the existence lemma: `U^*U = λh` for `λ > 0` and a projection `h`, and `u u^*`
intertwines each passage; the full Gram has actual serial powers at the fixed boundary of
the twisted line, so by Lemma 13.1 it equals `λ` times a projection, and `u u^*` is the restriction of an actual
bimodule projection on the whole output word. Lemma 15.16 therefore gives the projection equation),
Lemma 15.16, Lemma 13.1 (the powers rule).

* **The Gram of a map whose Gram has finitely many power rays** (`BimCat.exists_gram_of_finitePowers`): a bimodule
  map `U : L → W` whose Gram `U U^*` on `L` (diagrammatic order `U ≫ U^*`) has its positive powers on finitely many
  rays is `c h` with `h` a self-adjoint idempotent bimodule map fixing `U`, `h ≫ U = U` (the powers rule through
  `slotGram`); it holds on every line, twisted or not. A Gram `c h` with `c = 0` is that of `U = 0`
  (`BimCat.eq_zero_of_gram`).
* **The projection rule at the range of a column** (`wordNatural_column`): for a system of word passages with the
  density law (Lemma 15.16) and a map `U` into a word with Gram `c h`, `c ≠ 0`, `h ≫ U = U`, the range
  projection `c⁻¹ U^* U` is idempotent; when it is actual and tensor faithful on the detector, `U^* U` is natural for
  the passages (`projectionRule`, natural maps being closed under scalars, `WordNatural.smul`).
* **The same for a detector of the natural category** (`natural_gram_range`): for a detector (Section 44) whose passages
  are natural for the scalar multiples `c⁻¹ A` of actual maps `A` that are idempotent (the projection rule at the
  actual maps), an actual map `U` with Gram `c h`, `h ≫ U = U`, and `U = 0` when `c = 0`, has `U^* U` natural. It is
  proved at one passage through the target of `U` (`passNatural_gram_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory Matrix SymPlGH.Evaluation.Frames
open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The Gram of a map is a multiple of a projection fixing it when its powers lie on finitely many rays**
(Section 44 and Lemma 13.1): `U ≫ U^* = c h` with `h` a self-adjoint idempotent bimodule map and `h ≫ U = U`. -/
theorem exists_gram_of_finitePowers {X Y : BimCat F} (U : X ⟶ Y)
    (hfin : FinitePowerRays (mat (U ≫ adj U))) :
    ∃ (c : ℂ) (h : X ⟶ X), U ≫ adj U = c • h ∧ h ≫ U = U ∧ adj h = h ∧ h ≫ h = h := by
  by_cases hU : U = 0
  · refine ⟨0, 0, ?_, ?_, ?_, ?_⟩
    · rw [hU, zero_smul, Limits.zero_comp]
    · rw [hU, Limits.comp_zero]
    · apply mat_injective
      rw [mat_adj, mat_zero, conjTranspose_zero]
    · rw [Limits.zero_comp]
  · have hf : mat U ≠ 0 := fun h0 => hU (mat_injective (by rw [h0, mat_zero]))
    have hfin' : FinitePowerRays ((mat U)ᴴ * mat U) := by
      rw [mat_comp, mat_adj] at hfin
      exact hfin
    obtain ⟨c, hc, P, hP, hgram, hfix⟩ := Detectors.slotGram hf hfin'
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hmat : mat ((c : ℂ)⁻¹ • (U ≫ adj U)) = P := by
      rw [mat_smul, mat_comp, mat_adj, hgram, smul_smul, inv_mul_cancel₀ hc', one_smul]
    refine ⟨(c : ℂ), (c : ℂ)⁻¹ • (U ≫ adj U), ?_, ?_, ?_, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ hc', one_smul]
    · apply mat_injective
      rw [mat_comp, hmat]
      exact hfix
    · apply mat_injective
      rw [mat_adj, hmat]
      exact hP.hermitian
    · apply mat_injective
      rw [mat_comp, hmat]
      exact hP.idempotent

/-- **A map with Gram zero is zero** (positivity of the dagger): `U ≫ U^* = 0 • h` forces `U = 0`. -/
theorem eq_zero_of_gram {X Y : BimCat F} (U : X ⟶ Y) {c : ℂ} {h : X ⟶ X} (hU : U ≫ adj U = c • h) (hc : c = 0) :
    U = 0 := by
  rw [hc, zero_smul] at hU
  have e := congrArg mat hU
  rw [mat_comp, mat_adj, mat_zero] at e
  apply mat_injective
  rw [mat_zero]
  exact conjTranspose_mul_self_eq_zero.mp e

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act} {X : C}
  {r : ∀ T, Passage d X (D.wordObj T)}

/-- Maps natural for the word passages are closed under scalars. -/
theorem WordNatural.smul (a : ℂ) {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'} (hf : WordNatural r f) :
    WordNatural r (a • f) := by
  unfold WordNatural at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

section Natural

open SymPlGH.Decision.Spaces.Pair

/-- **The range of a column is natural for a passage satisfying the projection rule at the actual maps**
(Section 44 and Lemma 15.16): if a passage `p` of `X` through `W` is natural for every idempotent scalar multiple
`c⁻¹ A`, `c ≠ 0`, of an actual endomorphism `A` of `W`, then for an actual map `U : L → W` with Gram `U ≫ U^* = c h`,
`h ≫ U = U`, and `U = 0` when `c = 0`, the map `U^* U` is natural for `p`. -/
theorem passNatural_gram_range {Xo W : C} (p : Passage d Xo W)
    (core : ∀ (A : W ⟶ W) (c : ℂ), A ∈ act.actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
      PassNatural p p (c⁻¹ • A))
    {L : C} (U : L ⟶ W) (hU : U ∈ act.actual) {c : ℂ} {h : L ⟶ L} (hg : U ≫ d.adjoint U = c • h)
    (hh : h ≫ U = U) (hpos : c = 0 → U = 0) : PassNatural p p (d.adjoint U ≫ U) := by
  by_cases hc : c = 0
  · rw [hpos hc, Limits.comp_zero]
    exact PassNatural.zero
  · have hJ : (c⁻¹ • (d.adjoint U ≫ U)) ≫ (c⁻¹ • (d.adjoint U ≫ U)) = c⁻¹ • (d.adjoint U ≫ U) := by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, ← Category.assoc U, hg, Linear.smul_comp,
        Linear.comp_smul, hh, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    have hn := (core _ c (act.comp_mem (act.adjoint_mem hU) hU) hc hJ).smul c
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at hn

end Natural

end SymPlGH.Evaluation.Odd.Detectors
