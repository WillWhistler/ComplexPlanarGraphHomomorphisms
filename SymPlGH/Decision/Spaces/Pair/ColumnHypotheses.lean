module

public import SymPlGH.Decision.Spaces.Pair.ColumnTable
public import SymPlGH.Evaluation.Odd.Detectors.ColumnRules
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal

/-!
# The Gram, positivity and projection hypotheses of the table of columns (Section 44)

Section 43 (the existence lemma and its first two conditions) and Theorem 44.4 (the full Gram has
actual serial powers at the fixed boundary …, so by Lemma 13.3 it equals `λ` times a projection; `u u^*` … is the
restriction of an actual bimodule projection on the whole output word. Section 15 therefore gives the projection
equation).

* **The expressions are actual** when the leaves, the joins and the bends keep an actual class
  (`LineExpr.ev_mem_actual`).
* **Gram** (`lineGram_of_finitePowers`): at bimodules, `LineGram` holds when the Gram of every expression has its
  positive powers on finitely many rays (the powers rule, `BimCat.exists_gram_of_finitePowers`).
* **Positivity** (`linePos_bimCat`): at bimodules, `LinePos` holds (`BimCat.eq_zero_of_gram`).
* **Projection** (`lineProj_of_actual`): `LineProj` holds when the expressions are actual, the passages of every
  detector are natural for the idempotent scalar multiples of actual maps (the projection rule at the actual maps),
  and `LineGram` and `LinePos` hold (`Detectors.natural_gram_range`); for passages through the words of the table
  only, the projection rule is needed at the actual endomorphisms of the words (`WordPassages.lineProj_of_actual`,
  `Detectors.passNatural_gram_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Frames

universe u v

section Actual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (act : ActualClass d) {T : LineData C}

variable {Ξ : Type}

/-- **The projection hypothesis of the table at passages through the words** (Sections 15 and 43 and Theorem 44.4):
`WordPassages.LineProj` from actual expressions, the projection rule at the idempotent scalar multiples of actual
endomorphisms of the words for every passage, the Gram and positivity. -/
theorem WordPassages.lineProj_of_actual (Xs : Ξ → WordPassages d T)
    (hact : ∀ (g : T.Gl) (e : LineExpr T g), e.ev ∈ act.actual)
    (core : ∀ (x : Ξ) {w : T.W} (A : T.ob w ⟶ T.ob w) (c : ℂ), A ∈ act.actual → c ≠ 0 →
      (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A → (Xs x).Natural (c⁻¹ • A))
    (gram : LineGram d T) (pos : LinePos d T) : WordPassages.LineProj Xs := by
  intro g e x
  obtain ⟨c, h, hg, hh, -⟩ := gram g e
  exact SymPlGH.Evaluation.Odd.Detectors.passNatural_gram_range ((Xs x).pass e.wd)
    (fun A c hA hc hJ => core x A c hA hc hJ) e.ev (hact g e) hg hh (fun hc => pos g e c h hg hc)

variable (Xs : Ξ → DetectorPassage d)

/-- **The projection hypothesis of the table** (Sections 15 and 43 and Theorem 44.4): `LineProj`
from actual expressions,
the projection rule at the idempotent scalar multiples of actual maps for every detector, the Gram and positivity. -/
theorem lineProj_of_actual (hact : ∀ (g : T.Gl) (e : LineExpr T g), e.ev ∈ act.actual)
    (core : ∀ (x : Ξ) {W : C} (A : W ⟶ W) (c : ℂ), A ∈ act.actual → c ≠ 0 → (c⁻¹ • A) ≫ (c⁻¹ • A) = c⁻¹ • A →
      (Xs x).Natural (c⁻¹ • A))
    (gram : LineGram d T) (pos : LinePos d T) : LineProj Xs T :=
  WordPassages.lineProj_of_actual act (fun x => (Xs x).atWords T) hact
    (fun x _ A c hA hc hJ => core x A c hA hc hJ) gram pos

end Actual

section Bim

open SymPlGH.Evaluation.Odd.Chains

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (T : LineData (BimCat F))

/-- **The Gram hypothesis of the table at bimodules** (Section 43, Theorem 44.4 and Lemma 13.3):
`LineGram` when the Gram of
every expression has its positive powers on finitely many rays. -/
theorem lineGram_of_finitePowers
    (hfin : ∀ (g : T.Gl) (e : LineExpr T g), FinitePowerRays (BimCat.mat (e.ev ≫ BimCat.adj e.ev))) :
    LineGram BimCat.bimMonoidalDagger T := by
  intro g e
  obtain ⟨c, h, h1, h2, h3, -⟩ := BimCat.exists_gram_of_finitePowers e.ev (hfin g e)
  exact ⟨c, h, h1, h2, h3⟩

/-- **The positivity hypothesis of the table at bimodules** (Section 43): an expression with Gram `0 · h` vanishes. -/
theorem linePos_bimCat : LinePos BimCat.bimMonoidalDagger T :=
  fun _ e _ _ hU hc => BimCat.eq_zero_of_gram e.ev hU hc

end Bim

end SymPlGH.Decision.Spaces.Pair
