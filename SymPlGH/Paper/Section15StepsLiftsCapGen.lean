module

public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43(ii): the cap of the leg, for charts with any leg

At a place of the distinguished classes and charts `K` over the outer codes of the shores whose legs obey the
laws at the place (`LegPlaceLaws`), the cap of the leg satisfies `ev ev^* = λ₀` with `λ₀ = |S| |T| / q > 0`.

* `legCap_gram_shoreGen`: Lemma 15.43(ii), first part.

Paper: Lemma 15.43(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **Lemma 15.43(ii), first part: `ev ev^* = λ₀`** with `λ₀ = |S| |T| / q > 0`, at a place of the
distinguished classes, for charts `K` with the laws of the legs. -/
theorem legCap_gram_shoreGen (M : pair.ShoreMatrices C finite charts)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {N : ℕ}
    (sort : Fin N → Bool) (lnum rnum : Fin N) (hl : sort lnum = false) (hr : sort rnum = true)
    (a : (outerCodeFamily _ _ M.hL M.hR).X (sort lnum)) (b : (outerCodeFamily _ _ M.hL M.hR).X (sort rnum))
    (ha : HEq a charts.left.referenceClass) (hb : HEq b charts.right.referenceClass)
    (L : LegPlaceLaws K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b)) :
    legCap K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b) *
        (legCap K sort (place (outerCodeFamily _ _ M.hL M.hR) sort lnum rnum a b))ᴴ =
      (((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ) • 1 ∧
      0 < (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [show ((((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹ : ℝ) : ℂ)) =
        (pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹ by push_cast; ring]
    exact L.legCap_gram
  · obtain ⟨⟨x, hx⟩⟩ := M.nonemptyS
    obtain ⟨⟨y, hy⟩⟩ := M.nonemptyT
    have hq : (0 : ℝ) < q := by exact_mod_cast Fin.pos x
    have h1 : (0 : ℝ) < pair.rightSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
    have h2 : (0 : ℝ) < pair.leftSupport.card := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy⟩
    positivity

end SymPlGH.Paper.Section15Steps
