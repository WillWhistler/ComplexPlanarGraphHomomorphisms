module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourProbeNormalForm
/-!
# Three-probe local branches in Cai–Fu Lemma 7.7

For three distinct unary weights, product-type contractions at all
three ports and a non-product ternary source leave only three
possible first-port patterns: one D and one E, a lone D, or a lone
E. Every weight not assigned D or E has zero determinant. The
proof uses the checked two-D, two-E, and three-determinant
exclusion lemmas.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

set_option maxRecDepth 8192

/-- A complete finite count of three objects in the D, E, and
determinant classes. -/
theorem caiFuThreeThreeColour_cases :
    ∀ colour : Fin 3 → Fin 3,
      (∃ i j : Fin 3,
        i ≠ j ∧ colour i = 0 ∧ colour j = 0) ∨
      (∃ i j : Fin 3,
        i ≠ j ∧ colour i = 1 ∧ colour j = 1) ∨
      (∀ i : Fin 3, colour i = 2) ∨
      (∃ d e : Fin 3,
        d ≠ e ∧ colour d = 0 ∧ colour e = 1 ∧
          ∀ r : Fin 3, r ≠ d → r ≠ e → colour r = 2) ∨
      (∃ d : Fin 3,
        colour d = 0 ∧
          ∀ r : Fin 3, r ≠ d → colour r = 2) ∨
      (∃ e : Fin 3,
        colour e = 1 ∧
          ∀ r : Fin 3, r ≠ e → colour r = 2) := by
  decide

/-- The local first-port classification from the published
three-weight hypothesis, before the cross-port graph analysis. -/
theorem caiFuTernary_threeFiniteProbes_firstBranches
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : Fin 3 → P.K)
    (hinjective : Function.Injective weight)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table (weight index))))
    (hmiddle : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleContraction P table (weight index))))
    (hlast : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastContraction P table (weight index)))) :
    (∃ d e : Fin 3,
      d ≠ e ∧
        CaiFuTernaryFirstD P table (weight d) ∧
        CaiFuTernaryFirstE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ d → r ≠ e →
          caiFuTernaryFirstDet table (weight r) = 0) ∨
    (∃ d : Fin 3,
      CaiFuTernaryFirstD P table (weight d) ∧
        ∀ r : Fin 3, r ≠ d →
          caiFuTernaryFirstDet table (weight r) = 0) ∨
    (∃ e : Fin 3,
      CaiFuTernaryFirstE P table (weight e) ∧
        ∀ r : Fin 3, r ≠ e →
          caiFuTernaryFirstDet table (weight r) = 0) := by
  have hbranch (index : Fin 3) :
      caiFuTernaryFirstDet table (weight index) = 0 ∨
        CaiFuTernaryFirstD P table (weight index) ∨
        CaiFuTernaryFirstE P table (weight index) :=
    caiFuTernaryFirstContraction_productCases
      P table (weight index) (hfirst index)
  have hchoice (index : Fin 3) :
      ∃ tag : Fin 3,
        (tag = 0 → CaiFuTernaryFirstD P table (weight index)) ∧
        (tag = 1 → CaiFuTernaryFirstE P table (weight index)) ∧
        (tag = 2 → caiFuTernaryFirstDet table (weight index) = 0) := by
    rcases hbranch index with hdet | hD | hE
    · refine ⟨2, ?_⟩
      simp [hdet]
    · refine ⟨0, ?_⟩
      simp [hD]
    · refine ⟨1, ?_⟩
      simp [hE]
  let colour : Fin 3 → Fin 3 :=
    fun index => Classical.choose (hchoice index)
  have hcolour (index : Fin 3) :
      (colour index = 0 →
        CaiFuTernaryFirstD P table (weight index)) ∧
      (colour index = 1 →
        CaiFuTernaryFirstE P table (weight index)) ∧
      (colour index = 2 →
        caiFuTernaryFirstDet table (weight index) = 0) :=
    Classical.choose_spec (hchoice index)
  rcases caiFuThreeThreeColour_cases colour with
    ⟨i, j, hij, hi, hj⟩ |
      ⟨i, j, hij, hi, hj⟩ | hall |
      ⟨d, e, hde, hd, he, hrest⟩ |
      ⟨d, hd, hrest⟩ |
      ⟨e, he, hrest⟩
  · have hweights : weight i ≠ weight j :=
      fun h => hij (hinjective h)
    exact False.elim (hnot
      (caiFuTernaryFirstD_twoWeights_productType
        P table (weight i) (weight j) hweights
        ((hcolour i).1 hi) ((hcolour j).1 hj)
        (hmiddle i) (hmiddle j)))
  · have hweights : weight i ≠ weight j :=
      fun h => hij (hinjective h)
    exact False.elim (hnot
      (caiFuTernaryFirstE_twoWeights_productType
        P table (weight i) (weight j) hweights
        ((hcolour i).2.1 hi) ((hcolour j).2.1 hj)
        (hmiddle i) (hmiddle j)))
  · have hweights01 : weight 0 ≠ weight 1 :=
      fun h => (show (0 : Fin 3) ≠ 1 by decide) (hinjective h)
    have hweights02 : weight 0 ≠ weight 2 :=
      fun h => (show (0 : Fin 3) ≠ 2 by decide) (hinjective h)
    have hweights12 : weight 1 ≠ weight 2 :=
      fun h => (show (1 : Fin 3) ≠ 2 by decide) (hinjective h)
    exact False.elim (hnot
      (caiFuTernaryFirstDet_threeWeights_productType
        P table (weight 0) (weight 1) (weight 2)
        hweights01 hweights02 hweights12
        ((hcolour 0).2.2 (hall 0))
        ((hcolour 1).2.2 (hall 1))
        ((hcolour 2).2.2 (hall 2))
        (hfirst 0) (hfirst 1)
        (hlast 0) (hlast 1)
        (hmiddle 0) (hmiddle 1)))
  · exact Or.inl ⟨d, e, hde,
      (hcolour d).1 hd,
      (hcolour e).2.1 he,
      fun r hrd hre => (hcolour r).2.2 (hrest r hrd hre)⟩
  · exact Or.inr (Or.inl ⟨d,
      (hcolour d).1 hd,
      fun r hrd => (hcolour r).2.2 (hrest r hrd)⟩)
  · exact Or.inr (Or.inr ⟨e,
      (hcolour e).2.1 he,
      fun r hre => (hcolour r).2.2 (hrest r hre)⟩)

end SymPlGH.Bridge
