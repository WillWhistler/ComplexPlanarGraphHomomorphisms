module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The final projection of a chart through an isometry and a coisometric partial isometry (Lemmas 15.17 and 15.16)

Lemma 15.17 (the product chart and its inverse, `P P^* = 1_F`), Lemma 15.16 (the chart of the fine
host is onto the double cut).

* `bim_chart_adj_comp`: **for `i` an isometry, `c` fixed by the action of a central projection `p` and coisometric,
  and `p` lying under the range projection of `b`, the chart `i^* b c` is coisometric**: `(i^* b c)^* (i^* b c) = 1`.
  At the cell (`jHostChart = i^* b c` with the corner inclusions, the splits and the pad chart) this is the final
  projection of the chart of the host letters, from the premise that the position lies under the splits.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The chart `i^* b c` is coisometric** when `i` is an isometry, `c` is coisometric and fixed by the action of
`p`, `p` acts self-adjointly, and `p` lies under the range projection `b^* b`. -/
theorem bim_chart_adj_comp {X A B T : BimCat F} (i : A ⟶ X) (b : A ⟶ B) (c : B ⟶ T) (p : 𝟙_ (BimCat F) ⟶ 𝟙_ _)
    (hi : i ≫ BimCat.adj i = 𝟙 A) (hcc : BimCat.adj c ≫ c = 𝟙 T) (hpc : unitLeft p B ≫ c = c)
    (hpa : BimCat.adj (unitLeft p B) = unitLeft p B)
    (hpb : unitLeft p B ≫ BimCat.adj b ≫ b = unitLeft p B) :
    BimCat.adj (BimCat.adj i ≫ b ≫ c) ≫ (BimCat.adj i ≫ b ≫ c) = 𝟙 T := by
  have hac : BimCat.adj c = BimCat.adj c ≫ unitLeft p B := by
    conv_lhs => rw [← hpc]
    rw [BimCat.adj_comp_bim', hpa]
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', BimCat.adj_adj_host]
  calc ((BimCat.adj c ≫ BimCat.adj b) ≫ i) ≫ BimCat.adj i ≫ b ≫ c
      = BimCat.adj c ≫ BimCat.adj b ≫ (i ≫ BimCat.adj i) ≫ b ≫ c := by simp only [Category.assoc]
    _ = BimCat.adj c ≫ (unitLeft p B ≫ BimCat.adj b ≫ b) ≫ c := by
        rw [hi, Category.id_comp]
        conv_lhs => rw [hac]
        simp only [Category.assoc]
    _ = 𝟙 T := by rw [hpb, hpc, hcc]

end SymPlGH.Evaluation.Odd.Record
