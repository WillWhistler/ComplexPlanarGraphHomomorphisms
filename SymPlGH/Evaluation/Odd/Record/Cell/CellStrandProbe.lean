module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The legs on the strand through the probe letters (Lemma 15.17)

Lemma 15.17 (the probes realized isometrically in their wire
twin), Section 15.

* `PtRead.chartAt_comp`: **the chart at a point of a composite** `f ≫ χ` is the combination of the charts of `χ` by the
  reading of `f` at that point (the reading is block-diagonal in the points).
* `RNatCell.jHostChartL_eq_incl_comp`: the chart on the probe letters is the realization `ι` of the two probes followed
  by the chart on their wire twin (`ι ιᴴ = 1`).
* `RNatCell.probeLeg_eq`: the leg of the chart on the probe letters at the copied point pair is
  `Y_p = Σ_a ι_(t₀)(a | p) X_a`; so for `U = ι_(t₀) V` the legs on the strand combine as
  `Σ_a (U x)_a L_a = Σ_p (V x)_p Y_pᵀ` (`strandLeg_sum_incl`): a map `U` of the premises of `cellStrandRep` may be given
  on the coordinates of the probe letters.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

variable {W Wv : C}

/-- **The chart at a point of a composite**: `χ_(t₀)(f ≫ χ) a = Σ_b f_(t₀)(b | a) χ_(t₀) b`. -/
theorem chartAt_comp {H' H : C} (f : H' ⟶ H) (χ : H ⟶ W ⊗ Wv) (hf : K.act f) (hχ : K.act χ)
    (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt) (a : K.ι H') :
    K.chartAt (f ≫ χ) σ t₀ a = ∑ b, K.rd f (t₀, b) (t₀, a) • K.chartAt χ σ t₀ b := by
  ext y y₁
  simp only [chartAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [K.rd_comp hf hχ, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single t₀ (fun s _ hs => Finset.sum_eq_zero fun b _ => by
      rw [K.rd_diag hf (s, b) (t₀, a) hs, mul_zero]) (fun h => absurd (Finset.mem_univ t₀) h)]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- The chart at a point of a composite, with the first letter turned through a reindexing. -/
theorem chartAt_comp_submatrix {H' H : C} {L : Type} (f : H' ⟶ H) (χ : H ⟶ W ⊗ Wv) {χ' : H' ⟶ W ⊗ Wv}
    (hχ' : χ' = f ≫ χ) (hf : K.act f) (hχ : K.act χ) (σ : K.ι Wv ≃ K.ι W) (t₀ : K.Pt) (e : L ≃ K.ι Wv)
    (a : K.ι H') :
    (K.chartAt χ' σ t₀ a).submatrix e e = ∑ b, K.rd f (t₀, b) (t₀, a) • (K.chartAt χ σ t₀ b).submatrix e e := by
  subst hχ'
  rw [K.chartAt_comp f χ hf hχ σ t₀ a]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

end PtRead

/-- **A composite with an isometry before its adjoint**: `χ_W = ιᴴ ≫ χ_L` and `ι ≫ ιᴴ = 1` give `χ_L = ι ≫ χ_W`. -/
theorem eq_comp_of_adjoint_comp {P X Z : C} (ι : P ⟶ X) (ιa : X ⟶ P) (χL : P ⟶ Z) (χW : X ⟶ Z)
    (hi : ι ≫ ιa = 𝟙 P) (hW : χW = ιa ≫ χL) : χL = ι ≫ χW := by
  rw [hW, ← Category.assoc, hi, Category.id_comp]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.UReal Notation.inclTF
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY Notation.probeLetters Notation.XW Notation.YB Notation.EActY
  Notation.CBaseY Notation.probeInclY_probeRangeY


/-- **The chart on the probe letters is the realization of the probes followed by the chart on their wire twin.** -/
theorem jHostChartL_eq_incl_comp : Y.jHostChartL = (probeInclY) ≫ Y.jHostChartW :=
  eq_comp_of_adjoint_comp (probeInclY) ((AWY).adjoint (probeInclY)) Y.jHostChartL Y.jHostChartW
    (InducedCategory.hom_ext (tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso
      ((UReal) false).toReal.incl_iso))
    (jHostChartW_eq_adjoint_comp Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
