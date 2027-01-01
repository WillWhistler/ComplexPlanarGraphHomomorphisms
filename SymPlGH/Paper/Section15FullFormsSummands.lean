module

public import SymPlGH.Paper.Section15GradeZeroSameCentre
public import SymPlGH.Paper.Section15GradeZeroSignedCarriers
public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Paper.PrintedFirstA2S13a
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.Section15StepsPairsProduct

/-!
# Lemmas 15.63 and 15.65 in full

* `lemma_15_63_full`: **Lemma 15.63** (Step 3: the summands of the grade-zero algebra): every clause of
  `lemma_15_63_sameZ`; and for equality structures in signed coordinates (a family of codes `F`, its structures the
  copying structures of its coordinates, which need not be realisable vectors), every wire that they pass by
  unitaries that are passages for their products and units and satisfy the Yang–Baxter relation is a carrier of the
  family with these passages (`CodeFamily.carrierOfPassageLaws`), so that the coordinate rule and the adjoining of a
  numbering, Lemma 13.19, and Lemmas 13.25, 13.27 and 13.28, which hold at every carrier of a family, hold for it.
* `lemma_15_65_full`: **Lemma 15.65** ((5a) pairs of loops) at the cells: the Gram of the product of pairs, the
  groups `Γ_i` one group `Γ₀`, and the product `m_J` with `m_J m_J^* = 1` and the unit `u_J` of `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

universe u v

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.63** (Step 3: the summands of the grade-zero algebra), in full: every clause of `lemma_15_63_sameZ`
(the Gram `m m^* = 1/(s_R s_L)`, the graded-simple summands of the residual dimension, one realisable projection `Z`
whose range, the centre, is an even equality structure whose labels are the summands, and the adjoining of a
numbering at the wires passed with the printed laws); and the clause on the equality structures in signed coordinates:
for every family `F` of codes (the copying structures of its coordinates, with no realisability asked of them), every
wire `Y` passed by unitaries `c_s` with `c (m ⊗ 1) = (1 ⊗ m)(c ⊗ 1)(1 ⊗ c)`, `c (u ⊗ y) = y ⊗ u` and the Yang–Baxter
relation with the passages of the structures is a carrier of `F` whose passages are the `c_s`; and at every carrier of
every family the coordinate rule and the adjoining of a numbering hold: Lemma 13.19 (`lemma_13_19_printed`), and
Lemmas 13.25 (the renumbering tree, `lemma_13_25_printed`), 13.27 (the renumberings, `fam_renumberings`) and 13.28
(one restriction, `lemma_13_28_printed`). -/
theorem lemma_15_63_full :
    type_of% @lemma_15_63_sameZ_core.{u, v} ∧
    (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {Y : Type} [Fintype Y] [DecidableEq Y]
      (pass : ∀ s, Matrix (Y × F.X s) (F.X s × Y) ℂ)
      (iso : ∀ s, (pass s)ᴴ * pass s = 1) (coiso : ∀ s, pass s * (pass s)ᴴ = 1)
      (mul : ∀ s, MatrixPassNatural (successiveCablePassage (pass s) (pass s)) (pass s)
        (coordinateCopy (C := F.X s))ᴴ)
      (unit : ∀ s a, ∑ x, passageBlock (pass s) a x = 1)
      (braid : ∀ s t, ProbeHalfBraid (F.cross s t) (pass s) (pass t)),
      (F.carrierOfPassageLaws pass iso coiso mul unit braid).pass = pass) ∧
    type_of% @SymPlGH.Paper.PartsPrinted.lemma_13_19_printed ∧
    type_of% @SymPlGH.Paper.StepsFamilyTree.lemma_13_25_printed ∧
    type_of% @SymPlGH.Paper.StepsFamilyTree.fam_renumberings ∧
    type_of% @SymPlGH.Paper.PartsPrinted.lemma_13_28_printed :=
  ⟨@lemma_15_63_sameZ_core.{u, v}, by intros; rfl,
    @SymPlGH.Paper.PartsPrinted.lemma_13_19_printed, @SymPlGH.Paper.StepsFamilyTree.lemma_13_25_printed,
    @SymPlGH.Paper.StepsFamilyTree.fam_renumberings, @SymPlGH.Paper.PartsPrinted.lemma_13_28_printed⟩

/-- **Lemma 15.63 (Step 3: the summands of the grade-zero algebra).** The printed statement: `lemma_15_63_full`. -/
alias lemma_15_63_sameZ := lemma_15_63_full

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final
open CategoryTheory MonoidalCategory SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

attribute [local instance] StrandComponent.positionGroup

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.65 ((5a) pairs of loops)** at the cells, in full: the groups `Γ_i` of the grades with a nonzero loop at
the summand `i` are one group `Γ₀`, the stabiliser of every summand, of order the number `n` of the comparison code,
`|Γ_i ∩ Γ_j| = n` for all summands `i`, `j`, and the product `v` of pairs of loops has the Gram `g_L² n` on the part
over `i` and `j`, `g_L = 1/(|Γ| b)` (`pairsOfLoops_at_cells`); and `J` carries the product
`m_J = |Γ| b |Γ₀|^(-1/2) v` with `m_J m_J^* = 1` and the unit `u_J = |Γ₀|^(1/2) 1 ⊗ 1 / (|Γ| b)`, a special dagger
Frobenius algebra on the range of the end cuts (`pairsOfLoops_product_at_cells`). -/
theorem lemma_15_65_full :
    type_of% (pairsOfLoops_at_cells_core Yc) ∧ type_of% (pairsOfLoops_product_at_cells Yc) :=
  ⟨pairsOfLoops_at_cells_core Yc, pairsOfLoops_product_at_cells Yc⟩

/-- **Lemma 15.65 ((5a) Pairs of loops).** The printed statement: `lemma_15_65_full`. -/
alias pairsOfLoops_at_cells := lemma_15_65_full

end SymPlGH.Paper.Section15Steps
