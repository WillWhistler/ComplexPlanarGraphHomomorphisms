module

public import SymPlGH.Paper.Section15StepsPairsOfLoops
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutLiftLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine
public import SymPlGH.Evaluation.Odd.Record.CellsJCutLawInputsOf

/-!
# Lemma 15.65 ((5a) pairs of loops) at the cells: the product `m_J` and the unit `u_J`

At a cell, `J` is the object of the pairs of loops of opposite grades on the word of two letters of the opened
algebra, the range of the end cuts on the pairs of total grade zero (`RNatCell.jCutFrob` at the inputs
`RNatCell.jCutLawInputsOf`), and `v` is the product of pairs `(x₁ ⊗ y₁)(x₂ ⊗ y₂) = x₂x₁ ⊗ y₁y₂`, the letter `x₂`
carried in front of the pair `x₁ ⊗ y₁` by the passage (`RNatCell.jCutMul₀`, the product (2) between the ranges).

* `jScale_eq_pairs`: the scale of the product is `g_L⁻¹ |Γ₀|^(-1/2) = |Γ| b |Γ₀|^(-1/2)`, with `b` the residual
  dimension and `|Γ| = s_R s_L` the number of grades.
* `pairsOfLoops_product_at_cells`: **Lemma 15.65, last clause**: all the groups `Γ_i` are one group `Γ₀` of order
  `n`; `J` carries the product `m_J = |Γ| b |Γ₀|^(-1/2) v` with `m_J m_J^* = 1` and the unit
  `u_J = |Γ₀|^(1/2) 1 ⊗ 1 / (|Γ| b)`, a special dagger Frobenius algebra on the range of the end cuts
  (associative, unital, Frobenius).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final
open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- The square of the scale of the vacuum actions at the cell is the product of the two vacuum scales. -/
theorem cellJk_sq_scales :
    cellJk Yc.M Yc.d ^ 2 = (cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ) := by
  have hR : (0 : ℝ) ≤ (cellVacScale Yc.M Yc.d true : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (cellVacScale Yc.M Yc.d false : ℝ) := Nat.cast_nonneg _
  rw [cellJk, RangeClosure.k, RangeClosure.k, Real.sqrt_inv, Real.sqrt_inv, inv_inv, inv_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hL]
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
/-- **The scale of the product of pairs is `g_L⁻¹ |Γ₀|^(-1/2)`**: `n^(-1/2) d_B k² = |Γ| b n^(-1/2)` with
`b` the residual dimension (the block dimension of the vacuum of the fine cut) and `|Γ| = s_R s_L`. -/
theorem jScale_eq_pairs (n : ℕ) :
    Yc.jScale n = (((Yc.jFineCut.vacuum.V.dB *
        (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ) : ℝ) : ℂ)) *
      (((Real.sqrt n : ℝ) : ℂ))⁻¹ := by
  have hdB := Yc.hostDB_eq_fineCut Yc.jFineCut Yc.cellPadUnit_nonempty
  have hs := Yc.scales_fineCut Yc.jFineCut
  have hc : (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ) =
      ((cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false : ℕ) : ℝ) := by
    rw [← hs]
    exact_mod_cast Yc.jFineCut.strands.card_grades
  have h1 : Yc.jScale n = (((Real.sqrt n : ℝ) : ℂ))⁻¹ * ((((Yc.hostDB : ℕ) : ℝ) : ℂ) * cellJk Yc.M Yc.d ^ 2) := rfl
  rw [h1, cellJk_sq_scales]
  have e := congrArg (fun x : ℝ => (x : ℂ)) hdB
  rw [e]
  rw [hc]
  push_cast
  ring

/-- The inverse scale of the product of pairs: `|Γ₀|^(1/2) g_L = |Γ₀|^(1/2) / (|Γ| b)`. -/
theorem jScale_inv_eq_pairs (n : ℕ) :
    (Yc.jScale n)⁻¹ = (((Real.sqrt n : ℝ) : ℂ)) * (((Yc.jFineCut.vacuum.V.dB *
        (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [jScale_eq_pairs]
  generalize (Yc.jFineCut.vacuum.V.dB * (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ)) = x
  rw [mul_inv, inv_inv, Complex.ofReal_inv, mul_comm]

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.65 ((5a) pairs of loops) at the cells, the product and the unit**: the groups `Γ_i` of the grades with
a nonzero loop at the summand `i` are one group `Γ₀`, of order `n` (the number of the comparison code); the object
`J` of the pairs of loops carries the product `m_J = g_L⁻¹ |Γ₀|^(-1/2) v = |Γ| b |Γ₀|^(-1/2) v`, `v` the product of
pairs (`RNatCell.jCutMul₀_hom`: the passage of the first pair through the first letter of the second followed by the
two products of the opened algebra, between the ranges), with `m_J m_J^* = 1`, and the unit
`u_J = |Γ₀|^(1/2) 1 ⊗ 1 / (|Γ| b)` (`RNatCell.jCutUnit₀_hom`: `1 ⊗ 1 = ι ⊗ ι`), for which `J` is associative and unital
and satisfies the Frobenius identity, all on the range of the end cuts. -/
theorem pairsOfLoops_product_at_cells :
    (∀ a b, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b) ∧
    (∀ a, (Yc.jCutLawInputsOf.n : ℂ) = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut))
        ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
          ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
          (FineCut.summandBalanced Yc.jFineCut)).loopAlg a g ≠ ⊥).card : ℂ)) ∧
    (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).mul =
      ((((Yc.jFineCut.vacuum.V.dB *
        (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ) : ℝ) : ℂ)) *
        (((Real.sqrt Yc.jCutLawInputsOf.n : ℝ) : ℂ))⁻¹) •
        (Yc.jCutMul₀ Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).hom ∧
    type_of% (Yc.jCutMul₀_hom Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws) ∧
    (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).unit =
      ((((Real.sqrt Yc.jCutLawInputsOf.n : ℝ) : ℂ)) *
        (((Yc.jFineCut.vacuum.V.dB *
          (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ))⁻¹ : ℝ) : ℂ)) •
        (Yc.jCutUnit₀ Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).hom ∧
    type_of% (Yc.jCutUnit₀_hom Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws) ∧
    type_of% (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).special ∧
    type_of% (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).mul_assoc ∧
    type_of% (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).unit_mul ∧
    type_of% (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).mul_unit ∧
    type_of% (Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws).frobenius := by
  have hn : (0 : ℝ) < Yc.jCutLawInputsOf.n := Nat.cast_pos.mpr Yc.jCutLawInputsOf.laws.n_pos
  have hsq : ((Real.sqrt Yc.jCutLawInputsOf.n : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  let JF := Yc.jCutFrob Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws
  have hw := (loops_frameLaw Yc.jFineCut).1
  have hwC : (((Yc.jFineCut.vacuum.V.dB *
      (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hw.ne'
  refine ⟨fun a b => (RNatCell.centreCut_gradesWithLoop_group Yc a b).1,
    fun a => (RNatCell.centreCut_gradesWithLoop_group Yc a a).2.1, ?_,
    Yc.jCutMul₀_hom Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws, ?_,
    Yc.jCutUnit₀_hom Yc.jCutLawInputsOf.Dm Yc.jCutLawInputsOf.n Yc.jCutLawInputsOf.laws, JF.special, JF.mul_assoc,
    JF.unit_mul, JF.mul_unit, JF.frobenius⟩
  · rw [Yc.jCutFrob_mul_eq, jScale_eq_pairs]
  · rw [Yc.jCutFrob_unit_eq, jScale_inv_eq_pairs]

end SymPlGH.Paper.Section15Steps
