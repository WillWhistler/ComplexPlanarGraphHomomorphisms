module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.FineCutScales

/-!
# The scales of the comparison code at the cell in terms of the vacuum blocks (Section 15)

Lemma 15.17 (`μ := s^(1/2) m_C`), Lemma 15.17.

* `cellVacScale_eq_strand`: the size of the vacuum block of each probe at the cell is the size `s` of the vacuum
  strand of that sort of every fine cut;
* `cellJk_sq`: `k² = s_R s_L` for the scale `k = k_t k_f` of the actions of the vacuum on the host;
* `cellJk_sq_vacuum`: `k²` is the square of the scale of the product of the vacuum of every fine cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left)

/-- **The size of the vacuum block of each probe at the cell is the size of the vacuum strand of that sort of every
fine cut.** -/
theorem cellVacScale_eq_strand (c : FineCut d) (b : Bool) : cellVacScale M d b = (c.strands.strand b).s := by
  cases b <;> rfl

/-- **The scale of the actions of the vacuum on the host squares to `s_R s_L`.** -/
theorem cellJk_sq (c : FineCut d) :
    cellJk M d ^ 2 = (c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ) := by
  have hR : (0 : ℝ) ≤ ((c.strands.strand true).s : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ ((c.strands.strand false).s : ℝ) := Nat.cast_nonneg _
  rw [cellJk, cellVacScale_eq_strand M d c true, cellVacScale_eq_strand M d c false, RangeClosure.k,
    RangeClosure.k, Real.sqrt_inv, Real.sqrt_inv, inv_inv, inv_inv, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hL]
  push_cast
  rfl

/-- **The square of the scale of the actions of the vacuum on the host is the square of the scale of the product of
the vacuum of every fine cut.** -/
theorem cellJk_sq_vacuum (c : FineCut d) : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := by
  rw [cellJk_sq M d c, c.vacuum_k_sq]

end SymPlGH.Evaluation.Odd.Record
