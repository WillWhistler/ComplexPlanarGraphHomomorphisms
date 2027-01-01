module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The normalization of the inclusion of the host at the cell (Lemma 15.17)

Lemma 15.17 (the scale of the controlled cup).

The scale `centreKappa` of the inclusion of the host and the real chart scale give `|κ|² c_S² = k² d_B`, the scale of
`cellCutCup` (`centreKappa_cut_scale`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 580000
set_option maxRecDepth 8000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ScaleS

/-- A scalar identity for the normalization of the end cut. -/
theorem end_scale_aux (d : ℕ) (k c : ℂ) (hk : star k = k) (hc : star c = c) (hn : c ≠ 0) :
    star (((Real.sqrt (d : ℝ) : ℝ) : ℂ) * k / c) *
        (((Real.sqrt (d : ℝ) : ℝ) : ℂ) * k / c) * c ^ 2 = k ^ 2 * ((d : ℝ) : ℂ) := by
  have h : star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)) = ((Real.sqrt (d : ℝ) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [star_div₀, star_mul', h, hk, hc, ← sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn),
    mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]

/-- The normalization of the inclusion of the host at the cell: `|κ|² s² = J² dB`. -/
theorem centreKappa_cut_scale :
    star (centreKappa Y) * centreKappa Y * (ScaleS) ^ 2 =
      cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ) := by
  have hz : (zWordCode Y).a = ((Real.sqrt (Y.hostDB : ℝ) : ℝ) : ℂ) * cellJk Y.M Y.d := rfl
  have hk : star (cellJk Y.M Y.d) = cellJk Y.M Y.d := by
    unfold cellJk
    rw [star_mul']
    exact congrArg₂ (· * ·) RangeClosure.conj_k RangeClosure.conj_k
  unfold centreKappa
  rw [hz]
  exact end_scale_aux _ _ _ hk star_sY (chartScale_ne Y)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
