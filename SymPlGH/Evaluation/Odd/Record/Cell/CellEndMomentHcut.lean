module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJScales
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos

/-!
# The total moment of the passed centre at the cell (Lemma 15.17)

Lemma 15.17 (the vacuum scales), Lemma 15.17 (the
end cut and the Gram of the comparison code).

At the cell, with the fine cut `Y.jFineCut` and its end cut through the passage at `jEndScale = k² d_B` (the end cut
of the comparison code, `jCutLawInputsOf`), a matrix `Dm` whose entries are those of the carrier end cut under an
equivalence of coordinates has trace `d_B (n / (d_B k²)) |Y|` (`FineCut.cEndCutPass_trace_of_carrierGram`), the scale
of the vacuum is `k² = s_T s_F` (`jFineCut_k_sq`), and with `d_B = hostDB` and the unit normalization
`k_m hostDB s_T s_F = n |Y|` of the marginal the total moment of the passed centre is `hostDB k_m`
(`cellEndMoment_hcut`: the premise `hcut` of `cellsJOneColumn_of_endMoment`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The scale of the vacuum of the fine cut of the cell squares to `s_T s_F`.** -/
theorem jFineCut_k_sq : (Y.jFineCut.vacuum.k : ℂ) ^ 2 =
    (cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ) := by
  have h : Y.jFineCut.strands.KR.s * Y.jFineCut.strands.KL.s =
      cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false :=
    (congrArg₂ (· * ·) (cellVacScale_eq_strand Y.M Y.d.conjMirror Y.jFineCut true)
      (cellVacScale_eq_strand Y.M Y.d.conjMirror Y.jFineCut false)).symm
  rw [Y.jFineCut.vacuum_k_sq]
  exact_mod_cast h

/-- **The total moment of the passed centre at the cell is `hostDB k`** (the premise `hcut`), from the
moment as the trace of a matrix `Dm` of the end cut (`hmom`), `Dm` the carrier end cut in other
coordinates (`hDm`), the Gram `ρ` on the carrier cut range with `n = (d_B k²)² ρ`, `d_B = hostDB` and the unit
normalization `k hostDB s_T s_F = n |Y|` of the marginal. -/
theorem cellEndMoment_hcut {Z L : Type} [Fintype Z] [Fintype L] (A : Z → Matrix (Fin q) (Fin q) ℂ)
    (Dm : Matrix L L ℂ) (hmom : ∑ z, star (A z).trace * (A z).trace = Dm.trace)
    (e : L ≃ Y.jFineCut.cHost.Y)
    (hDm : ∀ g y, Dm g y = PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)) {ρ n k : ℂ}
    (hn : ((Y.jFineCut.vacuum.V.dB : ℂ) * (Y.jFineCut.vacuum.k : ℂ) ^ 2) ^ 2 * ρ = n)
    (hc : PassedCarrier.adj ((Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) ⊗ₘ
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫ Y.jFineCut.cPairMulRaw ≫
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫
      (Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) ⊗ₘ
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale)) ≫ Y.jFineCut.cPairMulRaw ≫
          Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale) =
        ρ • Y.jFineCut.cJCutRangeW (Y.jFineCut.cEndCutPass Y.jEndScale))
    (hdB : ((Y.hostDB : ℕ) : ℝ) = Y.jFineCut.vacuum.V.dB)
    (hk : k * ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ))) =
      n * Fintype.card Y.jFineCut.cHost.Y) :
    ∑ z, star (A z).trace * (A z).trace = (Y.hostDB : ℂ) * k := by
  have htr := (trace_eq_of_reindex e Dm _ hDm).trans (Y.jFineCut.cEndCutPass_trace_of_carrierGram hn hc)
  have hb : (Y.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Y).ne'
  have hs : (cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cellVacScale_pos Y.M Y.d true).ne')
      (Nat.cast_ne_zero.mpr (cellVacScale_pos Y.M Y.d false).ne')
  have hdB' : (Y.jFineCut.vacuum.V.dB : ℂ) = (Y.hostDB : ℂ) := by
    rw [← hdB]; push_cast; rfl
  exact endMoment_of_endCutTrace A Dm hb hs hmom htr hdB' (Y.jFineCut_k_sq) hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
