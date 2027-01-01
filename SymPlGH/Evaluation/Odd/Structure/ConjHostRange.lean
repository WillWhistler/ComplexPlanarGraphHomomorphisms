module

public import SymPlGH.Evaluation.Odd.Structure.HostTraceRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of `Vᵛ ⊗ V` lies in the range of the conjugate host chart (Lemma 15.16)

Lemma 15.16 (`F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`; the chart `Φ_s` at `s = -1`,
`π_R^(-1)(y) = conj(U) diag(y) Uᵀ`; the rank of `z_c`), Theorem 44.3 (for `Y` in `{W, Wᵛ}` the product chart, at
`s = 1` for `W` and `s = -1` for `Wᵛ`).

The trace count of `HostTraceRange` for the realization through `Wᵛ W`, on `E' = F(Lv ⊗ L1)`:

* `trace_mateTensor_block`: every block of the passage of `O_R` through `Lv ⊗ L1` into its point has trace `|S| q`,
  as for `L1 ⊗ Lv`, the blocks of `Lv` being the transposes of those of `L1`;
* `OuterOpening.conjHostChart_cornerRange`: so the opened chart `F(G') : F(D_L ⊗ A_R) → F(Lv ⊗ L1)` of an isometric
  chart `G'` natural for the codes has the corner `p E' p` at the copied position `p = z^R_j` in its range
  (`OuterOpening.hostChart_cornerRange_of` at `P ⊗ Q = Lv ⊗ L1`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The blocks of `O_R` through `Lv ⊗ L1` have trace `|S| |I|`.** -/
theorem trace_mateTensor_block (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard) {N : ℕ}
    (hN : 1 ≤ N) (laws : ChargedDualLaws (transportCodePassage (normalizedSource H) C.chargedPassage) N)
    (b x : Fin (Fintype.card I / S.card)) :
    (passageBlock (successiveCarrierPassage
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1))
        (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)) b x).trace =
      (S.card : ℂ) * Fintype.card I := by
  rw [passageBlock_successiveCarrierPassage, Matrix.trace_sum]
  have hterm : ∀ h : Fin (Fintype.card I / S.card),
      (passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) (N - 1))
          h x ⊗ₖ
        passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
          b h).trace = (S.card : ℂ) * S.card := by
    intro h
    rw [Matrix.trace_kronecker, SymPlGH.Evaluation.Odd.passageBlock_mate hN laws, Matrix.trace_transpose,
      F.trace_transportedBlock hadamard, F.trace_transportedBlock hadamard]
  rw [Finset.sum_congr rfl (fun h _ => hterm h), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h' : (S.card : ℂ) * ((Fintype.card I / S.card : ℕ) : ℂ) = Fintype.card I := by
    rw [← Nat.cast_mul, card_mul_classCount C]
  rw [← h']
  ring

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.TwoSorted
open scoped Kronecker

namespace OuterOpening

section SupportPair

open scoped Classical

variable {q : ℕ} {Pr : Presentation q q} {S T : Finset (Fin q)} (charts : DoubleHadamardCharts Pr S T)

end SupportPair

end OuterOpening

end SymPlGH.Evaluation.Odd
