module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCellsSplit

/-!
# The bit parts of the cups at the sector of the letter leg

The cup of `A` is the coproduct of a unit, and on the corners of `A` the sign
$(-1)^{\sigma c}$ of the corner twist (Lemmas 17.26 and 17.27).

At the sector `g` of its letter leg, the bit part of the cup of a letter is the equal-bit table with the sign
`(-1)^{g c}` of the bit (`qCupBitε`). It has the local form of the cup cell at the sectors of its legs whose letter
leg carries `g` (`qLocalForm_qCupBitε`); at the sector `0` it is the equal-bit table (`qCupBitε_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) [NeZero T.letters]
  {μ : Fin T.letters → ℕ} (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if μ x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (μ x)) (k : Fin (nb x)), bx x t k = fin2 t.val) (hμ : ∀ x, μ x = 1 ∨ μ x = 2)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)

/-- **The bit part of the cup of a letter at the sector `g` of its letter leg**: equal bits, with the sign
`(-1)^{g c}` of the bit. -/
def qCupBitε (x : CompiledLetter N) (g : Fin 2) :
    Matrix (WordIdx μ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx μ ([] : List (Fin T.letters))) K :=
  fun y _ => if y.1.val = y.2.1.val then (if g = 1 ∧ y.2.1.val = 1 then -1 else 1) else 0

/-- The lift of `-1` is `-1`. -/
theorem liftK_neg_one_field : liftK κ (-1) = -1 := by
  apply κ.injective
  rw [liftK_spec ⟨-1, by rw [map_neg, map_one]⟩, map_neg, map_one]

variable [DecidablePred (QIsX ρ)]

include hnb hbxv hμ hκι in
/-- **The bit part of the cup of a letter at the sector of its letter leg has the local form of the cup cell** at
the sectors of its legs. -/
theorem qLocalForm_qCupBitε (x : CompiledLetter N) (ε : SecW ρ [ρ.letter (CompiledLetter.dualL x), ρ.letter x] []) :
    QLocalForm nb bx ι
      (fun _ => qCupBitε ρ (μ := μ) (K := K) x (secOut ρ [ρ.letter (CompiledLetter.dualL x), ρ.letter x] [] ε 1))
      (phaseLocal nb [ρ.letter (CompiledLetter.dualL x), ρ.letter x] []
        (fun p => 2 * f4 (epsLin ρ false _ _ ε p)) 0 (fun _ => 0) 0 0) := by
  have h := phaseBt_localForm nb bx hnb hbxv hμ κ ι hκι
    (wo := [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (wi := [])
    (fun p => 2 * f4 (epsLin ρ false _ _ ε p)) 0 (fun _ => 0) 0 0
  intro τ o i
  rw [← h τ o i]
  obtain ⟨y1, y2, ⟨⟩⟩ := o
  have h1 : y1.val < 2 := by have := y1.isLt; have := hμ (ρ.letter (CompiledLetter.dualL x)); omega
  have h2 : y2.val < 2 := by have := y2.isLt; have := hμ (ρ.letter x); omega
  have hs : bitSum (μ := μ) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] [] ((y1, y2, ()), i) =
      fin2 y1.val + fin2 y2.val := by
    simp [bitSum, pairBits, bitAt, Fin.sum_univ_two]
  have hl : linDot [ρ.letter (CompiledLetter.dualL x), ρ.letter x] [] (fun p => 2 * f4 (epsLin ρ false _ _ ε p))
      ((y1, y2, ()), i) = 2 * f4 (secOut ρ _ _ ε 1) * f4 (fin2 y2.val) := by
    simp [linDot, epsLin, pairBits, bitAt, Fin.sum_univ_two]
    exact (show (2 : Fin 4) * f4 0 = 0 from rfl) ▸ zero_mul _
  simp only [qCupBitε, Matrix.of_apply, phaseBt, hs, hl, attDot, zero_mul, Finset.sum_const_zero, zero_add,
    mul_zero, add_zero]
  have hz : sgnOf 0 = 1 := rfl
  rw [hz, mul_one]
  generalize secOut ρ [ρ.letter (CompiledLetter.dualL x), ρ.letter x] [] ε 1 = g
  by_cases he : y1.val = y2.val
  · have e0 : fin2 y1.val + fin2 y2.val = 0 := by
      rw [he]
      generalize fin2 y2.val = c
      revert c; decide
    simp only [he, e0, ↓reduceIte]
    interval_cases hv : y2.val <;> fin_cases g
    all_goals simp [fin2, f4, iPow, liftK_one_field, liftK_neg_one_field]
  · have e1 : fin2 y1.val + fin2 y2.val ≠ 0 := by
      interval_cases hv1 : y1.val <;> interval_cases hv2 : y2.val <;> simp_all <;> decide
    simp only [he, e1, ↓reduceIte, liftK_zero]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
