module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsCups

/-!
# The bit parts of the relaxed cups at the sector of the letter leg

The cup of `A` and the corner twists of `A` (Lemmas 17.26 and 17.27).

The bit part of the relaxed cup of a letter at the sector `g` of its letter leg (`qCupBitε` at every letter, through
`qCupBase`) has the local form of the cup cell at the sectors of its legs whose letter leg carries `g`
(`qLocalForm_qRelBtε`, the hypothesis `hcupB` at the sectors).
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
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I) [DecidablePred (QIsX ρ)]

include hnb hbxv hμ hκι in
/-- The local form of the bit part of the cup of a letter at the sector of its letter leg, at any word equal to its
words. -/
theorem qLocalForm_qCupBitε_of_eq (x : CompiledLetter N) (w : List (Fin T.letters))
    (hw : w = [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (ε : SecW ρ w []) :
    QLocalForm nb bx ι (fun _ => qCupBitε ρ (μ := μ) (K := K) x (secOut ρ w [] ε 1))
      (phaseLocal nb w [] (fun p => 2 * f4 (epsLin ρ false _ _ ε p)) 0 (fun _ => 0) 0 0) := by
  subst hw
  exact qLocalForm_qCupBitε ρ nb bx hnb hbxv hμ κ ι hκι x ε

include hnb hbxv hμ hκι in
/-- **The bit parts of the relaxed cups at the sector of the letter leg have the local forms of the cup cells at the
sectors** (the hypothesis `hcupB` at the sectors). -/
theorem qLocalForm_qRelBtε {J₀ : Type} (a' : Fin T.letters) (ε : SecW ρ [qDualLetter ρ a', a'] [])
    (p : Path J₀ ([] : List (Fin T.letters))) (q : Path J₀ [qDualLetter ρ a', a']) :
    QLocalForm nb bx ι
      (fun _ => qCupBase ρ (fun x (_ _ : J₀) => qCupBitε ρ (μ := μ) (K := K) x (secOut ρ _ _ ε 1)) a' p q)
      (cupCellε ρ nb a' ε) := by
  classical
  unfold qCupBase cupCellε
  by_cases h : ∃ x, ρ.letter x = a'
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine qLocalForm_castBlkW ι rfl (qDual_words ρ h.choose a' h.choose_spec) (fun _ _ => ?_) p q
    exact qLocalForm_qCupBitε_of_eq ρ nb bx hnb hbxv hμ κ ι hκι h.choose _
      (qDual_words ρ h.choose a' h.choose_spec).symm ε
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    exact qLocalForm_zero nb bx ι _

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
