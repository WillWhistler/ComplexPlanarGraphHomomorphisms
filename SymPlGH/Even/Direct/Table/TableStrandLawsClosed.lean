module

public import SymPlGH.Even.Direct.Table.TableStrandLaws
public import SymPlGH.Even.Direct.BankLetterBlocks

/-!
# The strand laws of the letter transports of the replay table, closed

Lemma 14.13.
The own and opposite blocks of the bank letters (`EvenTableLetters.bankOwnBlockL`, `bankOwnBlockR`,
`bankOppositeBlockL`, `bankOppositeBlockR`) discharge the four block hypotheses of
`EvenTableLetters.strandLaws`: the letter transports of the table are natural for both strands, the blocks of
the currents at the source one are the table blocks, and the transports keep the old letters and each bank.

* `EvenTableLetters.ownBankBlocks`, `EvenTableLetters.oppositeBankBlocks`, `EvenTableLetters.strandLaws_closed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- **The own blocks of the bank letters** (Lemma 14.13). -/
theorem ownBankBlocks (s : Bool) : E.OwnBankBlocks s := by
  cases s
  · exact E.ownBankBlocks_of false E.bankOwnBlockL
  · exact E.ownBankBlocks_of true E.bankOwnBlockR

/-- **The opposite blocks of the bank letters** (Lemma 14.13). -/
theorem oppositeBankBlocks (s : Bool) : E.OppositeBankBlocks s := by
  cases s
  · exact E.oppositeBankBlocks_false_of E.bankOppositeBlockL
  · exact E.oppositeBankBlocks_true_of E.bankOppositeBlockR

/-- **The strand laws of the letter transports of the table** (for Lemma 14.13). -/
theorem strandLaws_closed :
    (∀ s, TransportLabel.StepNatural E.dim E.letterTr E.letterBeta q (E.pass s) (E.strandBlocks s) E.letterPath
      {x | x ∈ E.oldLetters}) ∧
    (∀ s, ∀ M ∈ E.oldLetters, ∀ j i a' a, E.strandBlocks s 1 M j i a' a = E.pass s (M, false) j i a' a) ∧
    (∀ y M, M ∈ E.oldLetters → E.letterTr y M ∈ E.oldLetters) ∧
    (∀ s y M, M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s →
      E.letterTr y M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :=
  E.strandLaws (E.ownBankBlocks false) (E.ownBankBlocks true) (E.oppositeBankBlocks false)
    (E.oppositeBankBlocks true)

end EvenTableLetters

end SymPlGH.Record.Direct
