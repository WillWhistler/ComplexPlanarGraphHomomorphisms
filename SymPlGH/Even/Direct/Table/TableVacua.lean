module

public import SymPlGH.Even.Direct.Even.EvenTableLetters
public import SymPlGH.Even.Direct.FlaggedVacua

/-!
# The vacua of the replay table

Lemma 14.13. Every current
`M` of the bank of the shore `s` is a letter of the table (its key is a bank key). Its vacuum is an old coupon
of type `([], [(n, true)])`, `n` the letter of `M`: the compression, by the coordinates of the dual letter, of
the reflected conjugate of the placed vacuum (`exists_bankVacuumCoupon_flagged`); it is the vacuum of the
inverse current, natural for the mate blocks of the passage of the opposite strand (Lemma 14.13).

* `TableBank`: the currents of the bank of each shore; `bankKey`, `bankLetter`.
* `EvenTableLetters.exists_vacuum`: the vacuum coupon of a current, natural for the opposite strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)

/-- The currents of the bank of the shore `s` (Lemma 14.13). -/
def TableBank : Bool → Type
  | false => DL.Label
  | true => DR.Label

instance (s : Bool) : Fintype (TableBank DL DR s) := by
  cases s
  · have : Finite DL.Label := ActualCurrentBank.finite DL.finiteHost
    exact (Fintype.ofFinite DL.Label : _)
  · have : Finite DR.Label := ActualCurrentBank.finite DR.finiteHost
    exact (Fintype.ofFinite DR.Label : _)

/-- The key of a current of a bank. -/
def bankKey : (s : Bool) → TableBank DL DR s → EntranceTableKey D period phasePeriod DL DR
  | false, M => .inl (.inr (.inl M))
  | true, M => .inl (.inr (.inr M))

/-- The letter of a current of a bank. -/
def bankLetter (s : Bool) (M : TableBank DL DR s) : ℕ :=
  tableLetterIndex D DL DR (bankKey (period := period) (phasePeriod := phasePeriod) DL DR s M)

namespace EvenTableLetters

variable {DL DR} {C : D.RightEntranceCarriers DR.control period phasePeriod} (E : EvenTableLetters D DL DR C)

/-- The embedding of a key letter read through the complex embedding is its key chart. -/
theorem embed_read (k : EntranceTableKey D period phasePeriod DL DR) (a : Fin (E.letter k).dim)
    (y : Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) :
    E.K.complexEmbedding (E.embed (tableLetterIndex D DL DR k) a (List.ofFn y)) = E.J k y ((E.eX k).symm a) := by
  change E.K.complexEmbedding (sideEmbed (tableLetterIndex D DL DR) (defaultKey D DL DR C) E.Ls
    (tableLetterIndex D DL DR k) a (List.ofFn y)) = _
  rw [sideEmbed_index _ E.Ls (tableLetterIndex_injective D DL DR) k, listChart_ofFn _ _ a.isLt]
  change E.K.complexEmbedding ((E.letter k).embed ((E.eX k) ((E.eX k).symm a)) (List.ofFn y)) = _
  rw [Equiv.apply_symm_apply]
  exact E.read k a y

end EvenTableLetters

end SymPlGH.Record.Direct
