module

public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts
public import SymPlGH.Paper.Section14RecordPlusDatumPlus
public import SymPlGH.Even.Direct.CupDiagDatum

/-!
# The laws of the lifted letters of `D⁺` used by Lemma 14.47 (Section 14.10)

At the datum of the expansion `D⁺` (`plusDataAt`), with its typed names `plusTDatum` and their lifted letters
`routeLiftedU` over the untyped datum, the three laws that the comparisons of names along the chains of letters read
hold (Lemma 14.45, 'Lifts and names'):

* `plusLifts_mate`: the lift of a dual letter undoes the lift of the letter;
* `plusLifts_dual`: the typed letter of a dual letter, at the lift after the letter, is the dual of the typed letter;
* `plusTDatum_sort_dual`: a typed letter has the sort of its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Even.Record

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- **The lift of a dual letter undoes the lift of the letter.** -/
theorem plusLifts_mate (x : Letter) :
    (𝐓𝐋𝐔).σ ((plusDataAt X R ex).X.letterOf (dualLetter x)) * (𝐓𝐋𝐔).σ ((plusDataAt X R ex).X.letterOf x) = 1 := by
  show (𝐓𝐋𝐔).σ (plusLo X R ex (dualLetter x)) * (𝐓𝐋𝐔).σ (plusLo X R ex x) = 1
  rw [plusWord_hmate X R ex x, inv_mul_cancel]

/-- **The typed letter of a dual letter at the lift after the letter is the dual of the typed letter.** -/
theorem plusLifts_dual (l : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter) :
    (𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ ((plusDataAt X R ex).X.letterOf x) * l) ((plusDataAt X R ex).X.letterOf (dualLetter x)) =
      (plusTDatum X R ex).dual ((𝐓𝐋𝐔).lo l ((plusDataAt X R ex).X.letterOf x)) := by
  show (𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ (plusLo X R ex x) * l) (plusLo X R ex (dualLetter x)) =
    (plusTDatum X R ex).dual ((𝐓𝐋𝐔).lo l (plusLo X R ex x))
  rw [← plusWord_hlo X R ex, plusWord_hdual X R ex, ← plusWord_hlo X R ex]
  exact (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K) _

/-- **A typed letter has the sort of its dual.** -/
theorem plusTDatum_sort_dual (b : Fin (plusTDatum X R ex).letters) :
    (plusTDatum X R ex).letterSort ((plusTDatum X R ex).dual b) = (plusTDatum X R ex).letterSort b :=
  ((plusTD X R ex).letterSort_dual b).symm

end SymPlGH.Paper.Section14Record
