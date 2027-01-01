module

public import SymPlGH.Even.Direct.Table.TableTransportActual

/-!
# The letter transports of the table are zero or actual

Lemmas 14.13 and 14.35. Through every old letter `y` the transport of an old letter `M` is zero when `M` is no bank
current (the transport fixes `M` and is zero), and a nonzero multiple of the compression of a placed gadget when `M`
is a current of either bank (`letterTransportEntry_actual`): `letterTransportEntry_zero_or_actual`, the hypothesis
`transActual` of the route catalogue.

* `letterTransportEntry_eq_zero`, `letterTransportEntry_zero_or_actual`.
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

/-- **The transport of a letter that is no bank current is zero** (Section 14). -/
theorem letterTransportEntry_eq_zero (y : Letter) (M : ℕ)
    (hL : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false)
    (hR : M ∉ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true) :
    E.letterTransportEntry y M = 0 := by
  have h0 := E.letterBeta_of_not_mem y M hL hR
  funext o i
  unfold letterTransportEntry
  split
  · rw [h0]
    rfl
  · rfl

/-- **The letter transports of the table are zero or actual** (Lemmas 14.13 and 14.35). -/
theorem letterTransportEntry_zero_or_actual (y : Letter) (hy : y.1 ∈ E.oldLetters) (M : ℕ) :
    E.letterTransportEntry y M = 0 ∨
    ∃ (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine [y, (M, false)]).get
        (wordFine E.fine [(E.letterTr y M, false), y]).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [y, (M, false)]))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.letterTr y M, false), y])))
      (c : E.K.K), c ≠ 0 ∧ ∀ o i, Valid E.dim [(E.letterTr y M, false), y] o → Valid E.dim [y, (M, false)] i →
        E.letterTransportEntry y M o i =
          c * compress E.ι E.fine E.embed [y, (M, false)] [(E.letterTr y M, false), y] G.table o i := by
  by_cases hL : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) false
  · exact Or.inr (E.letterTransportEntry_actual false y hy M hL)
  by_cases hR : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) true
  · exact Or.inr (E.letterTransportEntry_actual true y hy M hR)
  exact Or.inl (E.letterTransportEntry_eq_zero y M hL hR)

end EvenTableLetters

end SymPlGH.Record.Direct
