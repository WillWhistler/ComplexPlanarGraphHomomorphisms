module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellExchangeReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The frame readings of a square of the cell from the naturality for the whole bank (Section 15)

Lemmas 15.16 and 15.17, completed for lifts of one sort: the regular reading of the expression with
the exchanges inserted is the two-position calculation; with the exchanges erased, the one-position calculation.

For a crossing `x` of a word `U` with a word `T` in the wire, natural for every idempotent map of `T` supported over
the whole bank, and an idempotent actual map `h` of `T`, the square `(U ◁ h) ≫ x = x ≫ (h ▷ U)` has its four frame
readings (`frameReadings_of_natural`): the exchanges of the second slot pair with the cell are slot exchanges, so the
regular readings with one or two exchanges are the conjugated equations of the compressions (`Fine.exchReading_eq_zero`,
`Fine.exchReading₂_eq_zero`), which hold by `slotConj_square` and `slotConj_square₁`; the reading with both erased is
the square itself on all tuples (`cellWire_erasedReading_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.FullCY

/-- **An idempotent actual map of a word in the wire is idempotent and supported over the whole bank** in its
realization. -/
theorem realize_full_of_act {U : (onePairRead Y).𝒜} {h : U ⟶ U} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h) :
    (AlphY).realize h.hom.hom ∈ (FullCY).actual ∧
      (AlphY).realize h.hom.hom ≫ (AlphY).realize h.hom.hom = (AlphY).realize h.hom.hom := by
  refine ⟨rangeLetterAct_mono (fun hf => Fine.pairOpenedAct_le _ hf) _ _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hh), ?_⟩
  have e : h.hom.hom ≫ h.hom.hom = h.hom.hom := congrArg (fun φ : U ⟶ U => φ.hom.hom) hidem
  exact (Detectors.Alpha.Realized.realize_comp (AlphY) h.hom.hom h.hom.hom).symm.trans (congrArg (AlphY).realize e)

/-- **The frame readings of a square from the naturality for the whole bank** (for Lemma 15.17): for
a crossing `x` of a word `U` with a word `T` in the wire natural for every
idempotent map of `T` supported over the whole bank, and an idempotent actual map `h` of `T`, the square
`(U ◁ h) ≫ x = x ≫ (h ▷ U)` has its frame readings at every second slot pair. -/
theorem frameReadings_of_natural (Dp : Fine.SecondPair (F := S.outer) Y.O.sort) {U T : (onePairRead Y).𝒜}
    {h : T ⟶ T} (hh : (onePairRead Y).act h) (hidem : h ≫ h = h) {x : U ⊗ T ⟶ T ⊗ U} (hx : (onePairRead Y).act x)
    (hnat : ∀ ψ : T ⟶ T, (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
      (AlphY).realize ψ.hom.hom ≫ (AlphY).realize ψ.hom.hom = (AlphY).realize ψ.hom.hom →
        (U ◁ ψ) ≫ x = x ≫ (ψ ▷ U)) :
    FrameReadings Y Dp U h x x := by
  obtain ⟨g₀, e₀⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₀) (a := Fin.natAdd _ 0) (Dp.hP₀.trans Dp.hC₀.symm)
  obtain ⟨g₁, e₁⟩ := Fine.exists_slotExchange_eq_swapExchange (F := S.outer) (sort := Y.O.sort)
    (b := Dp.P₁) (a := Fin.natAdd _ 1) (Dp.hP₁.trans Dp.hC₁.symm)
  have rA := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y hx)
  have rB := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y ((onePairRead Y).act_whiskerLeft U hh))
  have rC := (regularMat_iff_regular Y.O.res).1 (wireFM_regular Y ((onePairRead Y).act_whiskerRight hh U))
  obtain ⟨hf, hi⟩ := realize_full_of_act Y hh hidem
  refine ⟨?_, ?_, ?_, ?_⟩
  · have sq : FrameBank.cmp (R := Y.O.res) (wireFM Y x) * kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁)
          (FrameBank.cmp (R := Y.O.res) (wireFM Y (U ◁ h)))) =
        kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (FrameBank.cmp (R := Y.O.res) (wireFM Y (h ▷ U)))) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y x) :=
      slotConj_square Y hh hidem hx g₀ g₁ hnat
    have z := Fine.exchReading₂_eq_zero rA rB rC rA g₀ g₁ sq
    rw [e₀, e₁] at z
    exact z
  · have sq : FrameBank.cmp (R := Y.O.res) (wireFM Y x) * kronConj (Y.O.res.α g₁)
          (FrameBank.cmp (R := Y.O.res) (wireFM Y (U ◁ h))) =
        kronConj (Y.O.res.α g₁) (FrameBank.cmp (R := Y.O.res) (wireFM Y (h ▷ U))) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y x) :=
      slotConj_square₁ Y hh hidem hx g₁ hnat
    have z := Fine.exchReading_eq_zero rA rB rC rA g₁ sq
    rw [e₁] at z
    exact z
  · have sq : FrameBank.cmp (R := Y.O.res) (wireFM Y x) * kronConj (Y.O.res.α g₀)
          (FrameBank.cmp (R := Y.O.res) (wireFM Y (U ◁ h))) =
        kronConj (Y.O.res.α g₀) (FrameBank.cmp (R := Y.O.res) (wireFM Y (h ▷ U))) *
          FrameBank.cmp (R := Y.O.res) (wireFM Y x) :=
      slotConj_square₁ Y hh hidem hx g₀ hnat
    have z := Fine.exchReading_eq_zero rA rB rC rA g₀ sq
    rw [e₀] at z
    exact z
  · exact cellWire_erasedReading_eq_zero Y ((onePairRead Y).act_whiskerLeft U hh) hx hx
      ((onePairRead Y).act_whiskerRight hh U) (hnat h hf hi)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
