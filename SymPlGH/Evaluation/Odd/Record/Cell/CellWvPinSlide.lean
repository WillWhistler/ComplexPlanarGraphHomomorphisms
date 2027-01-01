module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentLegs
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedHeadLaws
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedPins
public import SymPlGH.Evaluation.Odd.Codes.PinSlideRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pins of `Wᵛ` slide across the passed centre slices at the cell (Section 15)

Section 15 (the trace of the channel of the passed centre on the pin commutant),
Lemma 15.17 (the left multiplication by the relative unit of a pin is the pin projection in the
opened coordinates), Lemma 15.17 (the coordinate of the opened host word at a pin ends in the junction
block of that pin).

At the codes of the cell at the sorts, the slices of the action of the centre on the first head letter are
`A_z = Σ_w emb(w, z) A_w`, `A_w` the turned action of the centre at the coordinate `w` of its opened word. The
coordinates act through the range of the code (`centreHeadAct_sortsD_range0`) and the coordinate `(p, v)` ends in the
junction block of `p` (`centreTurnAct_out`), which is the pin `wvPin p` of `Wᵛ` at the copied pin. So the pin `D_s`,
the image of the relative unit `e_s`, moves the slices by the left multiplication `L_s = embᴴ D_s emb` by `e_s` on the
code of the centre, a Hermitian matrix: `D_s A_z = Σ_w L_s(w, z) A_w` (`wvPin_slide_centreHead`,
`wvPin_slideCoeff_herm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open ResolvedChargedData
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- The pin of `Wᵛ` at the copied pin is the junction block of `Wᵛ` at the copied pair. -/
theorem wvPin_eq_pinBlock (s : oneSlotPt S) : Y.wvPin s = cellWvPinBlock Y (cellPairPt S) s := by
  ext i j
  rfl

/-- The pins of `Wᵛ` at the copied pin are orthogonal idempotents. -/
theorem wvPin_mul_ite (s p : oneSlotPt S) : Y.wvPin s * Y.wvPin p = if s = p then Y.wvPin s else 0 := by
  by_cases h : s = p
  · subst h
    simp only [ite_true]
    exact Y.wvPin_idem s
  · simp only [h, ite_false]
    exact Y.wvPin_orth s p h

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ

/-- **The coefficient matrix of the pin slide**: the left multiplication `L_s = embᴴ D_s emb` by the relative unit of
the pin `s` on the code of the centre. -/
abbrev wvPinSlideCoeff (L : CrossLaws (DtS)) (s : oneSlotPt S) : Matrix (KZ).H (KZ).H ℂ :=
  pinCutCoeff (K := KZ) (DtS RNatSort.centre).emb s

/-- **The coefficient matrix of the pin slide is Hermitian.** -/
theorem wvPin_slideCoeff_herm (L : CrossLaws (DtS)) (s : oneSlotPt S) :
    (wvPinSlideCoeff Y hper Hg Hz comp kc Dd L s)ᴴ = wvPinSlideCoeff Y hper Hg Hz comp kc Dd L s :=
  pinCutCoeff_herm _ s

/-- **The pins of `Wᵛ` slide across the slices of the action of the centre on the first head
letter** (Section 15): `D_s A_z = Σ_w L_s(w, z) A_w` with `L_s` the Hermitian left multiplication by the
relative unit of `s` on the code of the centre. -/
theorem wvPin_slide_centreHead (L : CrossLaws (DtS)) (s : oneSlotPt S) (z : (KZ).H) :
    Y.wvPin s * openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z =
      ∑ w, wvPinSlideCoeff Y hper Hg Hz comp kc Dd L s w z •
        openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) w :=
  pin_slide_of_range (K := KZ) Y.wvPin (Y.wvPin_mul_ite) ((AH) 0)
    (fun p v => (congrArg (· * (AH) 0 (p, v)) (Y.wvPin_eq_pinBlock p)).trans
      (centreTurnAct_out Y (zWordCode Y).he (centreKappa Y) p v))
    (DtS RNatSort.centre).emb (centreHeadAct_sortsD_range0 Y hper Hg Hz comp kc Dd) s z

end RNatCell

end SymPlGH.Evaluation.Odd.Record
