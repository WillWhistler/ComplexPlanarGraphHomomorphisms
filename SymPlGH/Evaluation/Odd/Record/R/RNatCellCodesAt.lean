module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CopiedPointCentral
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The new codes of the verification component at a cell

See Lemma 15.17.

The new codes at a cell realized in opened words with the cross laws, placed by ranges at their opened words with the
comparison codes at the comparison sorts, are the codes of the verification component at the cell
(`rnatCodes_of_opened`): their sorts are those of `RNatSort`, and the copied-point pattern is central by the mixed point
flips of the codes, with the comparison codes pin-summed sub-codes of the comparison code of the cell. Realized codes
at a cell give the codes at the cell (`exists_rnatCodes_of_cell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp

section Placement

variable (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))

/-- **The new codes of a cell realized in opened words are the codes of the verification component
at the cell** (Lemma 15.17): their sorts are those of `RNatSort`, the comparison codes at the
comparison sorts; the copied-point pattern is
central at every resolution, the reference points of the outer codes crossing every code literally (Lemma 15.16 with
Lemma 15.17); and the placement is that of the cell's own codes, with readers of one rank at the places of every frame
whose coordinates act on the pair through the legs in the range of the loop projection. -/
theorem rnatCodes_of_opened (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodesJ Lc)
    (hJc : cell.JCutCodesAtD Lc) :
    RNatCodes cell (cellPlacement cell (cellCodes cell Lc) L) where
  sorts := ⟨Equiv.refl _⟩
  central := fun _ {_} R l r => FrobNewCodes.Placement.copiedPointPattern_central_of_mix C finite cell.conj
    cell.keep cell.roots R l r (fun t => (cellCodes cell Lc t).flipL) (fun t => (cellCodes cell Lc t).flipR)
  own := ⟨Lc, L, J, rfl, hLc, HEq.rfl⟩
  jcodes := by
    obtain ⟨Dm, n, h, hs, hE, hj⟩ := hJc
    refine ⟨Dm, n, h, hs, hE, fun t j ht => ?_⟩
    have e : t = RNatSort.comp j := eq_of_heq ht
    subst e
    exact hj j

end Placement

section Cell

variable (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S)
  {R : OnePairRead S} (Kp : KPairRead R) (X : ∀ t, RealizedCode R (cellCodes cell Lc t))

end Cell

end SymPlGH.Evaluation.Odd.Record
