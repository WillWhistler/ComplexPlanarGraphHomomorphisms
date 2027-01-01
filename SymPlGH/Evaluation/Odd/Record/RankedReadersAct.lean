module

public import SymPlGH.Evaluation.Odd.Record.RankedCompReaders
public import SymPlGH.Evaluation.Odd.Codes.FrobReader
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints
public import SymPlGH.Evaluation.Odd.Record.PairPassLetterScalar
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel

/-!
# Ranked readers whose points act through the legs of the pair (Lemma 15.17)

Lemma 15.17 (the points of a code act on the pair from its exterior), Lemma 15.17 (the loop
projection `Λ`), Lemma 15.17 (the action of a point of the opened `J` through the two `C` legs, with one middle cut).

Ranked readers of the comparison codes (`RankedReaders`) carry no statement of how the projections of the points arise.
`RankedReadersAct` adds it: at every point of a reader there are an outer pin `p`, a field element `κ` and a vector `c`
on the coordinates of the host letters fixed by the reading `lam p` of the loop projection, with the projection of the
point the combination `∑_v c_v G(p, κ, v)` of the readings `G` of the exterior action. At a cell `lam` is the reading
of `Λ ⊗ Λ` on the two host letters and `G` the reading of the exterior action of `J` with one middle cut.
`CompReaders.toRankedOfLettersAct` builds them from the readers, the per-letter scalar passages and the action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **Ranked readers whose points act through the legs of the pair** (Lemma 15.17): ranked
readers of rank `d` with, at every point `x` of every reader, an outer pin `p`, a field element `κ` and a vector `c`
fixed by the reading `lam p` of the loop projection, the projection of `x` being `∑_v c_v G(p, κ, v)`. -/
structure RankedReadersAct {I : Type} [Fintype I] (lam : oneSlotPt S → I → I → ℂ)
    (G : oneSlotPt S → D.presentation.field.K → I → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (d : ℕ) extends RankedReaders Dt L d where
  /-- The points act on the pair from its exterior through legs in the range of the loop projection. -/
  act : ∀ j x, ∃ (p : oneSlotPt S) (κ : D.presentation.field.K) (c : I → ℂ),
    (∀ v, ∑ v', lam p v v' * c v' = c v) ∧ (reader j).proj x = ∑ v, c v • G p κ v

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (cell : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) {L : CrossLaws (cellCodes cell Lc)}

end SymPlGH.Evaluation.Odd.Record
