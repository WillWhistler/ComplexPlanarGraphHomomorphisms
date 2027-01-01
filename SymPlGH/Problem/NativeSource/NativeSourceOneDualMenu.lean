module

public import SymPlGH.Problem.Native.NativeBankTraceMates
public import SymPlGH.Problem.Placed.PlacedCurrentBanks

/-!
# The finite paid source-one dual menu

Each row keeps the inverse in its originally selected bank, the
real cap and cup on those occupied cuts, and their two complete
physical passage laws.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.NativeOwner SymPlGH.PhysicalPassage SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.TwoSorted.NativeBankShoreData
open CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "E" => MarkedOwnerCut.Category R embed
local notation "zeroCut" => (MeasuredCut.empty (R := R) (embed := embed))
local notation "U" => (Chart.unit (R := R) (embed := embed))

/-- A dual in the selected bank with the original cut payments,
natural for each of the two physical hosts. -/
structure PaidEntryDual {Index : Type} {host : Bool → E} (entries : Index → CurrentEntry host)
    (cut : ∀ x, MeasuredCut (entries x).carrier) (x : Index) where
  inverse : Index
  pairing : ExactPairing (entries x).carrier (entries inverse).carrier
  capPay : letI := pairing
    PaidMap ((cut inverse).tensor (cut x)) zeroCut (ε_ (entries x).carrier (entries inverse).carrier)
  cupPay : letI := pairing
    PaidMap zeroCut ((cut x).tensor (cut inverse)) (η_ (entries x).carrier (entries inverse).carrier)
  capNatural : letI := pairing
    Natural (pair (entries inverse).passage (entries x).passage) (unit host)
      (ε_ (entries x).carrier (entries inverse).carrier)
  cupNatural : letI := pairing
    Natural (unit host) (pair (entries x).passage (entries inverse).passage)
      (η_ (entries x).carrier (entries inverse).carrier)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

section OneShore

variable {side oppositeSide : Bool} {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
  (source : PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed)

def orderedBankHosts : Bool → E
  | false => (hostChart D.control).1
  | true => (hostChart probe).1

def orderedBankEntry (x : D.Label) : CurrentEntry (orderedBankHosts D probe) where
  carrier := (D.labelChart x).1
  passage := fun
    | false => (D.placedBankEntry probe x source).own
    | true => (D.placedBankEntry probe x source).opposite
  vacuum := (D.placedBankEntry probe x source).vacuum

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_orderedBankDual (x : D.Label) :
    Nonempty (PaidEntryDual (orderedBankEntry D probe source) D.labelCut x) := by
  obtain ⟨T⟩ := D.exists_inverseBankVacuum probe x source
  obtain ⟨dual,capRead,cupRead,⟨capPay⟩,⟨cupPay⟩⟩ := D.exists_paidInverseExactPairing_read T
  let S := D.inverseTracePairing x T.inverse
  let A := (D.labelChart x).1
  let M := (D.labelChart T.inverse).1
  let J := (D.labelChart x).2
  let K := (D.labelChart T.inverse).2
  let : ExactPairing A M := dual
  have cap : (K.tensor J).read U (ε_ A M) = pairingRow S := capRead
  have cup : (U).read (J.tensor K) (η_ A M) = (pairingRow Sᵀ)ᴴ := by
    rw [show (U).read (J.tensor K) (η_ A M) = (D.inverseEvaluationRow T.inverse x)ᴴ from cupRead]
    change (pairingRow (D.inverseTracePairing T.inverse x))ᴴ = _
    rw [D.inverseTracePairing_opposite]
  have own := D.own_bank_trace_mates T
  have opposite := D.opposite_bank_trace_mates T
  refine ⟨{ inverse := T.inverse, pairing := dual, capPay := capPay, cupPay := cupPay
            capNatural := ?_, cupNatural := ?_ }⟩
  · intro b
    cases b
    · exact Chart.TraceMateRead.evaluation_natural own _ cap
    · exact Chart.TraceMateRead.evaluation_natural opposite _ cap
  · intro b
    cases b
    · exact Chart.TraceMateRead.coevaluation_natural own _ cup
    · exact Chart.TraceMateRead.coevaluation_natural opposite _ cup

end OneShore

variable {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (source : PlacedCheckerboardSource R false true leftColour rightColour embed)

theorem exists_rightSourceOneDual (x : DR.Label) :
    Nonempty (PaidEntryDual (placedCurrentBanks DL DR source).right DR.labelCut x) := by
  obtain ⟨r⟩ := exists_orderedBankDual DR DL.control (source.mirrorSource DL.control) x
  refine ⟨{ inverse := r.inverse, pairing := r.pairing, capPay := r.capPay, cupPay := r.cupPay
            capNatural := ?_, cupNatural := ?_ }⟩
  · intro b
    cases b
    · exact r.capNatural true
    · exact r.capNatural false
  · intro b
    cases b
    · exact r.cupNatural true
    · exact r.cupNatural false

/-- The finite original two-shore banks supply all the paid
evaluations and coevaluations on their own occupied charts. -/
structure SourceOneDualMenu where
  leftFinite : Finite DL.Label
  rightFinite : Finite DR.Label
  left : ∀ x, PaidEntryDual (placedCurrentBanks DL DR source).left DL.labelCut x
  right : ∀ x, PaidEntryDual (placedCurrentBanks DL DR source).right DR.labelCut x

/-- Select the finite genuine dual menu of the same banks that
are used to place the original source-one entrance. -/
def placedSourceOneDualMenu : SourceOneDualMenu DL DR source where
  leftFinite := ActualCurrentBank.finite DL.finiteHost
  rightFinite := ActualCurrentBank.finite DR.finiteHost
  left x := Classical.choice (exists_orderedBankDual DL DR.control source x)
  right x := Classical.choice (exists_rightSourceOneDual DL DR source x)

end SymPlGH.TwoSorted
