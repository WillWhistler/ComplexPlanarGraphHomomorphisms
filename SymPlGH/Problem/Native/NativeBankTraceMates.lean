module

public import SymPlGH.Core.Native.NativeOwnPassageTraceMate
public import SymPlGH.Core.Native.NativeOppositePassageTraceMate
public import SymPlGH.Problem.Native.NativePaidInversePairing
public import SymPlGH.Problem.Native.NativeBankPassageUnitary
public import SymPlGH.Problem.Native.NativeTraceMateRead

/-!
# The original current passages are trace mates

The inverse bank entry preserves both actual passage orders.
Each law is checked in the two selected occupied charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.NativeOwner CopyPartition SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "scale" => (Real.sqrt (Fintype.card I : ℝ) : ℂ)

abbrev atomChart (x : D.Label) : Matrix (I × I) Atom ℂ :=
  C.carriedAtomProbeChart x.selected.representative D.root

/-- The original trace identifies the entire two occupied
supports with one another under conjugation and the rail turn. -/
theorem inverse_bank_trace_chart_span
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) :
    let J := D.atomChart x
    let K := D.atomChart T.inverse
    let S := D.inverseTracePairing x T.inverse
    K.map (starRingEnd ℂ) * S = J.submatrix Prod.swap id ∧
    J.map (starRingEnd ℂ) * S.transpose = K.submatrix Prod.swap id := by
  intro J K S
  have jIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso D.root
  have kIso : Kᴴ * K = 1 :=
    C.carriedAtomProbeChart_isometry _ T.inverse.selected.iso T.inverse.selected.coiso D.root
  have units : Sᴴ * S = 1 ∧ S * Sᴴ = 1 := D.inverseTracePairing_unitary T
  have rev : D.inverseTracePairing T.inverse x = S.transpose := D.inverseTracePairing_opposite x T.inverse
  have opposite : (S.transpose)ᴴ * S.transpose = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      units.2,Matrix.transpose_one]
  refine ⟨trace_chart_span J K jIso kIso units.1,?_⟩
  have revIso : (D.inverseTracePairing T.inverse x)ᴴ * D.inverseTracePairing T.inverse x = 1 := by
    rw [rev]
    exact opposite
  rw [← rev]
  exact trace_chart_span K J kIso jIso revIso

/-- The same-shore passages already selected by the bank are
the mates for both orders of the marked trace. -/
theorem own_bank_trace_mates
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) :
    let entryA := D.placedBankEntry probe x source
    let entryM := D.placedBankEntry probe T.inverse source
    Chart.TraceMateRead (D.labelChart x).2 (D.labelChart T.inverse).2 (hostChart D.control).2
      entryA.own entryM.own (D.inverseTracePairing x T.inverse) := by
  intro entryA entryM
  let S := D.inverseTracePairing x T.inverse
  obtain ⟨left,right⟩ := D.inverse_bank_trace_chart_span T
  have leftBack : (D.atomChart T.inverse).map (starRingEnd ℂ) * (S.transpose).transpose =
      (D.atomChart x).submatrix Prod.swap id := by rw [Matrix.transpose_transpose]; exact left
  have unitsA := D.ownBankRead_unitary x
  have unitsM := D.ownBankRead_unitary T.inverse
  constructor
  · simpa only [entryA.ownRead,Matrix.conjTranspose_conjTranspose] using And.intro unitsA.2 unitsA.1
  · simpa only [entryM.ownRead,Matrix.conjTranspose_conjTranspose] using And.intro unitsM.2 unitsM.1
  · intro m a
    rw [entryA.ownRead,entryM.ownRead,Matrix.conjTranspose_conjTranspose]
    exact ownPassage_traceMate scale (D.atomChart x) (D.atomChart T.inverse) S left right m a
  · intro a m
    rw [entryA.ownRead,entryM.ownRead,Matrix.conjTranspose_conjTranspose]
    exact ownPassage_traceMate scale (D.atomChart T.inverse) (D.atomChart x) S.transpose right leftBack a m

/-- The opposite passages keep the actual two marked source
rails and give the mates for the same occupied trace. -/
theorem opposite_bank_trace_mates
    {probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed}
    {x : D.Label} {source : Source} (T : D.InverseBankVacuum probe x source) :
    let entryA := D.placedBankEntry probe x source
    let entryM := D.placedBankEntry probe T.inverse source
    Chart.TraceMateRead (D.labelChart x).2 (D.labelChart T.inverse).2 (hostChart probe).2
      entryA.opposite entryM.opposite (D.inverseTracePairing x T.inverse) := by
  intro entryA entryM
  let S := D.inverseTracePairing x T.inverse
  let U := checkerboardSourceCrossing source.matrix
  obtain ⟨left,right⟩ := D.inverse_bank_trace_chart_span T
  have leftBack : (D.atomChart T.inverse).map (starRingEnd ℂ) * (S.transpose).transpose =
      (D.atomChart x).submatrix Prod.swap id := by rw [Matrix.transpose_transpose]; exact left
  have unitsA := D.oppositeBankRead_unitary probe source x
  have unitsM := D.oppositeBankRead_unitary probe source T.inverse
  have herm := checkerboardSourceCrossing_block_hermitian source.matrix
  constructor
  · simpa only [entryA.oppositeRead,Matrix.conjTranspose_conjTranspose] using And.intro unitsA.2 unitsA.1
  · simpa only [entryM.oppositeRead,Matrix.conjTranspose_conjTranspose] using And.intro unitsM.2 unitsM.1
  · intro m a
    rw [entryA.oppositeRead,entryM.oppositeRead,Matrix.conjTranspose_conjTranspose]
    exact oppositePassage_traceMate (D.atomChart x) (D.atomChart T.inverse) S U herm left right m a
  · intro a m
    rw [entryA.oppositeRead,entryM.oppositeRead,Matrix.conjTranspose_conjTranspose]
    exact oppositePassage_traceMate (D.atomChart T.inverse) (D.atomChart x) S.transpose U herm right leftBack a m

end SymPlGH.TwoSorted.NativeBankShoreData
