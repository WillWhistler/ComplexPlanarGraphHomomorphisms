module

public import SymPlGH.Paper.Section15CentreBridgeInputs
public import SymPlGH.Paper.Section15CentreRefinement

/-!
# The opened letters of the word bridge, and the realizability of the readers

At a corner `K` of the numbered centre-refined reference, the opened strand letters, read as opened
carriers (`FineCut.CentreCorner.bridgeLetters`), are the letters of the word bridge along the chain
of the fine reference into the centre-refined reference.

`FineCut.CentreCorner.ReadersRealizable K` states that the slot projections of the two fine strands
(the compressions of the opened readers `Θ_i = Σ_x R(h_(i,x)) ⊗ ρ_x`) are realizable along the chain:
by the definition of `extNat`, the realization of the reading of each, cut by the corner `V'`,
commutes with the opened right actions of the centre-refined reference through the numbered strand
passages,
`realize(Θ̂) (V'V'ᴴ ⊗ 1) openedRight(t) = openedRight(t) (realize(Θ̂) (V'V'ᴴ ⊗ 1))` for all `t`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- **The letters of the word bridge**: the opened strand letters at the corner, read as opened carriers. -/
abbrev bridgeLetters : Bool → OpenedCarrierData (FineCut.centreWire c).centreChain.laws
    (FineCut.centreWire c).centreChain.std K.hV K.hp :=
  fun p => (K.letters p).toCarrier

/-- **The slot projections of the fine strands are realizable along the chain** into the centre-refined
reference, at the corner `K`. -/
def ReadersRealizable : Prop :=
  (∀ a, extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass
      (c.strands.KR.proj a)) ∧
    ∀ a, extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass
      (c.strands.KL.proj a)

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
