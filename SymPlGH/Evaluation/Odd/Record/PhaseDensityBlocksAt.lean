module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt
public import SymPlGH.Evaluation.Odd.Record.BlockIndexDensities

/-!
# The block densities at a member of the phase calculation

Theorem 15.20 (each block density is an actual neutral state up to a scalar),
Lemma 15.24.

At a member `C` of the phase calculation over an abstract action, the density statement of a tree state
(`PhaseComp.DensityAtBlocksAt`) and of a cap system (`PhaseComp.DensityAtBlocksCapAt`) at a block list: the blocks fit
the pieces of the word, and the compressed density at the member is the action of a multiple `c` of an actual state
in a given family `dom` (the maps of a realization), whose fibre image at the member, when `c ≠ 0`, is the graded
density of the product of the block spinors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

variable (C : PhaseComp A) in
/-- **The block density statement of a tree state at a block list, at a member** (Section 15): the blocks `bl` fit
the pieces of `U`, and the compressed density at the member is the action of a multiple `c` of an actual state of
`dom U` whose fibre image, when `c ≠ 0`, is the graded density of the product of the block spinors of `bl`. -/
def DensityAtBlocksAt (dom : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U))) {w : List (Fin R.letters)}
    (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (bl : List (Fin V.blockCount × List ℕ)) :
    Prop :=
  ∃ c : L.K, (∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ C.actual [] U, y ∈ dom U ∧ A.act U (c • y) = C.stateDensity U (ocast R rfl hU.symm (termOf R laws t ℓ)) ∧
      (c ≠ 0 → C.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U bl (wordIdxNats s))

variable (C : PhaseComp A) in
/-- **The block density statement of a cap system at a block list, at a member** (Theorem 15.20, last sentence). -/
def DensityAtBlocksCapAt (dom : ∀ U : List (Fin V.pieces), Set (R.OMap (A.nw []) (A.nw U)))
    {w : List (Fin R.letters)} (U : List (Fin V.pieces)) (hU : U.map V.base = w)
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount c) (bl : List (Fin V.blockCount × List ℕ)) :
    Prop :=
  ∃ a : L.K, (∀ kp ∈ bl, kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some) ∧
    ∃ y ∈ C.actual [] U, y ∈ dom U ∧ A.act U (a • y) = C.costateDensity U (ocast R hU.symm rfl (termOf R laws c ℓ)) ∧
      (a ≠ 0 → C.omega [] U (cplx y) = spinorDensity U fun s =>
        blockProductC V.parity V.blockCoeff U bl (wordIdxNats s))

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
