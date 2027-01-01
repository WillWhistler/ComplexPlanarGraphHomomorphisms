module

public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.InsertPassMove

@[expose] public section

attribute [local simp] Function.swap

/-!
# A state inserted in a gap keeps the block densities, the component moved by its label

Theorem 15.20 (the density of a tree state is the product of the block
densities of its vertices), Lemma 13.27 (the slot line of the inserted state moves
the free coefficient by the slot twist and the readers before the gap by its label), Lemmas 15.17 and 15.24.

The block density statement is read at one component through four data: the diagrams `D U` of the
states on the words of pieces, their fibre images `Ω U`, the component `z` and the projections
`P U` onto the words of pieces (`DensityAtWith`); at the data of the verification data it is
`DensityAt` (`densityAt_iff_with`). An inserted state with label `g` relates the statement for the
tree state before the insertion at the data `(D g, Ω g, z g, P g)`, with `α_g (z g) = z'`, to the
statement after it at `(D', Ω', z', P')` (`insertStep_with`). Its inputs:

* `InsertIdentityWith`: the insertion identity of Lemma 13.27 between the two components, the slot
  line read as the identity reindexing (`idW`): physical half and fibre half;
* `StateBlocksWith`: the block states of the coupons at the component after the insertion
  (Section 15);
* `TwistTableExact`: the block table across twists;
* the projections at the two components as cuts times selecting readers (`IsPieceProjAt`),
  self-adjoint.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix)
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (K : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.output k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
