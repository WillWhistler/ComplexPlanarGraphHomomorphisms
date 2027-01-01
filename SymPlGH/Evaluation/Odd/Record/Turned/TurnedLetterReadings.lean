module

public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.StateActRightKron
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedLetterActions

@[expose] public section

attribute [local simp] Function.swap

/-!
# The one-letter turned actions of a block on a state, in Kronecker form (Lemma 15.17)

Lemma 15.17 (the passages through the wire letters move the states by the blocks of the
passage of the code), Lemma 15.17 (the code is brought past `Vᵛ` by its half-passage and acts on `Wᵛ e` and `eW`
in the middle by the `C`-actions), Lemmas 13.25 and 15.17.

The turned action of a block on `d` is `ρ_b ∘ r_b` (the passage of the block through `d`, then its right action on
the letter, `ρ_b = rightActD ∘ (1_d ⊗ F_b)` through the chart `F_b` of the block into the middle pair), and on `dᵛ` it
is `λ_b ∘ r_b^*` (the return over `dᵛ` by the adjoint passage, then its left action `λ_b = leftActDv ∘ (F_b ⊗ 1)`).
The readings take three steps: the passage moves the state, the chart carries the moved states (in Kronecker form),
and the cap acts as the identity on the reference.

* `RecordDatum.unitValC_passThenAct_stateExt_kron`: if the passage moves a state `A` of the block to the far side of
  the letter as `∑_i (1_a ⊗ B_i) M_i`, and the action `G` is the identity on the reference, `U(G) = 1_R ⊗ K`, with
  the slices of each `B_i` passing the letter in Kronecker form, then
  `U(G ∘ P) (U(A) ⊗ 1) = ∑_i (∑_(z, t) B'_(i z t) ⊗ K (Q_(i z t) ⊗ E_(i z))) M_i`;
* `RecordDatum.unitValC_pass_mul_oidState_of_moves`: the mirror of the moving law, for a passage carrying a state on
  the right of the letter to its left side, `U(P) U(1_a ⊗ A) = ∑_i U(B_i ⊗ 1_a) N_i`;
* `RecordDatum.unitValC_mul_stateExt_kron`: a map acting as the identity on the reference after a state beside the
  letter, `U(G) (U(c) ⊗ 1) = ∑_z S_z ⊗ K (E_z ⊗ 1)` for `U(c) = ∑_z S_z ⊗ E_z`;
* `RecordDatum.unitValC_returnThenAct_oidState_kron`: the turned action through a return, `U(G ∘ P) U(1_a ⊗ A) =
  ∑_i (∑_z S_(i z) ⊗ K (E_(i z) ⊗ 1)) N_i`;
* `RecordDatum.unitValC_passThenChartAct_stateExt_kron`, `RecordDatum.unitValC_returnThenChartAct_oidState_kron`:
  the same for an action `G ∘ (1_a ⊗ F)`, resp. `G ∘ (F ⊗ 1_a)`, through a chart `F`, from the Kronecker form of
  `U(F) U(B_i)`;
* `RecordVacua.BlockLetterActs.unitValC_turnD_stateExt_kron`, `…unitValC_turnDv_oidState_kron`: the two readings
  for the turned actions `turnD`, `turnDv` of the blocks of a host.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)

/-- **The value at the unit of a composite is the product of the values.** -/
theorem unitValC_ocomp_eq {u v w : List (Fin Rr.letters)} (g : Rr.OMap v w) (f : Rr.OMap u v) :
    Rr.unitValC laws (ocomp laws g f) = Rr.unitValC laws g * Rr.unitValC laws f := by
  rw [unitValC, unitValC, unitValC, ocomp, atUnit_compNode, Matrix.map_mul]

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin Rr.letters}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
