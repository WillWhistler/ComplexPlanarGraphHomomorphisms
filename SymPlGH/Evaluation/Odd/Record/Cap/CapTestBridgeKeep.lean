module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapGramReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap test of the local cap order read in the fibre

See Section 15.

At the member of the reading, before the `j`-th cap of a natural letter cap system after a flat tree state read on every
letter, at a nonzero state before the cap:
* the tree density at the member is nonzero, every earlier cap does not vanish at the member reached at its gap, and
  the density of the prefix of depth `j` is nonzero (`capTestsNZ_of`): the state before the cap survives at the root,
  so the trace of the density of the prefix times the density of the tree is nonzero
  (`exists_rootStart_ne_zero_iff_trace`), and the caps of a nonzero prefix do not vanish at their gap members
  (`prefixDensity_ne_zero_iff`);
* the state after the cap survives at the root with the next comp label `1` exactly when the node of the cap carries
  the labels `1`, the cap does not vanish at its gap member and the partial overlap of the tree state at its block
  indices against the caps so far, each cap read at the member reached by the labels, is nonzero
  (`capTestBridge_keep`): the trace of the two
  densities is the pairing of their fibres (`trace_act_mul_act_ne_zero_iff`), the sum of the squared moduli of the
  overlaps of the placed cap products with the tree product, which are the partial overlaps of Lemma 15.23
  (`exists_sum_placedC_ne_zero_iff`); a nonzero partial overlap has nonzero blocks, so the fresh block of the cap does
  not vanish at the member where it is keyed (`capFreshNZ_of_overlap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : V.CapKeyTableP)

omit V Kc in
/-- **A cap system has one cap for each layer.** -/
theorem length_capVertices {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (orig : List ℕ), (capVertices c ℓ orig).length = R.capCount c := by
  induction hc with
  | done => intro _ _; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig
    obtain ⟨labels, he⟩ := capVertices_cap k hk rest ℓ orig
    rw [he, List.length_cons, ih ℓ.2.2]
    rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
