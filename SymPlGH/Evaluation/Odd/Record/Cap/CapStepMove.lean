module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepProof
public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepFacts
public import SymPlGH.Evaluation.Odd.Record.InsertStepMove

@[expose] public section

attribute [local simp] Function.swap

/-!
# A cap keeps the block densities of a cap system, the component moved by its label

Theorem 15.20 (a full noncrossing cup system on an interval is such a tree), Lemma 13.27, Lemma 15.17 (slot arrows
act by these bijections), Lemma 15.24.

The cap density statement at the data of one component (`CapDensityAtWith`; at the data of the
verification data it is `CapDensityAt`, `capDensityAt_iff_with`). The compressed density of a costate
is that of its adjoint state, the cup state; the adjoint of `(1_l ⊗ κ ⊗ 1_r) ; rest` is the insertion
of `κ^*`, twisted by `h = g⁻¹` for the label `g` of the cap, into the cup state of `rest`. So the
statement for `rest` at the data of the label `h`, read at `z h` with `α_h (z h) = z'`, gives the
statement for the cap system at `z'` (`capStep_with`): the insertion identity at the label `h`, the
block state of the cap after the insertion (`CapBlocksWith`) and the exact table of the caps across
twists (`TwistTableCapExact`). The cap block comes first in the block list; moving it to the end
changes the coordinate by a Koszul sign, constant on the support since the block spinors are
homogeneous.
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
  (Kc : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.input k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- Signs have norm `1`. -/
theorem norm_sgn (e : ZMod 2) : ‖sgn ℂ e‖ = 1 := by
  unfold sgn
  split_ifs <;> simp

end VerificationData

end SymPlGH.Evaluation.Odd.Record
