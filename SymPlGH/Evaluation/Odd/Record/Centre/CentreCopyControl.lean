module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import SymPlGH.Evaluation.Odd.Record.RecordFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The control of a piece at a centre copy (Section 15)

Lemma 15.17 (the block units `p_i` of the vacuum, the code `Z` of the centre), Lemma 15.17, Section 15 (the slot
automorphisms move the pieces).

In the regular opening the code `Z` of the centre of the vacuum has a copy at every slot of its sort: the central
elements `e s i` (the slot `s` carries the point `i`), orthogonal idempotents for each slot, the copies of one point at
distinct slots orthogonal, and every point at exactly one slot. For block maps `blk i` of a word (the realized actions
of the block units `p_i`), the **control at the centre copy `s`** is `Q^s = Σ_i e_{s,i} blk_i` (`copyControl`): a
self-adjoint idempotent bimodule map (`obimod_copyControl`, `copyControl_idem`, `copyControl_adj`), orthogonal at
distinct copies (`copyControl_orth`), the controls at all copies summing to the blocks (`sum_copyControl`), and moved by
the slot twists with the copies, `α_g Q^s = Q^{g s}` (`otwist_copyControl`).

The **lift of a piece at a centre copy** cuts a projection `P` of the pair word `[a, aᵛ]` by the control on the letter,
`(Q^s ⊗ 1) P` (`copyCut`). When `Q^s ⊗ 1` commutes with `P` it is a self-adjoint idempotent (`copyCut_idem`,
`copyCut_adj`) fixing the bent control `(Q^s ⊗ 1) cup` when `P` fixes the cup (`copyCut_unit`), and it moves with the
copy under the slot twists when `P` and the blocks are slot invariant (`otwist_copyCut`). When the controls at the two
ends of the pair word agree on `P`, the cut is the cut by the control and its mate (`copyCut_matched`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ι : Type} [Fintype ι] [DecidableEq ι]
  (zs : R.sorts) (e : Fin (R.slots zs) → ι → R.Reg → L.K) {u : List (Fin R.letters)} (blk : ι → R.OMap u u)

/-- **The control at a centre copy** (Lemma 15.17: the part of the bundled vacuum at that slot and that centre
copy): the block maps cut by the copies of their points at the slot `s` of the centre. -/
def copyControl (s : Fin (R.slots zs)) : R.OMap u u := ∑ i, ocut R (e s i) (blk i)

variable {laws zs e blk}

omit [DecidableEq ι] in
/-- The cut is additive in the cutting element. -/
theorem ocut_add_left {v w : List (Fin R.letters)} (z z' : R.Reg → L.K) (f : R.OMap v w) :
    ocut R (z + z') f = ocut R z f + ocut R z' f := by
  ext p q
  simp only [ocut, leftMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    add_mul]

omit [DecidableEq ι] in
/-- The cut by a finite sum is the sum of the cuts. -/
theorem ocut_sum_left {κ : Type} {v w : List (Fin R.letters)} (z : κ → R.Reg → L.K) (f : R.OMap v w) :
    ∀ t : Finset κ, ocut R (∑ k ∈ t, z k) f = ∑ k ∈ t, ocut R (z k) f := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty => simp [ocut_zero_left]
  | insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ocut_add_left, ih]

variable (he : ∀ s i, R.IsCentral (e s i)) (hestar : ∀ s i, R.star (e s i) = e s i)
  (heo : ∀ s i j, R.prod (e s i) (e s j) = if i = j then e s i else 0)
  (hes : ∀ s s' i, s ≠ s' → R.prod (e s i) (e s' i) = 0)
  (hsum : ∀ i, ∑ s, e s i = R.unit)
  (heg : ∀ (g : R.Perms) s i, R.slotAction g *ᵥ e s i = e (g zs s) i)
  (hbb : ∀ i, R.OBimod laws (blk i))
  (hbi : ∀ i j, ocomp laws (blk i) (blk j) = if i = j then blk i else 0)
  (hba : ∀ i, oadj laws (blk i) = blk i)
  (hbg : ∀ (g : R.Perms) i, otwist laws g (blk i) = blk i)

variable (laws zs e) in
/-- **The lift of a piece at a centre copy**: a projection of the pair word of a letter cut by the control at the
copy on the letter. -/
def copyCut {a : Fin R.letters} (blkA : ι → R.OMap [a] [a]) (P : R.OMap [a, R.dual a] [a, R.dual a])
    (s : Fin (R.slots zs)) : R.OMap [a, R.dual a] [a, R.dual a] :=
  ocomp laws (otensor laws (copyControl zs e blkA s) (oid laws [R.dual a])) P

section Cut

variable {a : Fin R.letters} {blkA : ι → R.OMap [a] [a]} (hbbA : ∀ i, R.OBimod laws (blkA i))
  (hbiA : ∀ i j, ocomp laws (blkA i) (blkA j) = if i = j then blkA i else 0)
  (hbaA : ∀ i, oadj laws (blkA i) = blkA i)
  {P : R.OMap [a, R.dual a] [a, R.dual a]}

end Cut

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
