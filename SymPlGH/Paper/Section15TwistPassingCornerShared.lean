module

public import SymPlGH.Paper.Section15TwistPassingCorner
public import SymPlGH.Paper.Section15TwistVerShared

/-!
# The moved corner passing the readers of the moved shared data (Section 15, Theorem 15.20)

The corner passing the readers of shared data `S`, moved by a slot move `g` (`PassingCorner.twist`), is a corner
passing the readers of the moved shared data `S.slotTwist g`: same pieces, spins, parities and block spinors, the
readers twisted by `g` at the moved slots (`PassingCorner.slotTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum.WholeLifts.PassingCorner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {G : Subgroup R.Perms} {S : VerShared R laws}

/-- **The moved corner passing the readers of the moved shared data** (Theorem 15.20, the cuts `α_g e`): the corner
`α_g c` with the twisted cut readers, the twisted charts at the moved types and their laws, passing the readers of
`S.slotTwist g`. -/
def slotTwist (K : W.PassingCorner S) (hW : W.Laws) (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
    (hgs : g ∈ W.slotGroup) (hdim : ∀ t, W.dim (W.slot g t) = W.dim t)
    (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c))) (hsurj : ∀ t, ∃ t₀, W.slot g t₀ = t) :
    W.PassingCorner (S.slotTwist g) :=
  K.twist hW hS hg hgs hdim hP hsurj _ _ _ _ _ (S.slotTwist g).reader_slotOf _ _ _

variable (K : W.PassingCorner S) (hW : W.Laws) (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
  (hgs : g ∈ W.slotGroup) (hdim : ∀ t, W.dim (W.slot g t) = W.dim t)
  (hP : ∀ t c, HEq (W.pass (W.slot g t) c) (otwist laws g (W.pass t c))) (hsurj : ∀ t, ∃ t₀, W.slot g t₀ = t)

theorem slotTwist_c : (K.slotTwist hW hS hg hgs hdim hP hsurj).c = R.slotAction g *ᵥ K.c := rfl

theorem slotTwist_ty : (K.slotTwist hW hS hg hgs hdim hP hsurj).Ch.ty = W.slot g ∘ K.Ch.ty := rfl

theorem slotTwist_rd : (K.slotTwist hW hS hg hgs hdim hP hsurj).rd = twistReaders laws g K.rd := rfl

/-- **An atom below the corner moves to an atom below the moved corner.** -/
theorem prod_slotTwist_c {e : R.Reg → L.K} (he : R.prod e K.c = e) :
    R.prod (R.slotAction g *ᵥ e) (K.slotTwist hW hS hg hgs hdim hP hsurj).c = R.slotAction g *ᵥ e := by
  rw [slotTwist_c, ← R.slotAction_prod laws, he]

end RecordDatum.WholeLifts.PassingCorner

end SymPlGH.Evaluation.Odd.Record
