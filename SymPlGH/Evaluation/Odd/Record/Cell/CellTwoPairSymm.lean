module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadings

/-!
# The symmetry of the crossing of a host with its slot conjugate (Lemma 15.17)

Lemma 15.17 (the relative crossing between the transports at two independent slot
pairs is an actual ordinary crossing whose square with the reverse is the identity), Section 15 (the
slot arrows act on the maps by conjugation with `α_g`).

For a word `U` of the cell with a projection `e` and a crossing `x` of `U` with itself, the crossing of `U` at the base
with its slot conjugate by `g` is, in the regular reading, `B · x · A` with `A = e ⊗ α_g(e)` and `B = α_g(e) ⊗ e`, and
the reverse crossing is `A · α_g(x) · B`. **The two-pair symmetry** (`TwoPairSymm`) says that for every slot
permutation `g` the reverse after the crossing is the projection `A`. At `g = 1` it is the involutivity of the cut
self-crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The two-pair symmetry of a crossing** (Lemma 15.17): for every slot permutation `g`, with `A = e ⊗ α_g(e)` and
`B = α_g(e) ⊗ e` in the regular reading, the reverse crossing `A · α_g(x) · B` after the crossing `B · x · A` is `A`. -/
def TwoPairSymm {U : (onePairRead Y).𝒜} (e : U ⟶ U) (x : U ⊗ U ⟶ U ⊗ U) : Prop :=
  ∀ g : SlotPerm (S.outer.slotCount Y.O.sort),
    (cmpFM Y (e ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (U ◁ e))) * kronConj (Y.O.res.α g) (cmpFM Y x) *
        (kronConj (Y.O.res.α g) (cmpFM Y (e ▷ U)) * cmpFM Y (U ◁ e)) * cmpFM Y x *
          (cmpFM Y (e ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (U ◁ e))) =
      cmpFM Y (e ▷ U) * kronConj (Y.O.res.α g) (cmpFM Y (U ◁ e))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
