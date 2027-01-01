module

public import SymPlGH.Evaluation.Odd.Codes.PointOpening
public import SymPlGH.Evaluation.Odd.Codes.IndependentTwoSlot
public import SymPlGH.Evaluation.Odd.Codes.CutFamily
public import SymPlGH.Evaluation.Odd.Codes.CutModel
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Evaluation.Odd.Record.ExtendedCodes
public import SymPlGH.Evaluation.Odd.Structure.BlockCommute

/-!
# The bimodules over one slot of each outer code at a support pair (Section 15)

Section 15 (the model `A := O_L ⊗ O_R` with one slot of each sort; one old slot pair `A`, `e := z_(i,j)`,
`S := eF_A(V)`), Lemma 15.16, Theorem 15.11 (the mixed passage of `O_L` and `O_R` is the literal exchange; the
reference `K_L ⊗ K_R` with the point projections `z_c = z^L_l z^R_r`).

At the outer codes of a support pair (`ChargedSupportInputs.outer`), the algebra `A` of one slot of each sort is
the COPY algebra on the pairs of outer points (`oneSlotPt`), numbered by `oneSlotEquiv`. A carrier of the outer
codes is passed by `A` through the cable of the two passages (`pairPassage`); the blocks of the two passages
commute, the mixed passage being the literal exchange, so the cable is a magic array (`pairPassage_magic`), and
so is its reading on the numbered points (`oneSlotPassage`, `oneSlotPassage_magic`).

* `oneSlotLetter b`: the opening of the right carrier `V m` (`b = (false, m)`) or the left carrier `W m`
  (`b = (true, m)`) over `A`, an object of the bimodules over `A` read by blocks at the points of `A`
  (`Codes.pointReading`);
* `oneSlotLetter_reaches`: a letter reaches every point from the cut at the point `(i, j)` when its passage
  blocks of `A` from `(i, j)` are nonzero (Section 15);
* `oneSlotFamily`: the symmetric neutral family at the one-slot model from neutral members, their passages through
  the opened letters and crossings intertwining them, with the square of the symmetry read at every point: every
  point of `A` is the cut `z_c` of its own position pair (Section 15) and the constructions hold simultaneously for
  all positions (Lemma 15.16), so the cut is the set of all points and no reaching letter is needed;
* `oneSlot_liftedCuts`: the lifted cuts at the one-slot model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Frames.CodeFamily

section Reindex

variable {Y U U' : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']

end Reindex

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- The points of the algebra of one slot of each outer code: pairs of points of `O_L` and `O_R`. -/
abbrev oneSlotPt : Type := S.outer.X false × S.outer.X true

/-- The number of points of the one-slot algebra. -/
abbrev oneSlotCard : ℕ := Fintype.card (oneSlotPt S)

/-- The numbering of the points of the one-slot algebra. -/
def oneSlotEquiv : oneSlotPt S ≃ Fin (oneSlotCard S) := Fintype.equivFin _

variable {S} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the one-slot algebra through a carrier of the outer codes**: the cable of the passages of
`O_L` and of `O_R`. -/
abbrev pairPassage (Pc : S.outer.Carrier Y) : Matrix (Y × oneSlotPt S) (oneSlotPt S × Y) ℂ :=
  successiveCablePassage (Pc.pass false) (Pc.pass true)

/-- The blocks of the passages of the two outer codes through a carrier commute (Theorem 15.11: the mixed passage
of `O_L` and `O_R` is the literal exchange). -/
theorem outer_blocks_commute (Pc : S.outer.Carrier Y) :
    ∀ a c b d, passageBlock (Pc.pass false) a c * passageBlock (Pc.pass true) b d =
      passageBlock (Pc.pass true) b d * passageBlock (Pc.pass false) a c :=
  ProbeHalfBraid.blocks_commute_of_literal (Pc.braid false true)

/-- **The cable passage of the one-slot algebra is a magic array.** -/
theorem pairPassage_magic (Pc : S.outer.Carrier Y) : CheckerboardBlockProjections (pairPassage Pc) :=
  pairPass_magic (Pc.magic false) (Pc.magic true) (outer_blocks_commute Pc)

variable (S)

end SymPlGH.Evaluation.Odd.Record
