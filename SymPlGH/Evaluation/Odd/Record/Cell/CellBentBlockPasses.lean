module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the vacuum blocks of the host at the bent datum (Lemma 15.17)

Lemma 15.17 (the code passes the letters by its half-passage), Lemma 15.17 (the actions turned by
the passage), Lemma 15.16.

At the cell, at the bent datum `R_b` and the letter `d = W` of the cell, read at the dual wire letter
(`RecordDatum.wireDual`; its dual `dᵛ = Wᵛ` is the wire letter `RecordDatum.wire`):

* `RNatCell.bentPassD₀`, `RNatCell.bentPassDv₀`: the realized block passages `cellBlockPass b true` and
  `cellBlockPass b false` read at the bent datum;
* `RNatCell.bentPassD`, `RNatCell.bentPassDv`: **the passages of the block `b` of the host of a vacuum `p` of a slot
  orbit through `d` and `dᵛ`**, their slot twists by the permutation carrying the base to `p`;
* `RNatCell.obimod_bentPassD`, `RNatCell.obimod_bentPassDv`: they are opened bimodule maps of the bent datum when the
  passages of the strands are natural for the passages of the extra words.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.VacY

without_info_trees
open scoped Notation.ExtY

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.PassY

without_info_trees
open scoped Notation.Rb_3

without_info_trees
open scoped Notation.lawsb_3

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)



/-- A bimodule map of the datum with the wire is a bimodule map of the bent datum: the two data differ only in their
coupons. -/
theorem obimod_toBend {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v} (hf : (Rn).OBimod (RLaws) f) :
    (Rb).OBimod (lawsb) f :=
  RecordDatum.obimod_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon hf

/-- **The realized passage of the block `b` through the letter `d = W` (the dual wire letter of the datum), read at
the bent datum.** -/
abbrev bentPassD₀ (b : Bool) :
    (Rb).OMap ([RecordDatum.wireDual, RecordDatum.wire, RecordDatum.wireDual, RecordDatum.wire] ++
        [RecordDatum.wireDual])
      ([RecordDatum.wireDual] ++ [RecordDatum.wireDual, RecordDatum.wire, RecordDatum.wireDual, RecordDatum.wire]) :=
  cellBlockPass Y N R' X E hK hO b true

/-- **The realized passage of the block `b` through the letter `dᵛ = Wᵛ` (the wire letter of the datum), read at the
bent datum.** -/
abbrev bentPassDv₀ (b : Bool) :
    (Rb).OMap ([RecordDatum.wireDual, RecordDatum.wire, RecordDatum.wireDual, RecordDatum.wire] ++
        [RecordDatum.wire])
      ([RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire, RecordDatum.wireDual, RecordDatum.wire]) :=
  cellBlockPass Y N R' X E hK hO b false

/-- **The passage of the block `b` of the host of the vacuum `p` through `d = W`**: the slot twist of the realized
passage by the permutation carrying the base to `p` (the field `passD`, as the host passages of `p`). -/
abbrev bentPassD (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool) :=
  O.mapAt (lawsb) (bentPassD₀ Y N R' X E hK hO b) p

/-- **The passage of the block `b` of the host of the vacuum `p` through `dᵛ = Wᵛ`** (the field `passDv`). -/
abbrev bentPassDv (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool) :=
  O.mapAt (lawsb) (bentPassDv₀ Y N R' X E hK hO b) p

/-- The bent passage of a vacuum block is a bimodule map, from the naturality of the block passage. -/
theorem obimod_bentPassD₀ (b : Bool) (hN : CellNatural Y N R' X E (blockPassMap Y b true)) :
    (Rb).OBimod (lawsb) (bentPassD₀ Y N R' X E hK hO b) := by
  have a := obimod_toBend N R' X E (obimod_cellBlockPass Y N R' X E hK hO b true hN)
  exact a

/-- The bent return passage of a vacuum block is a bimodule map, from the naturality of the block passage. -/
theorem obimod_bentPassDv₀ (b : Bool) (hN : CellNatural Y N R' X E (blockPassMap Y b false)) :
    (Rb).OBimod (lawsb) (bentPassDv₀ Y N R' X E hK hO b) := by
  have a := obimod_toBend N R' X E (obimod_cellBlockPass Y N R' X E hK hO b false hN)
  exact a

/-- **The passages of the blocks of every vacuum at the bent datum are opened bimodule maps** when the passages of the
strands are natural for the passages of the extra words. -/
theorem obimod_bentPassD (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool)
    (hN : CellNatural Y N R' X E (blockPassMap Y b true)) :
    (Rb).OBimod (lawsb) (bentPassD Y N R' X E hK hO O p b) :=
  RecordDatum.obimod_otwist (lawsb) _ (obimod_bentPassD₀ Y N R' X E hK hO b hN)

/-- The bent return passage at a slot orbit is a bimodule map. -/
theorem obimod_bentPassDv (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (b : Bool)
    (hN : CellNatural Y N R' X E (blockPassMap Y b false)) :
    (Rb).OBimod (lawsb) (bentPassDv Y N R' X E hK hO O p b) :=
  RecordDatum.obimod_otwist (lawsb) _ (obimod_bentPassDv₀ Y N R' X E hK hO b hN)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
