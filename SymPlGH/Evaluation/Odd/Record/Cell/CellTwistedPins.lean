module

public import SymPlGH.Evaluation.Odd.Record.TwistedPinImages
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The twisted pins of the cell are products of orthogonal commuting place idempotents (Lemma 15.17)

Lemma 15.17.

At the cell, the last two slots of the opening carry the two shores and their codes cross literally, so for every slot
twist `g` of the fused datum with the bent wire the twisted pins at the outer point pairs are
`F_s = a_(e s).1 b_(e s).2`, `e = cellPinsEquiv`, with `a`, `b` the right multiplications by the images of the points at
the frame points of the two slots moved by `g`: orthogonal idempotents at each slot, commuting with each other
(`RNatCell.cellTwistedPins_placeFactors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.Rj

/-- **The outer point pairs as the pairs of points of the last two slots.** -/
abbrev cellPinsEquiv : oneSlotPt S ≃ S.outer.X (Fine.lastTwo Y.O.sort 0) × S.outer.X (Fine.lastTwo Y.O.sort 1) :=
  (cellPairEquiv Y).trans (piFinTwoEquiv fun j => S.outer.X (Fine.lastTwo Y.O.sort j))

/-- **The place image of a point of one of the last two slots of the cell at the frame point moved by `g`.** -/
abbrev cellPlaceImage (g : (Rj).Perms) (j : Fin 2) (x : S.outer.X (Fine.lastTwo Y.O.sort j)) :
    Matrix (Fin k') (Fin k') ℂ :=
  FrameChain.lastTwoImage S.outer N.G N.mixed Cd Y.O R' j (g _ (FrameChain.lastTwoPlace S.outer N.G N.mixed Cd Y.O j)) x

/-- **The twisted pins of the cell are products of orthogonal commuting place idempotents**
(Lemma 15.17): `F_s = a_(e s).1 b_(e s).2` with `a = cellPlaceImage g 0`, `b = cellPlaceImage g 1`,
`e = cellPinsEquiv`. -/
theorem cellTwistedPins_placeFactors (g : (Rj).Perms) :
    (∀ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι) (((Rj).slotAction g).map X.L.complexEmbedding *ᵥ
        fun t => ((FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K *
          pairPinCol Y.O.res (cellPairEquiv Y s)) t ()) =
      cellPlaceImage Y N R' X E g 0 (cellPinsEquiv Y s).1 * cellPlaceImage Y N R' X E g 1 (cellPinsEquiv Y s).2) ∧
    (∀ x x', cellPlaceImage Y N R' X E g 0 x * cellPlaceImage Y N R' X E g 0 x' =
      if x = x' then cellPlaceImage Y N R' X E g 0 x else 0) ∧
    (∀ y y', cellPlaceImage Y N R' X E g 1 y * cellPlaceImage Y N R' X E g 1 y' =
      if y = y' then cellPlaceImage Y N R' X E g 1 y else 0) ∧
    (∀ x y, cellPlaceImage Y N R' X E g 0 x * cellPlaceImage Y N R' X E g 1 y =
      cellPlaceImage Y N R' X E g 1 y * cellPlaceImage Y N R' X E g 0 x) :=
  X.twistedPins_placeFactors E Y.O (fun e i => outer_cross_block (cellLastTwo_ne Y) e i) g (cellPairEquiv Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
