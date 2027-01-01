module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiring
public import SymPlGH.Evaluation.Odd.Record.WordPieceCharts
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOrbitParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsNotation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The reading of the selected pieces by the passage orbits of their points
(Lemmas 13.27 and 15.17)

Lemma 15.17 (the reader of a slot is `Θ = ∑_x R(h_x) ⊗ ρ_x`; `S_i := p_i S`,
`Y_(ij) := S_iᵛ ⊗_(R_c) S_j`; the projections of the distinct points sum to the identity; both ends of the first letter
carry one position `i` of `Z`, both ends of the second one position `j`; an old passage can move points, and the
transported index is used at the far end of a passage; the block unit acts on the reader of a point through its
position), Lemma 13.27 (the slot images are labels, moved by the passages).

An atom `c₀` of the scalars passing the letters does not fix the point of a slot, since a passage can move the points.
It fixes the relation between the point of the slot and the centre point at a block. For a reading datum
(`RecordDatum.PieceOrbitDatum`) at every atom and live piece:

* (`RNatCell.PieceOrbitReading`) the piece cut at `c₀` is read in the matrix chart of the opened words as the sum of
  its parts `R(c₀ h_x) ⊗ M_x` over the points `x` of the reader;
* (`RNatCell.PieceOrbitBlocks`) at the chosen vacuum the cut unit of the block `k` acts on the part of `x`, through the
  left (right) fused pair action, by the image `R(e_(k, x)) ⊗ 1` at `k` of the position of `x`;
* (`RNatCell.PieceOrbitSelect`) the images `h_x` of the points are orthogonal self-adjoint idempotents summing to `c₀`
  under `c₀`, the images `e_(k, x)` are self-adjoint idempotents commuting with them and summing to `c₀` over the
  blocks under `c₀`, and the relations `g_k = ∑_x h_x e_(k, x)` are scalars passing the letters.

Then the atom selects one block on each side, the cut unit of that block fixes the piece and the others kill it
(`RNatCell.piecePosLawAt_of_orbit`). At the cell the images at the blocks are those of the centre points carried by
the slot shift of the vacuum (`RNatCell.CellBentData.blockImage`, `RNatCell.CellBentData.orbitDatum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC Notation.YP

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The host of the cell -/

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Ib_2 Notation.Rb_4 Notation.hflI

/-- **The image at a block of a vacuum of a centre point** (Lemma 15.17, the transported index): for
images `γ k z` of the centre points `z` at the labels `k`, the image at the label `k` carried by the slot shift `g` of
the vacuum, `α_g γ_(g⁻¹ k)(z)`. -/
def CellBentData.blockImage (I : CellBentData Y Np R' X E) {ιh : Type} (γ : I.ι → ιh → (Rb).Reg → X.L.K)
    (v : I.cw.vacua.V) (k : I.ι) (z : ιh) : (Rb).Reg → X.L.K :=
  (Rb).slotAction (I.O.shift v) *ᵥ γ (I.A.act (I.O.shift v)⁻¹ k) z

end RNatCell

end HostData

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.KWC Notation.hFC

end SymPlGH.Evaluation.Odd.Record
