module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinCut
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPieces
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The copies of a refined piece at the cell: the old cut of its place pair (Lemma 15.17)

Section 15 (the `c` component is the corresponding operation on `S_c^v ⊗_(z_c R) S_c`, zero
on the other middle positions), Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the
projection onto `Y_(ij)`).

The middle positions of the pair word are the joint head blocks `P_t = ρ_(t_L)ᴴ ρ'_(t_R)ᴴ` of the head slices at the
copied points. The outer codes are COPY codes, so their slices are orthogonal idempotents with sum one
(`placeSlice_orth_of_copy`, `placeSlice_sum_of_copy`), and with the two head slices commuting the joint head blocks
are orthogonal idempotents with sum one (`cellCopiedHeadPin_orth`, `cellCopiedHeadPin_sum`). The old cut of a place
pair `c` read along a matching `f` that keeps the register coordinate is `Σ_t F_t ⊗ P_t` read along `g`, and the
twisted pin `F_t = R(h_(c_L, t_L)) R(h'_(c_R, t_R))` selects its own term (`cellCopiedOldCut_reindexed_sum`,
`cellCopiedOldCut_reindexed_sel`). So the reader `K_c D Λ` of a refined piece, read along `f` and multiplied by `1 ⊗
M`, is a sum of copies each read by the central cut of its own copy (`cellCopyCentralReads`), from the centre side
alone: the reading of the centre cut `D` in a point basis, its commutation with `K_c`, the point images and slices as
orthogonal idempotents with sum one, and the slices acting on the joint head blocks by scalars.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (rightMulM)
open scoped Kronecker

section CopySlices

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

end CopySlices

section Reindex

variable {r Yb Wb T : Type} [Fintype r] [DecidableEq r] [Fintype Yb] [DecidableEq Yb] [Fintype Wb] [DecidableEq Wb]
  [Fintype T] [DecidableEq T]

end Reindex

section CellCut

open SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd
  SymPlGH.Decision.Spaces
open SymPlGH.Even.Record (pointReaders)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))

open scoped Notation.imLk_imRk Notation.Wq Notation.PtLR

set_option hygiene false in
local notation "hsL" a:max => placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) a

set_option hygiene false in
local notation "hsR" b:max => placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) b

variable (Dt L) in
/-- **The joint head block of a pin at the copied points**: `P_t = ρ_(t_L)ᴴ ρ'_(t_R)ᴴ`, the letter block of the pin
in the old cut of a place pair. -/
def cellCopiedHeadPin (j : Fin 2) (t : PtLR) :
    Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ :=
  (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false j) t.1)ᴴ *
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true j) t.2)ᴴ

end RNatCell

end CellCut

end SymPlGH.Evaluation.Odd.Record
