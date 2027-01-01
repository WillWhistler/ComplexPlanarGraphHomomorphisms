module

public import SymPlGH.Evaluation.Odd.Record.BlockTablesUniform
public import SymPlGH.Evaluation.Odd.Record.OverlapTokensProgram
public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Summation.Labelling
public import SymPlGH.Evaluation.Odd.Record.PhaseLiveSites

/-!
# The sites, the spinors and the word of pieces of the phase data of a record

Lemma 15.24 (with `u` the tree state inside the perimeter and `v` the full noncrossing cup state at the same
selected word, the pair is computed from the record).

The sites of the phase data are the pieces of the verification data with their spin dimensions at the member, zero on
the dead pieces (`VerificationData.liveAlphabet`); the pieces with all their spin dimensions are `pieceAlphabet`. The
spinors are the block spinors read in the field `L′` (`blockSpinors`, and `liveBlockSpinors` in the live alphabet),
and the word of pieces of a shaped input is the word of the pieces selected by the transported reader slots of its
tree state (`pieceWordOf`). The programs `PairFin` read the naturals
printed by the program of the pair as sites and spinor indices. The product pair with its blocks and the phase data
`PhaseRecipe.ofVerification` are in `PhaseRecipeP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits OverlapValid
  ActualCollection BlocksCover BlocksFit)
open Bend RecordDatum

/-! ## Naturals as elements of `Fin r` -/

namespace PairFin

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

/-- A list of naturals read as a list of elements of `Fin r`. -/
def finListProgram (r : ℕ) : Program (List ℕ) (List (Fin r)) NL (listBitEncoding (finBitEncoding r)) :=
  if h : 0 < r then mapFramedList (SymPlGH.Evaluation.Summation.toFinProgram r h)
  else constant NL (listBitEncoding (finBitEncoding r)) []

/-- Running `finListProgram` decodes a list of values to the list of elements of `Fin r`. -/
theorem finListProgram_run (r : ℕ) (l : List (Fin r)) : (finListProgram r).run (l.map Fin.val) = l := by
  unfold finListProgram
  split_ifs with h
  · rw [mapFramedList_run, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun i _ => SymPlGH.Evaluation.Summation.toFinProgram_run r h i.val i.isLt
  · cases l with
    | nil => rw [constant_run]
    | cons a _ => exact absurd a.isLt (by omega)

/-- A list of blocks with natural indices read with indices in `Fin m`. -/
def finBlocksProgram (m : ℕ) : Program (List (ℕ × List ℕ)) (List (Fin m × List ℕ))
    (listBitEncoding (prodBitEncoding NB NL)) (listBitEncoding (prodBitEncoding (finBitEncoding m) NL)) :=
  if h : 0 < m then
    mapFramedList (((SymPlGH.Evaluation.Summation.toFinProgram m h).comp (projectFirst NB NL)).fanout
      (projectSecond NB NL))
  else constant _ _ []

/-- Running `finBlocksProgram` decodes a list of coded blocks. -/
theorem finBlocksProgram_run (m : ℕ) (l : List (Fin m × List ℕ)) :
    (finBlocksProgram m).run (l.map fun b => (b.1.val, b.2)) = l := by
  unfold finBlocksProgram
  split_ifs with h
  · rw [mapFramedList_run, List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      SymPlGH.Evaluation.Summation.toFinProgram_run m h b.1.val b.1.isLt, id_eq]
  · cases l with
    | nil => rw [constant_run]
    | cons a _ => exact absurd a.1.isLt (by omega)

/-- The product pair with natural entries read with sites in `Fin r` and spinor indices in `Fin m`. -/
def finPairProgram (r m : ℕ) :
    Program (List ℕ × (List (ℕ × List ℕ) × List (ℕ × List ℕ)))
      (List (Fin r) × (List (Fin m × List ℕ) × List (Fin m × List ℕ)))
      (prodBitEncoding NL (prodBitEncoding (listBitEncoding (prodBitEncoding NB NL))
        (listBitEncoding (prodBitEncoding NB NL))))
      (prodBitEncoding (listBitEncoding (finBitEncoding r))
        (prodBitEncoding (listBitEncoding (prodBitEncoding (finBitEncoding m) NL))
          (listBitEncoding (prodBitEncoding (finBitEncoding m) NL)))) :=
  let BL := listBitEncoding (prodBitEncoding NB NL)
  ((finListProgram r).comp (projectFirst NL (prodBitEncoding BL BL))).fanout
    (((finBlocksProgram m).comp ((projectFirst BL BL).comp (projectSecond NL (prodBitEncoding BL BL)))).fanout
      ((finBlocksProgram m).comp ((projectSecond BL BL).comp (projectSecond NL (prodBitEncoding BL BL)))))

/-- Running `finPairProgram` decodes the word and the two block lists. -/
theorem finPairProgram_run (r m : ℕ) (U : List (Fin r)) (A B : List (Fin m × List ℕ)) :
    (finPairProgram r m).run (U.map Fin.val, (A.map fun b => (b.1.val, b.2), B.map fun b => (b.1.val, b.2))) =
      (U, (A, B)) := by
  simp only [finPairProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    finListProgram_run, finBlocksProgram_run]

/-- The token word with the label codes read as naturals. -/
def tokensLabelsProgram (d : ℕ) : Program (List ExprToken × List (Fin d)) (List ExprToken × List ℕ)
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
    (prodBitEncoding (listBitEncoding (prodBitEncoding NB NL)) NL) :=
  (projectFirst tokensBits (listBitEncoding (finBitEncoding d))).fanout
    ((TreeFold.labelValsProgram d).comp (projectSecond tokensBits (listBitEncoding (finBitEncoding d))))

/-- Running `tokensLabelsProgram` gives the tokens with the values of the labels. -/
theorem tokensLabelsProgram_run (d : ℕ) (ts : List ExprToken) (z : List (Fin d)) :
    (tokensLabelsProgram d).run (ts, z) = (ts, z.map Fin.val) := by
  simp only [tokensLabelsProgram, Program.fanout_run, projectFirst_run, Program.comp_run, projectSecond_run,
    TreeFold.labelValsProgram_run]

end PairFin

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The product pair of a shaped input -/

namespace VerShared

variable (V : VerShared R laws)

/-- **The sites of the phase data are the pieces** (Lemma 15.24): their spin
dimensions and parities. -/
abbrev pieceAlphabet : SiteAlphabet := ⟨V.pieces, V.spin, V.parity⟩

/-- **The block spinors read in a field `L′`** (for Lemma 15.23): the sites of each block spinor and its
coordinates in `L′`. -/
abbrev blockSpinors {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K) :
    SpinorList L' V.pieceAlphabet :=
  ⟨V.blockCount, V.blockSites, coeff⟩

end VerShared

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The block spinors in the live alphabet of the member** (Section 15): the same sites and
coordinates, a dead piece of spin dimension zero. -/
abbrev liveBlockSpinors {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K) :
    SpinorList L' V.liveAlphabet :=
  ⟨V.blockCount, V.blockSites, coeff⟩

/-- **The word of pieces of a shaped input**: at every position the piece selected by the reader
slots transported to it (Lemma 15.24: the same selected word). -/
abbrev pieceWordOf (x : ShapedInput R) : List (Fin V.pieces) :=
  treeSel R.slotAct V.pieceOf x.tree x.treeLabels

/-- The letters of the word of pieces of a shaped input are its word. -/
theorem pieceWordOf_base (x : ShapedInput R) : (V.pieceWordOf x).map V.base = x.word :=
  treeSel_map R.slotAct V.pieceOf V.base_pieceOf x.tree x.treeLabels


/-- A bound past which the slot action is the identity: the total number of reader slots. -/
theorem slotAct_of_le (g : R.Perms) (a : Fin R.letters) (i : ℕ) (hi : ∑ b, R.readerCount b ≤ i) :
    R.slotAct g a i = i := by
  have : R.readerCount a ≤ ∑ b, R.readerCount b :=
    Finset.single_le_sum (f := fun b => R.readerCount b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  unfold RecordDatum.slotAct
  split_ifs with h
  · omega
  · rfl

end VerificationData

end SymPlGH.Evaluation.Odd.Record
