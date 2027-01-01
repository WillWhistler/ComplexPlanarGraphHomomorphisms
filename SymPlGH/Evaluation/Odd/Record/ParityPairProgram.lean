module

public import SymPlGH.Evaluation.Odd.Record.ParityRelabel
public import SymPlGH.Evaluation.Odd.Record.ParityCapStep
public import SymPlGH.Evaluation.Odd.Record.ParityRelabelProgram
public import SymPlGH.Evaluation.Odd.Record.PhaseRecipeBuild
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The product pair with the parity keys as a program

Lemma 15.24 (the pair is computed from the record), Theorem 15.20.

The product pair of a shaped input with the parity keys (`pairOf`), every vertex and cap read at the component chosen
by gap functions `Gx`, `Gcx` of the shaped input (`InputGapFn`), is printed by one program for all inputs
(`exists_pairProgram`) when the codes of these components are (`GapsPrinted`), in three readings:
1. the codes of the components at the gaps (`gapsNat`), put on the labels of the coupons (`RelabProgram.relabProgram`
   with values in `ZMod N`);
2. with these labels, the slot action of the first coordinate and the tables `parTableM E`, `capParTableM Ec` of the
   parities at the members decoded from the labels, the program of the pair (`TreeFold.overlapTokProgram`) prints the
   parities of the vertices and of the caps in their order
   (`parities_relabM`, `capParities_relabM`);
3. with the labels extended further by these parities, the slot action of the first coordinate and the tables
   `treeTableM K`, `capTableM Kc`, it prints the pair (`blocksP_relabM`, `capBlocksP_relabM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)
open Bend RecordDatum

section Congr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

end Congr

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **Gap functions on the shaped inputs** (Section 15): the available support chosen at the gap of every vertex
(or every cap) of a shaped input, by its index. -/
abbrev InputGapFn := ShapedInput R → ℕ → V.avail

/-- **The product pair of a shaped input with the parity keys** (Theorem 15.20 and Lemma 15.24): its word of pieces,
the blocks of its tree state and of its cap system with the parity keys, every vertex and cap read at the component
chosen by `Gx`, `Gcx`. -/
def pairOf (K : V.TreeKeyTableP) (E : V.ParityTable) (Gx : V.InputGapFn) (Kc : V.CapKeyTableP)
    (Ec : V.CapParityTable) (Gcx : V.InputGapFn) (x : ShapedInput R) : RawProductPair V.pieceAlphabet V.blockCount :=
  (V.pieceWordOf x, (V.blocksP K E (V.pieceWordOf x) x.tree x.treeLabels (Gx x),
    V.capBlocksP Kc Ec (V.pieceWordOf x) x.caps x.capLabels (Gcx x)))

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "TLB" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

end VerificationData

end SymPlGH.Evaluation.Odd.Record
