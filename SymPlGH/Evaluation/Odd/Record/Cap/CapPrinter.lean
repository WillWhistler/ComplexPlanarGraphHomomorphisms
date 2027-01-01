module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLabelEntries
public import SymPlGH.Evaluation.Odd.Record.Cap.CapFoldCap
public import SymPlGH.Evaluation.Odd.Record.Cap.CapVPrime
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSystemOfFold
public import SymPlGH.Evaluation.Odd.Record.Member.MemberTablesCore
public import SymPlGH.Evaluation.Odd.Record.JoinTreePrint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printer of the tables of the cap system

Lemma 15.24.

From the tree input of a shaped input, two basis tuples and a list of labels, `capPrinterU` reads the word of pieces and
the colour codes, the entries of the tree of the fold of the compressed cup tree `v′` token by token (the program
`entriesProgramU` on the second tree, with the identity as the only line matrix of the root), and from them the
entries of the fold of the ambient vector of every label (`relabelProgram`); it runs the capped fold on each. On a
nonempty word it prints the readout of the tables of the fold of `v′`, of its first vector table and of the first
vector table of the fold of every label; on the empty word, where every member of the family of a list of labels is
`𝔇·1`, it prints the block of the first member of the family of the fold at `v′` once for each label (`capOut`,
`capPrinterU_run`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)
open RecordDatum JoinCore JoinProg KeyProg CombProg
open Bend
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

namespace VerificationData
open VerShared (costateVec)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The vector of the compressed cup tree at the selected pieces -/

/-- Reindexing by the identity cast does nothing. -/
theorem submatrix_cast_rfl {w : List (Fin R.letters)} (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    X.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) (rfl : w = w)))) id =
      X := by
  ext p q
  rfl

/-! ## The program -/

section Printer

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (P : PhaseRecipe R laws) {dc : ℕ}
  (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- **The node codes of the second tree of a tree input**, beside two basis tuples. -/
def capTokU : Program (MemberProg.RawIn P pc hpc × (List ℕ × List ℕ)) (List (Fin (R.physCodes pc hpc).nodes))
    (prodBitEncoding (MemberProg.rawBits P pc hpc) (prodBitEncoding NL NL))
    (listBitEncoding (finBitEncoding (R.physCodes pc hpc).nodes)) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

/-- The token program of the cap system computes its tokens. -/
theorem capTokU_run (raw : MemberProg.RawIn P pc hpc) (zs : List ℕ × List ℕ) :
    (capTokU P pc hpc).run (raw, zs) = raw.2.1 :=
  rfl

variable (V) in
/-- The tables of a value of the fold. -/
def tabsProgram (M : ℕ) {X : Type} {eX : BitEncoding X}
    (r : Program X (NodeVal (recPres L).K × (V.keyExt M).E) eX (valXBits (recPres L) (V.keyExt M))) :
    Program X (Tab L.K) eX (tabBitsL L) :=
  (projectFirst (tabBitsL L) (prodBitEncoding (vtabBits L) labelsBits)).comp
    ((projectFirst (nodeValBits (recPres L)) (V.keyExt M).bits).comp r)

variable (R) in
/-- The zero block. -/
def zeroBlk : List (List L.K) :=
  List.ofFn fun _ : Fin (Fintype.card R.Reg) => List.ofFn fun _ : Fin (Fintype.card R.Reg) => (0 : L.K)

end Printer

end VerificationData

end SymPlGH.Evaluation.Odd.Record
