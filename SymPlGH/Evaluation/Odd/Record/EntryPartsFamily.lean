module

public import SymPlGH.Evaluation.Odd.Record.OddAssembly
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingParts
public import SymPlGH.Evaluation.Odd.Record.KeyedBlockTables
public import SymPlGH.Evaluation.Odd.Record.PhaseFieldData
public import SymPlGH.Evaluation.Odd.Record.GapJuxtGeneral
public import SymPlGH.Evaluation.Odd.Record.GapJuxtParity
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Evaluation.Odd.Record.BendingDensityVertex
public import SymPlGH.Evaluation.Odd.Record.BendingDensityCap
public import SymPlGH.Evaluation.Odd.Record.ParityLawBlocks
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsRead
public import SymPlGH.Evaluation.Odd.Record.FamilySteps
public import SymPlGH.Evaluation.Odd.Record.GapsPrintedFamily
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe

/-!
# The parts of Lemma 15.24 from the family of verification components

Theorem 15.20, Lemmas 13.27, 15.17 and 15.24.

The block densities of Theorem 15.20 hold at every member of a family of verification components, every vertex and cap
with its block index at that member (`EntryVerification.Jt`, `Jc`, `densT`, `densC`). The entry calculation reads the
member at the starting support, the one reading the block of the reading (`EntryVerification.base`, `reads`); a shaped
input of top label `g` is read at the member `mv g base` (Section 15), with the block indices of that member
(`famTreeIdx`, `famCapIdx`), where its blocks fit its pieces (`blocksFitIdx_family`). Each top label has its phase data
at its own member, in its own coordinates: the field and the block spinors of the phase data on the blocks read at that
member, which are diagram blocks there (`exists_phaseSpinors_on`, `diagramBlock_of_readIdx`), and the tree part of the
entry calculation with the members at the gaps and the block indices printed from the token word and the labels
(`EntryVerification.gapProgram`, `EntryVerification.idxProgram`, `treeParts_ofVerificationIdx`); the parts of
Lemma 15.24 follow from the phase program of Lemma 15.24 of every label at the data so built (`entryParts_of_family`,
`entryParts_atCharged`). The phase program reads the coordinates of the block spinors only on the blocks read with a
nonzero density at its member (`VerificationData.ReadBlockIdx`).

One choice at every support pair with flat normalizations, of record inputs with their numerical family, of a
family of verification components at those inputs and of the phase program at its data, gives the odd cyclic
evaluators at roots (`AtRecordChoice`, `oddCyclicEvaluatorsAtRoots_of_choice`): the verification data and the phase
program are built from the same lifts and components.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.Evaluation.Odd.Phase (PhysPhaseProgram)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

section Parts

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The family of verification components at the inputs of the record** (Section 15 and Lemma 15.24): a family of
components with one shared part, the member at the starting support reading the block
of the reading; the cap table the block table of the caps of the shared part; a block index of every vertex and every
cap at every member, with the densities of Theorem 15.20 at those indices; the block indices of every shaped input at
the
member chosen for its top label printed from its token word and its labels; the cap block states at every member and
the fit of the keyed cap blocks to their pieces; the snake identities of the cups and caps; the letter algebras of the
pieces lying on the pieces (`VerLetters.OnPieces`); finitely many members, the member reached after a word read piece
by
piece from the left (`VerFamily.Stepwise`); and finitely many algebraic block coefficients. With finitely many members,
the components keyed at the gaps of every shaped input from the member of its top label are printed from its token word
and its labels (`EntryVerification.gapProgram`). -/
structure EntryVerification (I : OddRecordInputs D period) where
  V : VerificationData I.datum I.laws
  Fam : VerFamily V.toLetters
  base : Fam.ι
  reads : (V.memberOf Fam base).Reads
  Kc : V.CapKeyTableP
  Kc_eq : Kc = V.blockCap
  /-- The block index of every vertex of every tree state at every member (Theorem 15.20 and Lemma 15.24). -/
  Jt : ∀ i, (V.memberOf Fam i).TreeIndexFn
  /-- The block index of every cap of every cap system at every member. -/
  Jc : ∀ i, (V.memberOf Fam i).CapIndexFn
  /-- **(Section 15) at every member**: the densities of the tree states without grows at the block indices. -/
  densT : ∀ i, (V.memberOf Fam i).FlatTreeDensitiesIdx (Jt i)
  /-- **(Section 15) at every member for the cap systems**, at the block indices. -/
  densC : ∀ i, (V.memberOf Fam i).CapSystemDensitiesIdx (Jc i)
  /-- **The blocks read with a nonzero density are homogeneous at every member** (Section 15): in the
  parities of the member. -/
  homRead : ∀ i k, (V.memberOf Fam i).ReadBlockIdx (Jt i) (Jc i) k → (V.memberOf Fam i).BlockHomog k
  /-- **One reading per class of members connected by live transports** (Lemma 15.17): a piece live at both ends of a
  live transport has the same parities there (`VerFamily.ClassParity`). -/
  hcp : Fam.ClassParity
  /-- **The block indices are printed** (Lemma 15.24; Theorem 15.20: the coordinates are computed in polynomial
  time): for every choice `sel` of a member for each top label, the indices of the vertices and the caps of every
  shaped input, at the member `sel g` of its top label `g`, from its token word and its labels. -/
  idxProgram : ∀ sel : I.datum.Perms → Fam.ι, (V.memberOf Fam base).IdxPrinted (V.selTreeIdx Fam Jt sel)
    (V.selCapIdx Fam Jc sel)
  /-- The block states of the caps at every member (Section 15). -/
  capBlocks : ∀ i, (V.memberOf Fam i).CapBlocksP Kc
  /-- **The cap blocks of the cap table fit their pieces at every member** (Section 15): every cap of every cap system
  keyed at the component reached at its gap has its block on the pieces of its positions. -/
  capFit : ∀ i, (V.memberOf Fam i).CapFitP Kc (V.capFreshParity Fam Kc) (V.famCapGaps Fam i)
  snake : I.datum.Snake
  /-- The letter algebras lie on the pieces (`VerLetters.OnPieces`, Lemma 15.17: `H_Y = Y Y^v`). -/
  onPieces : V.toLetters.OnPieces
  /-- The member reached after a word is reached piece by piece from the left (`VerFamily.Stepwise`, Lemma 15.17). -/
  stepwise : Fam.Stepwise
  finite : Finite Fam.ι
  algebraic : V.BlockCoeffAlgebraic

/-- The member of a top label: the base moved by the label (Section 15). -/
abbrev EntryVerification.memberAt {I : OddRecordInputs D period} (W : EntryVerification I) (g : I.datum.Perms) :
    VerificationData I.datum I.laws :=
  W.V.memberOf W.Fam (W.Fam.mv g W.base)

end Parts

end SymPlGH.Evaluation.Odd.Record
