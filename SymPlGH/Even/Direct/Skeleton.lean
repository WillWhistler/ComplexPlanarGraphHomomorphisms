module

public import SymPlGH.Even.OriginalFrame
public import SymPlGH.Problem.ConnectedNativeRecordEvaluation
public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram

/-!
# A direct replay for the even cyclic evaluator (Route B skeleton)

See the proof of Theorem 14.1: the state of the reduction written as a compressed program
(Lemma 14.23) with an exact ledger for the extracted scalar (Lemma 14.34); the moves of Lemmas 14.8, 14.9 and 14.11
and Theorem 14.10, and the completion of detached trees (Lemma 14.22) with the two norm tests; the
record, entries and support of Lemmas 14.34, 14.36 and 14.37.

Reused unchanged: the selector and schedule `fieldedEvenCheckerboardTraceProgram`, the
tag dispatch `fieldedCheckerboardMoveProgram` with `fieldedCheckerboardMoveProgram_run_cut`,
the bounded replay `fieldedCheckerboardReplayProgram` with
`fieldedCheckerboardReplayProgram_of_stepCharges`, the record family
`RouteSRecordFamily.exists_commonMalTsev`, the compressed ledger summation through
`fieldedNonzeroConnectedValue_polytime_of_scaledNativeLedgerFrame` (which applies
`exists_fieldedValueProgram_of_scaledNativeLedgerRecord`), and the outer conversion
`FramedCyclicPresentation.cyclic_of_original_connected`.

* `DirectDesign`: the programs, fixed with the datum before the input.
* `DirectSemantics`: what a program denotes (two state predicates and the value `Z_prog`).
* `DirectInvariant`, `DirectStep`: the invariant of Lemma 14.34 and one replay step.
* `DirectObligations`: the open hypotheses, each a proposition (classified in its docstring
  as (i) combinatorial fact about the printed edit, (ii) open tensor identity,
  (iii) size bound, (iv) bookkeeping between encodings).
* `DirectObligations.valueInFP`: the even cyclic datum is in FP from these hypotheses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open scoped NumberField BigOperators

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The input of the connected evaluator (after zero states, isolated vertices and
odd degrees are settled, Section 14). -/
abbrev Input := FieldedNonzeroConnectedInput D.residuePalette

/-- The bit encoding of an input of the even evaluator. -/
abbrev InputBits := fieldedNonzeroConnectedInputBits D.residuePalette

/-- The record presentation over the fixed field `𝔽` of Lemma 14.37. -/
abbrev Base (d : ℕ) := D.presentation.field.toMatrixValuePresentation d

/-- The field of the record and of the value. -/
abbrev Fld (d : ℕ) := SymPlGH.Statement.Presentation.K (Base D d)

/-- The physical schedule of Theorem 42.1 (the checkerboard trace program). -/
abbrev trace (x : Input D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

/-- The plane map of the input. -/
abbrev board (x : Input D) := publicBlockFaceMap x.val.val.val.val.graph

/-- The live cut read of row `clock` of the schedule. -/
abbrev CutAt (x : Input D) (clock : ℕ) (active : clock < (trace D x).length) :=
  FieldedCheckerboardCutRead (board D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩)

/-- The replay state of Lemma 14.23: a compressed program (Section 14) and the ledger of the
scalar `c` extracted so far (Lemmas 14.34 and 14.38). -/
abbrev DirectState (Prog : Type) (G : Type) [CommGroup G] (k : ℕ) := Prog × ScalarLedger G k

/-- The bit encoding of a direct state. -/
abbrev directStateBits {Prog : Type} (progBits : BitEncoding Prog) (G : Type) [CommGroup G]
    [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (DirectState Prog G k) :=
  prodBitEncoding progBits (scalarLedgerBits G k)

/-- The executable data of the direct replay, fixed with the datum before the input
(Lemma 14.37). `core t` is the physical move of tag `t` (0: degree two, Lemma 14.8;
1: black bigon, Lemma 14.9; 2: black leaf, Lemma 14.9; 3: white bigon, Theorem 14.10; 4: folded petal, Lemma 14.11,
including the last closing petal); `retire` completes every newly detached tree by the
norm decision of Lemma 14.22, reading the live map after the move from the row of the
schedule. `entry` and `frame` read the record of the
final program (Lemmas 14.36 and 14.37). -/
structure DirectDesign (d : ℕ) (Prog : Type) (progBits : BitEncoding Prog) where
  seed : Program (Input D) (DirectState Prog G k) (InputBits D) (directStateBits progBits G k)
  core : Fin 5 → Program (DirectState Prog G k × FieldedCheckerboardStep) (DirectState Prog G k)
    (prodBitEncoding (directStateBits progBits G k) fieldedCheckerboardStepBits) (directStateBits progBits G k)
  retire : Program (DirectState Prog G k × FieldedCheckerboardStep) (DirectState Prog G k)
    (prodBitEncoding (directStateBits progBits G k) fieldedCheckerboardStepBits) (directStateBits progBits G k)
  reset : DirectState Prog G k
  coefficient : ℕ
  degree : ℕ
  charge : Input D → ℕ
  factor : Program (Input D) (Fld D d) (InputBits D) (Base D d).bitEncoding
  entry : Program (RecordEntryQuery Prog d) (Option (ScalarLedger G k)) (recordEntryQueryBits progBits)
    (optionBitEncoding (scalarLedgerBits G k))
  frame : Program Prog (RecordFrameCode d) progBits (recordFrameCodeBits d)

/-- What a program denotes. `Denotes x clock p`: `p` writes the state of Lemma 14.23 of the
cut at row `clock` of the schedule (core with root trees, host trees with the corner-leaf
invariant, fringe trees, owners, retirement invariant). `Pending` is the same with newly
detached physical components not yet completed. `denote p` is `Z_prog` of Lemma 14.34, the
scalar of the compiled expression. -/
structure DirectSemantics (d : ℕ) (Prog : Type) where
  Denotes : Input D → ℕ → Prog → Prop
  Pending : Input D → ℕ → Prog → Prop
  denote : Prog → Fld D d

variable {D}
variable {Prog : Type} {progBits : BitEncoding Prog}

/-- The tag move followed by retirement, both reading the row of the schedule. -/
abbrev DirectDesign.move (design : DirectDesign D (G := G) (k := k) d Prog progBits) (t : Fin 5) :
    Program (DirectState Prog G k × FieldedCheckerboardStep) (DirectState Prog G k)
      (prodBitEncoding (directStateBits progBits G k) fieldedCheckerboardStepBits) (directStateBits progBits G k) :=
  design.retire.comp ((design.core t).fanout
    (projectSecond (directStateBits progBits G k) fieldedCheckerboardStepBits))

/-- The tag move followed by retirement on one row. -/
theorem DirectDesign.move_run (design : DirectDesign D (G := G) (k := k) d Prog progBits) (t : Fin 5)
    (s : DirectState Prog G k) (step : FieldedCheckerboardStep) :
    (design.move t).run (s,step) = design.retire.run ((design.core t).run (s,step),step) := by
  simp only [DirectDesign.move,Program.comp_run,Program.fanout_run,projectSecond_run]

/-- One replay step: the tag of the row selects the move (the checkerboard move program). -/
abbrev DirectDesign.advance (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (DirectState Prog G k × FieldedCheckerboardStep) (DirectState Prog G k)
      (prodBitEncoding (directStateBits progBits G k) fieldedCheckerboardStepBits) (directStateBits progBits G k) :=
  fieldedCheckerboardMoveProgram (directStateBits progBits G k) design.move design.reset

/-- The bounded replay over the whole schedule (a capped fold). -/
abbrev DirectDesign.replay (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (Input D) (DirectState Prog G k) (InputBits D) (directStateBits progBits G k) :=
  fieldedCheckerboardReplayProgram D.residuePalette (directStateBits progBits G k) design.advance (InputBits D)
    (fieldedNonzeroConnectedEdgefulProgram D.residuePalette) design.seed design.reset design.coefficient design.degree

/-- The entry program on the input: run the replay, then read the record entry. -/
abbrev DirectDesign.entryAt (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (RecordEntryQuery (Input D) d) (Option (ScalarLedger G k)) (recordEntryQueryBits (InputBits D))
      (optionBitEncoding (scalarLedgerBits G k)) :=
  design.entry.comp
    (((projectFirst progBits (scalarLedgerBits G k)).comp
      (design.replay.comp (projectFirst (InputBits D) (listBitEncoding (finBitEncoding d))))).fanout
      (projectSecond (InputBits D) (listBitEncoding (finBitEncoding d))))

/-- The support witness on the input. -/
abbrev DirectDesign.frameAt (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (Input D) (RecordFrameCode d) (InputBits D) (recordFrameCodeBits d) :=
  design.frame.comp ((projectFirst progBits (scalarLedgerBits G k)).comp design.replay)

/-- The accumulated ledger `c` on the input. -/
abbrev DirectDesign.correctionAt (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (Input D) (ScalarLedger G k) (InputBits D) (scalarLedgerBits G k) :=
  (projectSecond progBits (scalarLedgerBits G k)).comp design.replay

variable [NumberField (Fld D d)]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
  (embedding : ScalarLedger G k →* S.unit (Fld D d))

/-- The field value of a ledger (Lemma 14.38). -/
abbrev ledgerValue (e : ScalarLedger G k) : Fld D d := ((embedding e).val : Fld D d)

/-- The record entry `F(z)` of a program (zero for the symbol `none`). -/
abbrev recordValue (design : DirectDesign D (G := G) (k := k) d Prog progBits) (p : Prog) (a : List (Fin d)) :
    Fld D d :=
  probeCoordinateValue ((S.unit (Fld D d)).subtype.comp embedding) (design.entry.run (p,a))

/-- The printed arity of the record of a program. -/
abbrev recordArity (design : DirectDesign D (G := G) (k := k) d Prog progBits) (p : Prog) : ℕ :=
  (design.frame.run p).1.length

/-- The invariant of Lemma 14.34: the state writes the current cut, and the input value
is the outside factor times the extracted scalar times `Z_prog`. -/
def DirectInvariant (design : DirectDesign D (G := G) (k := k) d Prog progBits)
    (sem : DirectSemantics D d Prog) (x : Input D) (clock : ℕ) (s : DirectState Prog G k) : Prop :=
  sem.Denotes x clock s.1 ∧
    fieldedValue D.presentation x.val.val.val.val =
      design.factor.run x * (ledgerValue S embedding s.2 * sem.denote s.1)

/-- The open hypotheses of the direct replay. Classification:
(i) combinatorial fact about the printed edit, (ii) open tensor identity,
(iii) size bound, (iv) bookkeeping between encodings. -/
structure DirectObligations (design : DirectDesign D (G := G) (k := k) d Prog progBits)
    (sem : DirectSemantics D d Prog) (family : RouteSRecordFamily (Base D d)) : Prop where
  /-- (i) The seed writes the state of Lemma 14.23 after Lemma 14.20 for the first cut. -/
  seedDenotes : ∀ x, sem.Denotes x 0 (design.seed.run x).1
  /-- (ii) Source identity (Lemma 14.23): checkerboard expansion (Lemma 14.21) with
   `q^{|E|/2}` and field normalisations in `factor`, packets (Lemma 14.13), folds (Lemma 14.20). -/
  seedValue : ∀ x, fieldedValue D.presentation x.val.val.val.val =
    design.factor.run x * (ledgerValue S embedding (design.seed.run x).2 * sem.denote (design.seed.run x).1)
  /-- (i) Each tag move prints the next cut's state, up to retirement (the four moves, Lemmas 14.8, 14.9 and 14.11
   and Theorem 14.10; the choice of the move, Lemma 14.5; the clearings, the owners and the wiring,
  Lemma 14.23). One per tag. -/
  coreDenotes : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState Prog G k, sem.Denotes x clock s.1 →
      sem.Pending x (clock+1) ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).1
  /-- (ii) The local identity of each tag (Section 14), with its
  scalar written into the ledger. One per tag. -/
  coreValue : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState Prog G k, sem.Denotes x clock s.1 →
      ledgerValue S embedding s.2 * sem.denote s.1 =
        ledgerValue S embedding ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).2 *
          sem.denote ((design.core t).run (s,(trace D x).get ⟨clock,active⟩)).1
  /-- (i) Retirement after the move of the row `clock` restores the retirement invariant of Lemma 14.23
  (Section 42). -/
  retireDenotes : ∀ x clock (active : clock < (trace D x).length) (s : DirectState Prog G k),
    sem.Pending x (clock+1) s.1 → sem.Denotes x (clock+1) (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).1
  /-- (ii) Completion of a detached tree by the selected candidate, decided exactly by the
  two direct norms of Lemma 14.22 (Section 42); a zero tree gives zero. -/
  retireValue : ∀ x clock (active : clock < (trace D x).length) (s : DirectState Prog G k),
    sem.Pending x (clock+1) s.1 →
    ledgerValue S embedding s.2 * sem.denote s.1 =
      ledgerValue S embedding (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).2 *
        sem.denote (design.retire.run (s,(trace D x).get ⟨clock,active⟩)).1
  /-- (iii) The count of Lemma 14.23: one move grows the encoded state by the input charge. -/
  moveCharge : ∀ (t : Fin 5) x clock (active : clock < (trace D x).length) (cut : CutAt D x clock active),
    cut.physicalTag = t → ∀ s : DirectState Prog G k, sem.Denotes x clock s.1 →
      (directStateBits progBits G k).size ((design.move t).run (s,(trace D x).get ⟨clock,active⟩)) ≤
        (directStateBits progBits G k).size s + design.charge x
  /-- (iii) The seed and all charges fit the polynomial allowance (Theorem 42.1: linearly
  many moves). -/
  cap : ∀ x, (directStateBits progBits G k).size (design.seed.run x) + (trace D x).length * design.charge x ≤
    design.coefficient * ((InputBits D).size x+1)^design.degree
  /-- (ii) The record restores `Z_prog`: Lemmas 14.34 and 14.36. -/
  recordSum : ∀ x (p : Prog), sem.Denotes x (trace D x).length p →
    sem.denote p = ∑ a : Fin (recordArity design p) → Fin d, recordValue S embedding design p (List.ofFn a)
  /-- (ii) The full table lies in the family of the root pair (Lemmas 14.34 and 14.35). -/
  recordMember : ∀ x (p : Prog), sem.Denotes x (trace D x).length p →
    (fun a : Fin (recordArity design p) → Fin d => recordValue S embedding design p (List.ofFn a)) ∈
      family.closed.functions (recordArity design p)
  /-- (iv) The entry writer returns zero off the printed arity. -/
  recordOffArity : ∀ x (p : Prog), sem.Denotes x (trace D x).length p →
    ∀ a : List (Fin d), a.length ≠ recordArity design p → recordValue S embedding design p a = 0
  /-- (ii) Support witness, Lemma 14.36: Lemma 14.34, Lemma 12.7 (port tests), Lemma 14.36. -/
  recordFrame : ∀ x (p : Prog), sem.Denotes x (trace D x).length p →
    RecordFrameFor (fun a : Fin (recordArity design p) → Fin d => recordValue S embedding design p (List.ofFn a) ≠ 0)
      (design.frame.run p)

variable {S embedding}

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

set_option maxHeartbeats 1000000 in
/-- The replay reaches the invariant at the end of the schedule. -/
theorem DirectObligations.final {design : DirectDesign D (G := G) (k := k) d Prog progBits}
    {sem : DirectSemantics D d Prog} {family : RouteSRecordFamily (Base D d)}
    (obl : DirectObligations S embedding design sem family) (x : Input D) :
    DirectInvariant S embedding design sem x (trace D x).length (design.replay.run x) := by
  refine fieldedCheckerboardReplayProgram_of_stepCharges D.residuePalette (directStateBits progBits G k)
    design.advance (InputBits D) (fieldedNonzeroConnectedEdgefulProgram D.residuePalette) design.seed design.reset
    design.coefficient design.degree x x.val.property.1 (DirectInvariant S embedding design sem x) (design.charge x)
    ⟨obl.seedDenotes x,obl.seedValue x⟩ ?_ (obl.cap x)
  intro clock active cut current entered
  have dispatch : design.advance.run (current,(trace D x).get ⟨clock,active⟩) =
      (design.move cut.physicalTag).run (current,(trace D x).get ⟨clock,active⟩) :=
    fieldedCheckerboardMoveProgram_run_cut (directStateBits progBits G k) design.move design.reset current cut
  change DirectInvariant S embedding design sem x (clock+1) (design.advance.run (current,(trace D x).get ⟨clock,active⟩)) ∧
    (directStateBits progBits G k).size (design.advance.run (current,(trace D x).get ⟨clock,active⟩)) ≤
      (directStateBits progBits G k).size current + design.charge x
  rw [dispatch]
  refine ⟨⟨?_,?_⟩,obl.moveCharge cut.physicalTag x clock active cut rfl current entered.1⟩
  · exact obl.retireDenotes x clock active _ (obl.coreDenotes cut.physicalTag x clock active cut rfl current entered.1)
  · rw [entered.2,obl.coreValue cut.physicalTag x clock active cut rfl current entered.1,
      obl.retireValue x clock active _ (obl.coreDenotes cut.physicalTag x clock active cut rfl current entered.1)]
    rfl

end SymPlGH.Record.Direct
