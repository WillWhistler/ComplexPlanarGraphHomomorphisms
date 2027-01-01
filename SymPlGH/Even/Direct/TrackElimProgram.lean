module

public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# The program of the tracking elimination

Lemmas 14.34 and 14.37: the tracking elimination on tables is one structured
program (`trackElimProgram`): from the tables and the tracked nodes it writes the nodes on tokens (the same bits), runs
one step per step of the tables (`eliminateP`, the threaded fold of `elimStepP`, polynomial by
`elimKt_prefixBound`), and prints the closing tensor product (`closeP`, the threaded fold of the tensor products over
the reversed nodes, polynomial by `closeKt_prefixBound`). Its run is the closure of the elimination on the tables
(`trackElimProgram_run`); on the tables of a state and its tracked nodes it is the tracking elimination of the state
(`trackElimProgram_tracks`, by `finalKt_tracks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB TB)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run)

namespace CutGraph

/-! ## The steps of the elimination -/

/-- The elimination step program is the elimination step. -/
theorem elimStepProgram_run_eq : elimStepP.run = fun x => elimStepR x.2 x.1 := funext fun ⟨a, b⟩ => elimStepP_run a b

/-- **The steps of the elimination**: the threaded fold of one step over a list of tables. -/
def elimFoldProgram : Program (List RNode × List TrackTables) (List RNode)
    (prodBitEncoding (listBitEncoding rnodeBits) (listBitEncoding trackTablesBits)) (listBitEncoding rnodeBits) :=
  threadedListFold (listBitEncoding rnodeBits) trackTablesBits elimStepP elimKtConstant 20
    (by rw [elimStepProgram_run_eq]; exact elimKt_prefixBound)

/-- Running the program `elimFoldProgram` on `(s, cs)` returns `cs.foldl (fun s c => elimStepR c s) s`. -/
theorem elimFoldProgram_run (s : List RNode) (cs : List TrackTables) :
    elimFoldProgram.run (s, cs) = cs.foldl (fun s c => elimStepR c s) s := by
  simp only [elimFoldProgram, threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, elimStepProgram_run_eq]

/-- Folding the elimination step over `k` copies is the elimination. -/
theorem foldl_elimStepR_replicate (tt : TrackTables) :
    ∀ (k : ℕ) (s : List RNode), (List.replicate k tt).foldl (fun s c => elimStepR c s) s = eliminateRN tt k s
  | 0, _ => rfl
  | k + 1, s => by
      rw [List.replicate_succ, List.foldl_cons, eliminateRN]
      exact foldl_elimStepR_replicate tt k _

/-- **The tracked elimination on tokens**: one step per step of the tables. -/
def eliminateP : Program (List RNode × TrackTables) (List RNode) stepInBits (listBitEncoding rnodeBits) :=
  let tt : Program _ TrackTables stepInBits trackTablesBits := sndK idK
  let marks := unaryMarkers.comp (fstK (sndK (sndK (ttTupleProgram tt))))
  elimFoldProgram.comp ((fstK idK).fanout (mapWithProgram marks (inProgram tt)))

/-- Running the program `eliminateP` on `(nodes, tt)` returns `eliminateRN tt tt.steps nodes`. -/
theorem eliminateProgram_run (nodes : List RNode) (tt : TrackTables) :
    eliminateP.run (nodes, tt) = eliminateRN tt tt.steps nodes := by
  simp only [eliminateP, Program.comp_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run,
    mapWithProgram_run, inProgram_run, ttTupleProgram_run, unaryMarkers, elimFoldProgram_run, TrackTables.toTuple]
  rw [List.map_const', List.length_replicate, foldl_elimStepR_replicate]

/-! ## The closing tensor product -/

/-- One step of the closure: a node in front of the closure of the nodes after it. -/
def closeStepProgram : Program (KtRep × RNode) KtRep (prodBitEncoding ktRepBits rnodeBits) ktRepBits :=
  tensorP.comp ((sndK (sndK idK)).fanout (fstK idK))

/-- The close step program is the close step. -/
theorem closeStepProgram_run_eq : closeStepProgram.run = fun x => closeStepR x.1 x.2 := by
  funext x
  simp [closeStepProgram, closeStepR]

/-- The closure as a threaded fold over the reversed nodes. -/
def closeFoldProgram : Program (KtRep × List RNode) KtRep (prodBitEncoding ktRepBits (listBitEncoding rnodeBits))
    ktRepBits :=
  threadedListFold ktRepBits rnodeBits closeStepProgram closeKtConstant 8
    (by rw [closeStepProgram_run_eq]; exact closeKt_prefixBound)

/-- Running the program `closeFoldProgram` on `(acc, xs)` returns `xs.foldl closeStepR acc`. -/
theorem closeFoldProgram_run (acc : KtRep) (xs : List RNode) : closeFoldProgram.run (acc, xs) = xs.foldl closeStepR acc := by
  simp only [closeFoldProgram, threadedListFold_run, SymPlGH.Complexity.TM2ThreadedListFold.foldWords, closeStepProgram_run_eq]

/-- The payload of the empty closure at the address `e0` of an empty word. -/
def closeBaseProgram : Program ℕ KtRep NB ktRepBits :=
  let tok : Program ℕ CToken NB ctokenBits :=
    (natProgram 3).fanout ((natProgram 0).fanout ((idK.fanout (constant NB BB false)).fanout (constant NB PB (0, false))))
  (singleProgram tok).fanout (constant NB _ (([], [], [], []) :
    List AccTerm × List (ℕ × KeyOrigin) × List (MemberRead × (ℕ × ℕ × Bool) × ℕ) × List (ℕ × ℕ)))

/-- Running the program `closeBaseProgram` on `e0` returns `([idTok (e0, false)], [], [], [], [])`. -/
@[simp] theorem closeBaseProgram_run (e0 : ℕ) : closeBaseProgram.run e0 = ([idTok (e0, false)], [], [], [], []) := by
  simp [closeBaseProgram, constant_run]

/-- **The tracked closure on tokens** (`closeR`), input the address of an empty word and the nodes. -/
def closeP : Program (ℕ × List RNode) KtRep (prodBitEncoding NB (listBitEncoding rnodeBits)) ktRepBits :=
  closeFoldProgram.comp ((closeBaseProgram.comp (fstK idK)).fanout (revProgram (sndK idK)))

/-- Running the program `closeP` on `(e0, nodes)` returns `closeR e0 nodes`. -/
theorem closeP_run (e0 : ℕ) (nodes : List RNode) : closeP.run (e0, nodes) = closeR e0 nodes := by
  simp only [closeP, Program.comp_run, Program.fanout_run, fstK_run, sndK_run, Program.identity_run, closeBaseProgram_run,
    revProgram_run, closeFoldProgram_run]
  rw [closeR_eq_foldl]

/-! ## The program -/

variable {L : ExactFieldPresentation}

/-- The encoding of the input of the tracking elimination: the tables and the tracked nodes. -/
abbrev trackElimInBits (R : RecordDatum L) : BitEncoding (TrackTables × List (List (ℕ × Bool) × NodeKt R)) :=
  prodBitEncoding trackTablesBits (listBitEncoding (trackNodeBits R))

/-- The encoding of represented nodes is the encoding of the tracked nodes. -/
theorem rnodes_encode (R : RecordDatum L) (l : List (List (ℕ × Bool) × NodeKt R)) :
    (listBitEncoding rnodeBits).encode (l.map (mapSnd toRep)) = (listBitEncoding (trackNodeBits R)).encode l :=
  listBitEncoding_encode_map_of_encode_eq (trackNodeBits R) rnodeBits (mapSnd toRep) (fun _ => rfl) l

/-- The tracked nodes on tokens (the same bits). -/
def repNodesProgram (R : RecordDatum L) :
    Program (TrackTables × List (List (ℕ × Bool) × NodeKt R)) (List RNode) (trackElimInBits R)
      (listBitEncoding rnodeBits) :=
  Program.ofEncodedWord (listBitEncoding rnodeBits) ((encodeAsBits (listBitEncoding (trackNodeBits R))).comp
    (sndK idK)) (fun i => i.2.map (mapSnd toRep)) fun i => by
      simp only [Program.comp_run, encodeAsBits_run, sndK_run, Program.identity_run]
      exact (rnodes_encode R i.2).symm

/-- The closure of the elimination on tokens. -/
def trackElimTokProgram (R : RecordDatum L) :
    Program (TrackTables × List (List (ℕ × Bool) × NodeKt R)) KtRep (trackElimInBits R) ktRepBits :=
  closeP.comp ((fstK (ttTupleProgram (fstK idK))).fanout (eliminateP.comp ((repNodesProgram R).fanout (fstK idK))))

/-- Running the program `trackElimTokProgram R` on `(tt, nodes)` returns `toRep (closeNodesKtT tt
(eliminateKtT tt nodes))`. -/
theorem trackElimTokProgram_run (R : RecordDatum L) (tt : TrackTables) (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (trackElimTokProgram R).run (tt, nodes) = toRep (closeNodesKtT tt (eliminateKtT tt nodes)) := by
  simp only [trackElimTokProgram, Program.comp_run, Program.fanout_run, fstK_run, Program.identity_run, ttTupleProgram_run,
    eliminateProgram_run, closeP_run, TrackTables.toTuple]
  rw [toRep_close_eliminate]
  rfl

/-- **The program of the tracking elimination** (Lemmas 14.34 and 14.37): from the tables and the tracked nodes, the
closure of the tracked elimination on the tables. -/
def trackElimProgram (R : RecordDatum L) :
    Program (TrackTables × List (List (ℕ × Bool) × NodeKt R)) (NodeKt R) (trackElimInBits R) (nodeKtBits R) :=
  Program.ofEncodedWord (nodeKtBits R) ((encodeAsBits ktRepBits).comp (trackElimTokProgram R))
    (fun i => closeNodesKtT i.1 (eliminateKtT i.1 i.2)) fun i => by
      rw [Program.comp_run, encodeAsBits_run, trackElimTokProgram_run]
      rfl

/-- **The run of the program of the tracking elimination** is the closure of the tracked elimination on the
tables. -/
theorem trackElimProgram_run (R : RecordDatum L) (tt : TrackTables) (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    (trackElimProgram R).run (tt, nodes) = closeNodesKtT tt (eliminateKtT tt nodes) := rfl

end CutGraph

end SymPlGH.Record.Direct
