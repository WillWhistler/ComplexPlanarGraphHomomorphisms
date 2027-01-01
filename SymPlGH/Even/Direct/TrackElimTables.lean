module

public import SymPlGH.Even.Direct.Cut.CutGraph
public import SymPlGH.Even.Direct.Compile.CompileProgramElim

/-!
# The tracking elimination on tables

Lemmas 14.34 and 14.37 (Section 12): the instrumented elimination of a state reads the
decorated replay only through finitely many tables, one entry per port of a vertex: the number of runs of the port,
and at every reset read run (a run whose letter is a representative start whose label no node starts, Lemma 14.34) its
entering flag, its decorated letter and the exposed end at its first position (`TrackRuns`, `portRunsOf`), besides the
address of an empty word, the addresses of the ribbons and the number of steps (`TrackTables`, `tracksOf`). A cap reads
entries only at reset read runs, and these are among the representative starts, polynomially many, while the runs
themselves follow the letters of words whose expansion may be exponentially long (Lemma 14.23); so the tables keep
the reset read runs only.

* `readEntryKtT`, `capNodeKtT`, `fuseNodesKtT`, `capLoopKtT`, `elimStepKtT`, `eliminateKtT`, `closeNodesKtT`: the
  tracked moves with every lookup into the decorated replay replaced by a lookup into the tables, a cap reading its
  entries at the reset read runs of its entering port.
* `resetFlags_mate`: the two ports of a ribbon read the same reset runs, in opposite orders; `readEntryKt_unread`: so a
  cap has no entry at a run that is no reset read.
* `eliminateKt_tracks`: on nodes whose ports lie on ribbons of the vertices of the state, the tracked elimination is
  the elimination on the tables of the state; `finalKt_tracks`: so is the tracking elimination of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The tables -/

/-- **The runs of a port as the elimination reads them**: their number, and at every reset read run its index with
its entering flag, its decorated letter and the exposed end at its first position. -/
abbrev TrackRuns := ℕ × List (ℕ × (Bool × ((ℕ × ℕ × Bool) × CEnd)))

/-- **The tables of the tracking elimination** (Lemma 14.34): the address of an empty word, the address of the word of
every ribbon, the number of steps, and the runs of every port. -/
structure TrackTables where
  /-- The address of an empty word. -/
  e0 : ℕ
  /-- The address of the word of every ribbon. -/
  addr : List (ℕ × ℕ)
  /-- The number of steps of the elimination. -/
  steps : ℕ
  /-- The runs of every port. -/
  runs : List ((ℕ × Bool) × TrackRuns)

namespace TrackTables

variable (tt : TrackTables)

/-- The address of the word of a ribbon (`0` off the table). -/
abbrev addrOf : ℕ → ℕ := CompileProg.tableAddr tt.addr

/-- The runs of a port (no runs off the table). -/
def runsOf (q : ℕ × Bool) : TrackRuns := (tt.runs.lookup q).getD (0, [])

/-- The number of runs of a port. -/
def runCount (q : ℕ × Bool) : ℕ := (tt.runsOf q).1

/-- The indices of the read runs of a port. -/
def runReads (q : ℕ × Bool) : List ℕ := (tt.runsOf q).2.map Prod.fst

/-- The entry of a run of a port, when it is read. -/
def runEntry (q : ℕ × Bool) (j : ℕ) : Option (Bool × ((ℕ × ℕ × Bool) × CEnd)) := (tt.runsOf q).2.lookup j

/-- Whether a run of a port is read. -/
def runRead (q : ℕ × Bool) (j : ℕ) : Bool := (tt.runEntry q j).isSome

/-- The entry of a run of a port, a default entry when it is not read. -/
def runEntryD (q : ℕ × Bool) (j : ℕ) : Bool × ((ℕ × ℕ × Bool) × CEnd) :=
  (tt.runEntry q j).getD (false, ((0, 0, false), .term 0 0 0))

/-- The entering flag of a read run of a port. -/
def runEnters (q : ℕ × Bool) (j : ℕ) : Bool := (tt.runEntryD q j).1

/-- The decorated letter of a read run of a port. -/
def runLetter (q : ℕ × Bool) (j : ℕ) : ℕ × ℕ × Bool := (tt.runEntryD q j).2.1

/-- The exposed end at the first position of a read run of a port. -/
def runEnd (q : ℕ × Bool) (j : ℕ) : CEnd := (tt.runEntryD q j).2.2

end TrackTables

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)

/-- **The exposed end at the first position of a run of a port** (`runMember` without its prefix). -/
def runEndOf (p : MacroState) (q : ℕ × Bool) (j : ℕ) : CEnd :=
  match portVertex p q with
  | some vk => exposedEnd p vk.1 vk.2 (runStart Dd p q j)
  | none => .term 0 0 0

/-- The run member is the member at the end of the run. -/
theorem runMember_eq_runEndOf (p : MacroState) (q : ℕ × Bool) (j : ℕ) (P : AccTerm) :
    runMember Dd p q j P = .at (runEndOf Dd p q j) P := by
  unfold runMember runEndOf
  cases portVertex p q <;> rfl

/-- **The runs of a port of a state**: the number of its segments, and at every reset read run its entering flag, its
letter and the exposed end at its first position. -/
def portRunsOf (p : MacroState) (q : ℕ × Bool) : TrackRuns :=
  ((Dd.portSegs p q).length,
    ((List.range (Dd.portSegs p q).length).filter fun j => (Dd.resetFlags NT p q).getD j false).map fun j =>
      (j, ((Dd.entOf p q).getD j false, (runLetterW (Dd.segsOf p) q j, runEndOf Dd p q j))))

/-- The ribbons of the ports of the vertices of a state. -/
def trackRibs (p : MacroState) : List ℕ :=
  ((List.range p.1.2.2.length).flatMap fun v => (vertexAt p v).2).map Prod.fst

/-- The two ports of every ribbon of a port of a vertex. -/
def trackPorts (p : MacroState) : List (ℕ × Bool) := (trackRibs p).flatMap fun e => [(e, false), (e, true)]

/-- **The tables of the tracking elimination of a state** (Lemma 14.34): the address of the empty word appended to the
decorated program, the addresses of the ribbons of the ports, one step per ribbon of the state, and the runs of the two
ports of every ribbon of a port. -/
def tracksOf (p : MacroState) : TrackTables where
  e0 := (Dd.progOf p).length
  addr := (trackRibs p).map fun e => (e, Dd.addrOf p e)
  steps := p.1.ribbonNames.length
  runs := (trackPorts p).map fun q => (q, portRunsOf NT Dd p q)

end State

/-! ## The tracked moves on tables -/

section Moves

variable {L : ExactFieldPresentation} {R : RecordDatum L} (tt : TrackTables)

/-- **The read entry of the pair `i` of a cap** read off the tables, as `readEntryKt`. -/
def readEntryKtT (p' : ℕ × Bool) (x : NodeKt R) (i : ℕ) : Option (MemberRead × (ℕ × ℕ × Bool) × ℕ) :=
  let j := tt.runCount p' - 1 - i
  let cF := tt.runLetter (p'.1, !p'.2) i
  let cP := tt.runLetter p' j
  let mF := MemberRead.at (tt.runEnd (p'.1, !p'.2) i) (x.2.1.headD .one)
  let mP := MemberRead.at (tt.runEnd p' j) ((x.2.1.drop 1).headD .one)
  let en := tt.runEnters (p'.1, !p'.2) i
  if (if en then tt.runRead (p'.1, !p'.2) i else tt.runRead p' j) then
    (x.2.2.2.1.find? fun t => t.2.1 == if en then cF else cP).map fun t =>
      (if en then .ratio t.1 mF mP else .ratio t.1 mP mF, if en then cP else cF, t.2.2)
  else none

/-- **The tracked cap** of the first two ports `(p'.1, !p'.2)`, `p'` on the tables, as `capNodeKt`: the read entries
at the read runs of the entering port. -/
def capNodeKtT (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeKt R) : NodeKt R :=
  (capNode tt.e0 tt.addrOf p' row x.1, x.2.1.drop 2,
    x.2.2.1 ++ [(wordCount x.1, .ribCap (p'.1, !p'.2) (x.2.1.headD .one) p' ((x.2.1.drop 1).headD .one))],
    x.2.2.2.1 ++ (tt.runReads (p'.1, !p'.2)).filterMap (readEntryKtT tt p' x), x.2.2.2.2)

/-- The tracked fusion of two nodes along the ribbon `e` on the tables, as `fuseNodesKt`. -/
def fuseNodesKtT (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) : List (ℕ × Bool) × NodeKt R :=
  let x' := rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x
  let y' := rotKKt tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y
  let t := rotKKt tt.e0 tt.addrOf (x'.1.length - 1) (x'.1 ++ y'.1, tensorKt x'.2 y'.2)
  (t.1.drop 2, capNodeKtT tt (e, !b) (t.1.drop 2) t.2)

/-- The tracked cap of a loop at one node on the tables, as `capLoopKt`. -/
def capLoopKtT (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) : List (ℕ × Bool) × NodeKt R :=
  let x' := rotKKt tt.e0 tt.addrOf (x.1.idxOf (e, b)) x
  (x'.1.drop 2, capNodeKtT tt (e, !b) (x'.1.drop 2) x'.2)

/-- **One tracked step of the elimination on the tables**, as `elimStepKt`. -/
def elimStepKtT (nodes : List (List (ℕ × Bool) × NodeKt R)) : List (List (ℕ × Bool) × NodeKt R) :=
  match fuseSplit nodes with
  | some (q, x, y, rest) => fuseNodesKtT tt q.1 q.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (q, x, rest) => capLoopKtT tt q.1 q.2 x :: rest
    | none => nodes

/-- `k` tracked steps of the elimination on the tables. -/
def eliminateKtTN : ℕ → List (List (ℕ × Bool) × NodeKt R) → List (List (ℕ × Bool) × NodeKt R)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateKtTN k (elimStepKtT tt nodes)

/-- **The tracked elimination on the tables**: one step per step of the tables. -/
def eliminateKtT (nodes : List (List (ℕ × Bool) × NodeKt R)) : List (List (ℕ × Bool) × NodeKt R) :=
  eliminateKtTN tt tt.steps nodes

/-- The tracked closure on the tables: the tensor product of the remaining nodes. -/
def closeNodesKtT (nodes : List (List (ℕ × Bool) × NodeKt R)) : NodeKt R := closeNodesKt tt.e0 nodes

end Moves

/-! ## The moves read their addresses on the rows only -/

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} (e0 : ℕ) {addr addr' : ℕ → ℕ}

/-- The identity row depends only on the addresses of its ports. -/
theorem idRow_congr : ∀ {row : List (ℕ × Bool)}, (∀ q ∈ row, addr q.1 = addr' q.1) →
    (idRow e0 addr row : CExpr S) = idRow e0 addr' row
  | [], _ => rfl
  | q :: row, h => by
    simp only [idRow, portAt, h q List.mem_cons_self, idRow_congr fun r hr => h r (List.mem_cons_of_mem q hr)]

/-- Rotating a node depends only on the addresses of its ports. -/
theorem rotNodeKt_congr {q : ℕ × Bool} {row : List (ℕ × Bool)} (hq : addr q.1 = addr' q.1)
    (hrow : ∀ r ∈ row, addr r.1 = addr' r.1) (x : NodeKt R) :
    rotNodeKt e0 addr q row x = rotNodeKt e0 addr' q row x := by
  simp only [rotNodeKt, rotNode, portAt, hq, idRow_congr e0 hrow]

/-- The row of an iterated rotation has only ports of the original row. -/
theorem mem_rotKKt : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), ∀ q ∈ (rotKKt e0 addr k x).1, q ∈ x.1
  | 0, _, q, h => h
  | _ + 1, ([], c), q, h => h
  | k + 1, (r :: row, c), q, h => by
    rw [rotKKt] at h
    have := mem_rotKKt k _ q h
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h' | rfl
    · exact List.mem_cons_of_mem r h'
    · exact List.mem_cons_self

/-- Iterated rotation depends only on the addresses of the ports of the row. -/
theorem rotKKt_congr : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R), (∀ q ∈ x.1, addr q.1 = addr' q.1) →
    rotKKt e0 addr k x = rotKKt e0 addr' k x
  | 0, _, _ => rfl
  | _ + 1, ([], c), _ => rfl
  | k + 1, (r :: row, c), h => by
    have hrow : ∀ q ∈ row, addr q.1 = addr' q.1 := fun q hq => h q (List.mem_cons_of_mem r hq)
    rw [rotKKt, rotKKt, rotNodeKt_congr e0 (h r List.mem_cons_self) hrow]
    refine rotKKt_congr k _ fun q hq => ?_
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hrow q hq
    · exact h _ List.mem_cons_self

end Congr

/-! ## The elimination of a state is the elimination on its tables -/

section Tracks

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco)
  (p : MacroState)

/-- Looking up a member in a list of pairs with its image gives the image. -/
theorem lookup_map_pair {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (l : List α) (k : α), k ∈ l → (l.map fun a => (a, f a)).lookup k = some (f k)
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, k, h => by
    rw [List.map_cons, List.lookup]
    by_cases hk : k = a
    · subst hk
      simp
    · have hb : (k == a) = false := by simpa using hk
      rw [hb]
      exact lookup_map_pair f l k ((List.mem_cons.mp h).resolve_left hk)

/-- A filter keeping every element at which a partial map is defined keeps its values. -/
theorem filterMap_filter_of {α β : Type} (f : α → Option β) (g : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, g a = false → f a = none) → l.filterMap f = (l.filter g).filterMap f
  | [], _ => rfl
  | a :: l, h => by
    have ih := filterMap_filter_of f g l fun b hb => h b (List.mem_cons_of_mem a hb)
    by_cases hg : g a = true
    · simp only [List.filter_cons, hg, ↓reduceIte, List.filterMap_cons, ih]
    · have hf := h a List.mem_cons_self (by simpa using hg)
      simp only [List.filter_cons, hg, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hf, ih]

/-- A port at a tracked ribbon is a tracked port. -/
theorem mem_trackPorts {q : ℕ × Bool} (hq : q.1 ∈ trackRibs p) : q ∈ trackPorts p := by
  refine List.mem_flatMap.mpr ⟨q.1, hq, ?_⟩
  obtain ⟨e, b⟩ := q
  cases b <;> simp

/-- The addresses of the tracking tables at a tracked ribbon are the decoration addresses. -/
theorem tracksOf_addrOf {e : ℕ} (he : e ∈ trackRibs p) : (tracksOf NT Dd p).addrOf e = Dd.addrOf p e := by
  simp only [TrackTables.addrOf, CompileProg.tableAddr, tracksOf, lookup_map_pair _ _ _ he, Option.getD_some]

/-- The runs of the tracking tables at a tracked port are the port runs. -/
theorem tracksOf_runsOf {q : ℕ × Bool} (hq : q.1 ∈ trackRibs p) :
    (tracksOf NT Dd p).runsOf q = portRunsOf NT Dd p q := by
  simp only [TrackTables.runsOf, tracksOf, lookup_map_pair _ _ _ (mem_trackPorts p hq), Option.getD_some]

/-- The run count of the tracking tables at a tracked port is the number of port segments. -/
theorem tracksOf_runCount {q : ℕ × Bool} (hq : q.1 ∈ trackRibs p) :
    (tracksOf NT Dd p).runCount q = (Dd.portSegs p q).length := by
  rw [TrackTables.runCount, tracksOf_runsOf NT Dd p hq, portRunsOf]

/-- The run reads of the tracking tables at a tracked port are the segment indices whose reset flag
    is set. -/
theorem tracksOf_runReads {q : ℕ × Bool} (hq : q.1 ∈ trackRibs p) :
    (tracksOf NT Dd p).runReads q =
      (List.range (Dd.portSegs p q).length).filter fun j => (Dd.resetFlags NT p q).getD j false := by
  rw [TrackTables.runReads, tracksOf_runsOf NT Dd p hq, portRunsOf, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

/-- Looking up `j` in the graph of `f` over `l` gives `f j` when `j ∈ l` and nothing otherwise. -/
theorem lookup_map_fn {β : Type} (f : ℕ → β) : ∀ (l : List ℕ) (j : ℕ),
    (l.map fun i => (i, f i)).lookup j = if j ∈ l then some (f j) else none
  | [], j => by simp
  | i :: l, j => by
    rw [List.map_cons, List.lookup]
    by_cases hj : j = i
    · subst hj
      simp
    · have hb : (j == i) = false := by simpa using hj
      rw [hb, lookup_map_fn f l j]
      simp [hj]

/-- The run entry of the tracking tables at a tracked port and a segment index `j` is the entry
    flag, run letter and run end there when the reset flag at `j` is set, and `none` otherwise. -/
theorem tracksOf_runEntry {q : ℕ × Bool} (hq : q.1 ∈ trackRibs p) {j : ℕ} (hj : j < (Dd.portSegs p q).length) :
    (tracksOf NT Dd p).runEntry q j = if (Dd.resetFlags NT p q).getD j false then
      some ((Dd.entOf p q).getD j false, (runLetterW (Dd.segsOf p) q j, runEndOf Dd p q j)) else none := by
  rw [TrackTables.runEntry, tracksOf_runsOf NT Dd p hq, portRunsOf]
  dsimp only
  rw [lookup_map_fn]
  simp [List.mem_filter, hj]

/-- **The two ports of a ribbon read the same reset runs, in opposite orders**: a reset run reads only its place on
the ribbon and the label there. -/
theorem resetFlags_mate (p' : ℕ × Bool) {i : ℕ} (hi : i < (Dd.portSegs p (p'.1, !p'.2)).length) :
    (Dd.resetFlags NT p p').getD ((Dd.portSegs p p').length - 1 - i) false =
      (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false := by
  have hn := ReplayDeco.length_portSegs Dd p p'
  have hm := ReplayDeco.length_portSegs Dd p (p'.1, !p'.2)
  obtain ⟨e, b⟩ := p'
  dsimp only at hn hm hi ⊢
  have hiN : i < (Dd.segsAt p (Dd.addrOf p e)).length := by rw [← hm]; exact hi
  refine Bool.eq_iff_iff.mpr ?_
  rw [Dd.resetFlags_getD, Dd.resetFlags_getD, hn, hm]
  unfold ReplayDeco.resetRun ReplayDeco.readRun
  dsimp only
  cases b
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    constructor <;> rintro ⟨-, h⟩ <;> exact ⟨by omega, h⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show (Dd.segsAt p (Dd.addrOf p e)).length - 1 - ((Dd.segsAt p (Dd.addrOf p e)).length - 1 - i) = i by omega]
    constructor <;> rintro ⟨-, h⟩ <;> exact ⟨by omega, h⟩

/-- **A cap has no entry at a run that is no reset read.** -/
theorem readEntryKt_unread (p' : ℕ × Bool) (x : NodeKt R) {i : ℕ}
    (hi : i < (Dd.portSegs p (p'.1, !p'.2)).length) (hr : (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false = false) :
    readEntryKt NT Dd p p' x i = none := by
  have hm := resetFlags_mate NT Dd p p' hi
  unfold readEntryKt
  dsimp only
  rw [hm, hr]
  simp

/-- Reading an entry from the decoration agrees with reading it from the tracking tables. -/
theorem readEntryKt_tracks {p' : ℕ × Bool} (hp' : p'.1 ∈ trackRibs p) (x : NodeKt R) {i : ℕ}
    (hi : i < (Dd.portSegs p (p'.1, !p'.2)).length) (hr : (Dd.resetFlags NT p (p'.1, !p'.2)).getD i false = true) :
    readEntryKt NT Dd p p' x i = readEntryKtT (tracksOf NT Dd p) p' x i := by
  have hm : (p'.1, !p'.2).1 ∈ trackRibs p := hp'
  have hn : (Dd.portSegs p p').length = (Dd.portSegs p (p'.1, !p'.2)).length := by
    rw [ReplayDeco.length_portSegs, ReplayDeco.length_portSegs]
  have hj : (Dd.portSegs p p').length - 1 - i < (Dd.portSegs p p').length := by omega
  have hrj : (Dd.resetFlags NT p p').getD ((Dd.portSegs p p').length - 1 - i) false = true := by
    rw [resetFlags_mate NT Dd p p' hi, hr]
  have eF := tracksOf_runEntry NT Dd p hm hi
  have eP := tracksOf_runEntry NT Dd p hp' hj
  simp only [hr, hrj, ↓reduceIte] at eF eP
  simp only [readEntryKt, readEntryKtT, runMember_eq_runEndOf, capEnters, tracksOf_runCount NT Dd p hp',
    TrackTables.runLetter, TrackTables.runEnd, TrackTables.runEnters, TrackTables.runRead, TrackTables.runEntryD,
    eF, eP, hr, hrj, Option.getD_some, Option.isSome_some, ite_self, ↓reduceIte]
  rfl

/-- Capping from the decoration agrees with capping at the tracking tables. -/
theorem capNodeKt_tracks {p' : ℕ × Bool} (hp' : p'.1 ∈ trackRibs p) {row : List (ℕ × Bool)}
    (hrow : ∀ q ∈ row, q.1 ∈ trackRibs p) (x : NodeKt R) :
    capNodeKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) p' row x = capNodeKtT (tracksOf NT Dd p) p' row x := by
  have hm : (p'.1, !p'.2).1 ∈ trackRibs p := hp'
  have hc : capNode (Dd.progOf p).length (Dd.addrOf p) p' row x.1 =
      capNode (tracksOf NT Dd p).e0 (tracksOf NT Dd p).addrOf p' row x.1 := by
    show _ = capNode (Dd.progOf p).length (tracksOf NT Dd p).addrOf p' row x.1
    simp only [capNode, portAt, tracksOf_addrOf NT Dd p hp',
      idRow_congr (Dd.progOf p).length fun q hq => (tracksOf_addrOf NT Dd p (hrow q hq)).symm]
  have hr : (List.range (Dd.portSegs p (p'.1, !p'.2)).length).filterMap (readEntryKt NT Dd p p' x) =
      ((tracksOf NT Dd p).runReads (p'.1, !p'.2)).filterMap (readEntryKtT (tracksOf NT Dd p) p' x) := by
    rw [tracksOf_runReads NT Dd p hm, filterMap_filter_of _ (fun j => (Dd.resetFlags NT p (p'.1, !p'.2)).getD j false) _
      (fun i hi hg => readEntryKt_unread NT Dd p p' x (List.mem_range.mp hi) hg)]
    refine List.filterMap_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := List.mem_filter.mp hi
    exact readEntryKt_tracks NT Dd p hp' x (List.mem_range.mp hi1) (by simpa using hi2)
  simp only [capNodeKt, capNodeKtT, hc, hr]

/-- Fusion from the decoration agrees with fusion at the tracking tables. -/
theorem fuseNodesKt_tracks {e : ℕ} {b : Bool} (he : e ∈ trackRibs p) (x y : List (ℕ × Bool) × NodeKt R)
    (hx : ∀ q ∈ x.1, q.1 ∈ trackRibs p) (hy : ∀ q ∈ y.1, q.1 ∈ trackRibs p) :
    fuseNodesKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) e b x y = fuseNodesKtT (tracksOf NT Dd p) e b x y := by
  have ha : ∀ (k : ℕ) (z : List (ℕ × Bool) × NodeKt R), (∀ q ∈ z.1, q.1 ∈ trackRibs p) →
      rotKKt (Dd.progOf p).length (Dd.addrOf p) k z = rotKKt (Dd.progOf p).length (tracksOf NT Dd p).addrOf k z :=
    fun k z hz => rotKKt_congr _ k z fun q hq => (tracksOf_addrOf NT Dd p (hz q hq)).symm
  set x' := rotKKt (Dd.progOf p).length (tracksOf NT Dd p).addrOf (x.1.idxOf (e, b) + 1) x with hx'
  set y' := rotKKt (Dd.progOf p).length (tracksOf NT Dd p).addrOf (y.1.idxOf (e, !b)) y with hy'
  have hz : ∀ q ∈ x'.1 ++ y'.1, q.1 ∈ trackRibs p := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hx q (mem_rotKKt _ _ _ q hq)
    · exact hy q (mem_rotKKt _ _ _ q hq)
  set t := rotKKt (Dd.progOf p).length (tracksOf NT Dd p).addrOf (x'.1.length - 1) (x'.1 ++ y'.1, tensorKt x'.2 y'.2)
    with ht
  have hrow : ∀ q ∈ t.1.drop 2, q.1 ∈ trackRibs p := fun q hq => hz q (mem_rotKKt _ _ _ q (List.mem_of_mem_drop hq))
  have lhs : fuseNodesKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) e b x y =
      (t.1.drop 2, capNodeKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) (e, !b) (t.1.drop 2) t.2) := by
    simp only [fuseNodesKt, ha _ x hx, ha _ y hy, ← hx', ← hy', ha _ (x'.1 ++ y'.1, tensorKt x'.2 y'.2) hz, ← ht]
  rw [lhs, capNodeKt_tracks NT Dd p he hrow]
  rfl

/-- Capping a loop from the decoration agrees with capping a loop at the tracking tables. -/
theorem capLoopKt_tracks {e : ℕ} {b : Bool} (he : e ∈ trackRibs p) (x : List (ℕ × Bool) × NodeKt R)
    (hx : ∀ q ∈ x.1, q.1 ∈ trackRibs p) :
    capLoopKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) e b x = capLoopKtT (tracksOf NT Dd p) e b x := by
  set x' := rotKKt (Dd.progOf p).length (tracksOf NT Dd p).addrOf (x.1.idxOf (e, b)) x with hx'
  have hrow : ∀ q ∈ x'.1.drop 2, q.1 ∈ trackRibs p :=
    fun q hq => hx q (mem_rotKKt _ _ _ q (List.mem_of_mem_drop hq))
  have lhs : capLoopKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) e b x =
      (x'.1.drop 2, capNodeKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) (e, !b) (x'.1.drop 2) x'.2) := by
    simp only [capLoopKt, rotKKt_congr _ _ x fun q hq => (tracksOf_addrOf NT Dd p (hx q hq)).symm, ← hx']
  rw [lhs, capNodeKt_tracks NT Dd p he hrow]
  rfl

/-- An elimination step from the decoration agrees with one at the tracking tables. -/
theorem elimStepKt_tracks (nodes : List (List (ℕ × Bool) × NodeKt R)) (h : ∀ x ∈ nodes, ∀ q ∈ x.1, q.1 ∈ trackRibs p) :
    elimStepKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) nodes = elimStepKtT (tracksOf NT Dd p) nodes := by
  unfold elimStepKt elimStepKtT
  cases hf : fuseSplit nodes with
  | some r =>
    obtain ⟨q, x, y, rest⟩ := r
    obtain ⟨hperm, hq, -⟩ := fuseSplit_spec hf
    have hx := h x (hperm.symm.subset List.mem_cons_self)
    have hy := h y (hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only
    rw [fuseNodesKt_tracks NT Dd p (hx q hq) x y hx hy]
  | none =>
    simp only
    cases hc : capSplit nodes with
    | some r =>
      obtain ⟨q, x, rest⟩ := r
      obtain ⟨hperm, hq, -⟩ := capSplit_spec hc
      have hx := h x (hperm.symm.subset List.mem_cons_self)
      simp only
      rw [capLoopKt_tracks NT Dd p (hx q hq) x hx]
    | none => rfl

/-- The ports of the rows after a step on tables are ports of the rows before it. -/
theorem elimStepKtT_ports (tt : TrackTables) (nodes : List (List (ℕ × Bool) × NodeKt R)) :
    ∀ z ∈ elimStepKtT tt nodes, ∀ q ∈ z.1, ∃ x ∈ nodes, q ∈ x.1 := by
  unfold elimStepKtT
  cases hf : fuseSplit nodes with
  | some r =>
    obtain ⟨q₀, x, y, rest⟩ := r
    obtain ⟨hperm, -, -⟩ := fuseSplit_spec hf
    intro z hz q hq
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · simp only [fuseNodesKtT] at hq
      have h1 := mem_rotKKt _ _ _ q (List.mem_of_mem_drop hq)
      rcases List.mem_append.mp h1 with h2 | h2
      · exact ⟨x, hperm.symm.subset List.mem_cons_self, mem_rotKKt _ _ _ q h2⟩
      · exact ⟨y, hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self), mem_rotKKt _ _ _ q h2⟩
    · exact ⟨z, hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)), hq⟩
  | none =>
    cases hc : capSplit nodes with
    | some r =>
      obtain ⟨q₀, x, rest⟩ := r
      obtain ⟨hperm, -, -⟩ := capSplit_spec hc
      intro z hz q hq
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · simp only [capLoopKtT] at hq
        exact ⟨x, hperm.symm.subset List.mem_cons_self, mem_rotKKt _ _ _ q (List.mem_of_mem_drop hq)⟩
      · exact ⟨z, hperm.symm.subset (List.mem_cons_of_mem _ hz), hq⟩
    | none => exact fun z hz q hq => ⟨z, hz, hq⟩

/-- The elimination from the decoration agrees with the elimination at the tracking tables. -/
theorem eliminateKt_tracksN : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeKt R)),
    (∀ x ∈ nodes, ∀ q ∈ x.1, q.1 ∈ trackRibs p) →
    eliminateKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) k nodes = eliminateKtTN (tracksOf NT Dd p) k nodes
  | 0, _, _ => rfl
  | k + 1, nodes, h => by
    rw [eliminateKt, eliminateKtTN, elimStepKt_tracks NT Dd p nodes h]
    refine eliminateKt_tracksN k _ fun z hz q hq => ?_
    obtain ⟨x, hx, hqx⟩ := elimStepKtT_ports _ nodes z hz q hq
    exact h x hx q hqx

/-- **The tracked elimination of a state is the elimination on its tables**, on nodes whose ports lie on ribbons of
ports of the vertices of the state. -/
theorem eliminateKt_tracks (nodes : List (List (ℕ × Bool) × NodeKt R))
    (h : ∀ x ∈ nodes, ∀ q ∈ x.1, q.1 ∈ trackRibs p) :
    eliminateKt NT Dd p (Dd.progOf p).length (Dd.addrOf p) p.1.ribbonNames.length nodes =
      eliminateKtT (tracksOf NT Dd p) nodes :=
  eliminateKt_tracksN NT Dd p _ nodes h

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (T : ReplayTable K)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

/-- The ports of the tracked nodes are at tracked ribbons. -/
theorem trackNodes_ports : ∀ x ∈ trackNodes X NT T Dd hpos transportLabel coreOf rail p, ∀ q ∈ x.1,
    q.1 ∈ trackRibs p := by
  intro x hx q hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨q, List.mem_flatMap.mpr ⟨v, hv, hq⟩, rfl⟩

/-- **The tracking elimination of a state on its tables** (Lemma 14.34): the closure of the elimination on the tables of
the state of its tracked nodes. -/
theorem finalKt_tracks :
    finalKt X NT T Dd hpos transportLabel coreOf rail p =
      closeNodesKtT (tracksOf NT Dd p)
        (eliminateKtT (tracksOf NT Dd p) (trackNodes X NT T Dd hpos transportLabel coreOf rail p)) := by
  rw [finalKt, eliminateKt_tracks NT Dd p _ (trackNodes_ports NT Dd p X T hpos transportLabel coreOf rail)]
  rfl

end Tracks

end CutGraph

end SymPlGH.Record.Direct
