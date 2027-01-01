module

public import SymPlGH.Even.Direct.NodeDecoState
public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble
public import SymPlGH.Even.Direct.LabelSorts
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds
public import SymPlGH.Even.Direct.StemBundle

/-!
# The stored segments and the node-local members of the replay

Lemmas 14.34 and 14.37 (each stored word
is a list of segments, each referencing a ribbon interval forward or in reversed dual order, or starting a fresh letter;
at a join the two lists are concatenated, at a turn reversed and dualized, at a passage each segment is decorated).

`ReplayDeco` is the data of the decorated replay at every state: the labelled word program of the state (`progOf`),
the addresses of its ribbons (`addrOf`) and of the words of its owner recipes (`raOf`), the stored segments of every
address (`segsAt`, segments `(address, orientation, direction, rank)`), and the members of the segments relative to a
node (`decoLocal`): a group term in the variables of the node expression and the frames of the entering runs of the
node. From these, the segment pairs of a ribbon (`segsOf`), the entering flags of the runs of a port (`entOf`) and
their ranks (`rrOf`); the two ends of a ribbon see the same segments in reverse order, with opposite entering flags and
equal ranks (`entOf_dual`, `rrOf_dual`, `length_entOf`).

The statements of the decorated replay at a state, each the form taken by the theorems on the nodes of a terminal state
(the members of a node in order, `nodes_stateOK_deco`; the ranks, `nodes_rank_deco`; the start variables,
`positionsCarried_of_compat`):

* `RibbonSegs`: the decorated word of every ribbon at a port is the concatenation of the decorated words of its
  segments;
* `OwnerSegs`: every owner recipe is typed by segments over labelled words, from the empty word to its ports;
* `DecoThreadInAt`, `DecoThread`: the members threaded through every owner recipe, from the members of its creators, are
  the members of the segments at the inputs of its read caps and tables, and of the segments of its ports;
* `DecoDual`: at every read cap a strand keeps its member;
* `DecoEnterFrame`: an entering segment at a port is the frame of its run, except at a reset read (`resetRun`);
* `DecoReadStart`: the entering segment of a reset read has the unit as member (the read starts its strand anew);
* `DecoReadEnd`: the segment of the letter of every strand start enters at the port where its reader sits;
* `DecoReadRuns`: every entering run holding the letter of a representative start (`readFlags`) is one letter without
  decoration, read by the reader of that start at its port, at its place in the word of the port;
* `DecoCouponFresh`: a leaving segment of a coupon node has the unit as member (its letters start their strands);
* `DecoTable`: at every table of an owner recipe, every output segment with a source carries the member of its source
  segment (an input segment, or the other end of a bend among the output segments);
* `SegsPassage_frames`: the frames of the member of a leaving segment are entering runs of the node of smaller rank;
* `NodeStartLabelsDistinct`: the letters at which the nodes start strands carry distinct labels: the leaving letters of
  the coupon nodes, and the leaving output letters of the occurrences and of the table starts of the owner recipes
  (`recipeCouponStarts`);
* `ReadLabelsDistinct`: the letters of the strand-start pieces carry distinct labels (every strand is read once);
* `NodeStarted`: a label is started by a node when a letter at which a node starts a strand carries it
  (`startLetters`: the leaving letters of a coupon node, and at an owner the output letters of its occurrences, the
  read inputs and the fresh outputs of its tables leaving them, and the letters of its cuts); the read of any other
  label starts its strand anew (`resetRun`, `resetFlags`);
* `DecoOccFresh`, `DecoTableFresh`: the leaving output segments of an occurrence of a recipe, and the leaving output
  segments of a table without a source segment, have the unit as member (their letters start their strands);
* `DecoCutFresh`: the segment of the letter of every cut of a word of an owner recipe has the unit as member (the cut
  starts its circle);
* `DecoPlain`: the labelled program has no decoration nodes, so every member is carried by the segments (then no
  letter carries a decoration, `decos_nil_decoWordAt`, in particular the leaving letters of a coupon node,
  `couponFresh_of_plain`, and the output letters of an occurrence and the table starts of a recipe, `occFresh_of_plain`,
  `tableFresh_of_plain`);
* `LabelSorts`: every letter of the labelled program has the sort of its label;
* `StripNode`: the far word of an island strip is a run of segments before the source and its dual after it;
* `CoreLetterSegs`: the words of the units and splits of the enlarged COPY are one letter per segment, and the source of
  an enlarged leaf is its target between two segments;
* `TransportSegs`: a transport carries the travelling word followed by one segment of the current to one segment of the
  new current followed by the same travelling word;
* `JunctionThrough`: at a grouping junction the runs of a segment of its word and of its dual have opposite directions,
  a consequence of `OwnerSegs` (`junctionThrough_of_ownerSegs`).

`ReplayDecoLaws` bundles them at a state.

A strand has one start (Lemma 14.34). An output of an occurrence or of a table starts the
strand of its segment only when the segment leaves the table; a strand may run between two outputs, as the strands of
the vacuum word of a completed owner run from the output of the coupon through the cap of the vacuum word to the outputs
of the vacua (Lemma 14.36: the entering end reads the frame substituted at the cap that joins the
ends). Every strand is read once, at its first
position in the drawing (`labelStarts`). At the read of a label that a node starts (`NodeStarted`) the strand runs on
through the read as one chain from its start (Lemma 14.34: one start is chosen and its
slot transported, every further start equals the transported slot): the entering segment there is the frame of its run
(`DecoEnterFrame`), and the value read is the position arriving at the read. At the read of any other label
(`resetRun`) the read splits the strand: its entering end starts anew from the read (`DecoReadStart`), and the position
arriving at the read equals the value read there (Lemma 14.36). So the node starts and the reads are distinct among
themselves, not from each other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The keys of the dual segments are the dual keys, reversed. -/
theorem map_segKey_dualSegs (l : List (ℕ × Bool × Bool × ℕ)) :
    (dualSegs l).map segKey = ((l.map segKey).map fun k => (k.1, !k.2.1, !k.2.2)).reverse := by
  simp [dualSegs, segKey, List.map_reverse, List.map_map, Function.comp_def]

/-- The keys of the segments of a port read the keys of the segments of its ribbon. -/
theorem map_segKey_portSegsAt {s₁ s₂ : ℕ → List (ℕ × Bool × Bool × ℕ)} {addr : ℕ → ℕ} (q : ℕ × Bool)
    (h : (s₁ (addr q.1)).map segKey = (s₂ (addr q.1)).map segKey) :
    (portSegsAt s₁ addr q).map segKey = (portSegsAt s₂ addr q).map segKey := by
  unfold portSegsAt
  split_ifs
  · rw [map_segKey_dualSegs, map_segKey_dualSegs, h]
  · exact h

/-- **The data of the decorated replay** (for Lemma 9.14): at every state, the labelled word program, the
addresses of the ribbons and of the recipe words, the cuts of the cap words (the index of the letter of each cut and the
addresses of its prefix, letter and suffix), the stored segments of every address and the members of the segments
relative to a node. -/
structure ReplayDeco where
  progOf : MacroState → DecoProgram
  addrOf : MacroState → ℕ → ℕ
  raOf : MacroState → ℕ → ℕ
  cutsAt : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ)
  decoLocal : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm

namespace ReplayDeco

variable (Dd : ReplayDeco)

/-- The labelled word program of the compilation at a state: the program of the state cut at its strand starts. -/
abbrev prog (p : MacroState) : DecoProgram := compressDeco Dd.progOf Dd.addrOf p

/-- The word program of the compiled expression at a state. -/
abbrev words (p : MacroState) : WordProgram := compressWords Dd.progOf Dd.addrOf p

/-- The segments of a port `(e, b)`: those of the ribbon `e`, dualized when `b = true`. -/
abbrev portSegs (p : MacroState) (q : ℕ × Bool) : List (ℕ × Bool × Bool × ℕ) := portSegsAt (Dd.segsAt p) (Dd.addrOf p) q

/-- The address and orientation of every segment of a ribbon. -/
def segsOf (p : MacroState) (e : ℕ) : List (ℕ × Bool) := segPairs (Dd.segsAt p (Dd.addrOf p e))

/-- **The entering flags of the runs of a port**: a run enters the node when the direction of its segment, read at the
port, is `false`. -/
def entOf (p : MacroState) (q : ℕ × Bool) : List Bool := (Dd.portSegs p q).map fun s => !s.2.2.1

/-- **The rank of a run of a port**: the rank of its segment. -/
def rrOf (p : MacroState) (q : ℕ × Bool) (i : ℕ) : ℕ := (((Dd.portSegs p q)[i]?).map fun s => s.2.2.2).getD 0

/-- The members of the segments relative to a node. -/
abbrev memOf (p : MacroState) (v : MacroVertex) : ℕ × Bool × Bool × ℕ → AccTerm := Dd.decoLocal p v

/-- The segments of a ribbon are the pairs of its stored segments. -/
theorem segsOf_eq (p : MacroState) (e : ℕ) : Dd.segsOf p e = segPairs (Dd.segsAt p (Dd.addrOf p e)) := rfl

/-- The entry flags of a port are the negated flags of its segments. -/
theorem entOf_eq (p : MacroState) (q : ℕ × Bool) :
    Dd.entOf p q = (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).map fun s => !s.2.2.1 := rfl

/-- The port segments have the length of the stored segments. -/
theorem length_portSegs (p : MacroState) (q : ℕ × Bool) :
    (Dd.portSegs p q).length = (Dd.segsAt p (Dd.addrOf p q.1)).length := by
  unfold portSegs portSegsAt
  split_ifs <;> simp [dualSegs]

/-- **The entering flags have one entry per segment.** -/
theorem length_entOf (p : MacroState) (q : ℕ × Bool) : (Dd.entOf p q).length = (Dd.segsOf p q.1).length := by
  simp [entOf, segsOf, segPairs, Dd.length_portSegs p q]

/-- The port segments in the flipped orientation are the mirrored dual segments. -/
theorem portSegs_dual (p : MacroState) (e : ℕ) (b : Bool) : ∀ i < (Dd.segsAt p (Dd.addrOf p e)).length,
    (Dd.portSegs p (e, b))[(Dd.segsAt p (Dd.addrOf p e)).length - 1 - i]? =
      ((Dd.portSegs p (e, !b))[i]?).map fun s => (s.1, !s.2.1, !s.2.2.1, s.2.2.2) := by
  intro i hi
  generalize hl : Dd.segsAt p (Dd.addrOf p e) = l at hi ⊢
  have hidx : l.length - 1 - i < l.length := by omega
  have hf : ∀ s : ℕ × Bool × Bool × ℕ, (s.1, !(s.1, !s.2.1, !s.2.2.1, s.2.2.2).2.1,
      !(s.1, !s.2.1, !s.2.2.1, s.2.2.2).2.2.1, (s.1, !s.2.1, !s.2.2.1, s.2.2.2).2.2.2) = s := fun s => by simp
  cases b
  · show (if false = true then dualSegs (Dd.segsAt p (Dd.addrOf p e))
          else Dd.segsAt p (Dd.addrOf p e))[l.length - 1 - i]? =
      ((if true = true then dualSegs (Dd.segsAt p (Dd.addrOf p e)) else Dd.segsAt p (Dd.addrOf p e))[i]?).map
        fun s => (s.1, !s.2.1, !s.2.2.1, s.2.2.2)
    simp only [Bool.false_eq_true, ↓reduceIte, hl, dualSegs]
    rw [List.getElem?_reverse (by simpa using hi), List.getElem?_map, List.length_map, List.getElem?_eq_getElem hidx]
    simp only [Option.map_some, hf]
  · show (if true = true then dualSegs (Dd.segsAt p (Dd.addrOf p e))
          else Dd.segsAt p (Dd.addrOf p e))[l.length - 1 - i]? =
      ((if false = true then dualSegs (Dd.segsAt p (Dd.addrOf p e)) else Dd.segsAt p (Dd.addrOf p e))[i]?).map
        fun s => (s.1, !s.2.1, !s.2.2.1, s.2.2.2)
    simp only [Bool.false_eq_true, ↓reduceIte, hl, dualSegs]
    rw [List.getElem?_reverse (by simpa using hidx), List.getElem?_map, List.length_map,
      show l.length - 1 - (l.length - 1 - i) = i by omega]

/-- **The two ends of a ribbon have opposite entering flags** at the same segment, read in opposite orders (the
hypothesis `mE` of `agreeAll_terminal` and `liveCarried_text`). -/
theorem entOf_dual (p : MacroState) (e : ℕ) (b : Bool) : ∀ i < (Dd.segsOf p e).length,
    (Dd.entOf p (e, b)).getD ((Dd.segsOf p e).length - 1 - i) false = !(Dd.entOf p (e, !b)).getD i false := by
  intro i hi
  have hi' : i < (Dd.segsAt p (Dd.addrOf p e)).length := by simpa [segsOf, segPairs] using hi
  have hlen : (Dd.segsOf p e).length = (Dd.segsAt p (Dd.addrOf p e)).length := by simp [segsOf, segPairs]
  rw [hlen]
  have h := Dd.portSegs_dual p e b i hi'
  have hi2 : i < (Dd.portSegs p (e, !b)).length := by rw [Dd.length_portSegs]; exact hi'
  rw [List.getElem?_eq_getElem hi2] at h
  simp only [entOf, List.getD_eq_getElem?_getD, List.getElem?_map, h, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.getD_some]

/-- **The two ends of a ribbon have equal ranks** at the same segment, read in opposite orders (the hypothesis `mR`
of `agreeAll_terminal` and `liveCarried_text`). -/
theorem rrOf_dual (p : MacroState) (e : ℕ) (b : Bool) : ∀ i < (Dd.segsOf p e).length,
    Dd.rrOf p (e, b) ((Dd.segsOf p e).length - 1 - i) = Dd.rrOf p (e, !b) i := by
  intro i hi
  have hi' : i < (Dd.segsAt p (Dd.addrOf p e)).length := by simpa [segsOf, segPairs] using hi
  have hlen : (Dd.segsOf p e).length = (Dd.segsAt p (Dd.addrOf p e)).length := by simp [segsOf, segPairs]
  rw [hlen]
  unfold rrOf
  rw [Dd.portSegs_dual p e b i hi']
  cases (Dd.portSegs p (e, !b))[i]? <;> rfl

/-! ## The statements of the decorated replay at a state -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
  (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)

/-- **The ribbons carry their segments** (Lemma 14.34): at every port of every node, the decorated word of the ribbon is
the concatenation of the decorated words of its segments. -/
def RibbonSegs (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ q ∈ v.2, segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)

/-- **The owner recipes are typed by segments** (Lemma 14.34): every owner recipe is typed by segments over labelled
words, has no source segment, and its target segments are the segments of its ports, by address, orientation and
direction. -/
def OwnerSegs (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
    WordsOK NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.prog p)
        X carries recipe ∧
      recipe.segSrc (Dd.segsAt p) (Dd.raOf p) = [] ∧
      (recipe.segTgt (Dd.segsAt p) (Dd.raOf p)).map segKey = (v.2.flatMap (Dd.portSegs p)).map segKey

/-- **The members threaded to the consumers of every owner recipe are the members of their
segments** (Lemma 14.34): at every table, and at every read cap off the rails `rail`, the dual half
off the cuts, in value. -/
def DecoThreadInAt (rail : Letter → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
    DecoThreadIn NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (Dd.memOf p v) (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) rail recipe 0 0 []

/-- **The members threaded through every owner recipe to its ports are the members of the port segments**
(Lemma 14.34: positions unchanged through continuations, moved by the list across a branch of the reference), at every
value of the leaves and of the frames in every group. -/
def DecoThread (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
    (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v)
      (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf p v) recipe 0 0 []).map
        (AccTerm.eval leaf fr) =
    ((v.2.flatMap (Dd.portSegs p)).map (Dd.memOf p v)).map (AccTerm.eval leaf fr)

/-- **A strand passing a read cap keeps its member** (Lemma 14.34): at every read cap of every owner
recipe, off the rails
`rail` and off the cuts. -/
def DecoDual (rail : Letter → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
    CapsDual (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p v) rail recipe

/-- **The run of a read start** (Lemma 14.34): the run `i` of the port `q` holds the letter of a representative start,
at its position in the word of the ribbon. -/
def readRun (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Prop :=
  (q.1, if q.2 then (Dd.segsAt p (Dd.addrOf p q.1)).length - 1 - i else i) ∈ labelStarts p

/-- **The run of a read letter enters at the port of its reader** (Lemma 14.34): the segment of the
letter of every strand
start, at the port where its reader sits, is entering. -/
def DecoReadEnd (p : MacroState) : Prop :=
  ∀ st ∈ startPieces Dd.progOf Dd.addrOf p, ∀ s,
    (Dd.portSegs p (readPort (readEnd (Dd.prog p)) st))[if readEnd (Dd.prog p) st.2.2.1 then
      (Dd.segsAt p (Dd.addrOf p st.1.1)).length - 1 - st.1.2 else st.1.2]? = some s → s.2.2.1 = false

/-- **The read flags of the runs of a port** (Lemma 14.34): the runs holding the letter of a representative start. -/
def readFlags (p : MacroState) (q : ℕ × Bool) : List Bool :=
  (List.range (Dd.portSegs p q).length).map fun i =>
    decide ((q.1, if q.2 then (Dd.segsAt p (Dd.addrOf p q.1)).length - 1 - i else i) ∈ labelStarts p)

/-- A read flag is set exactly at a read run of the port. -/
theorem readFlags_getD (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    (Dd.readFlags p q).getD i false = true ↔ i < (Dd.portSegs p q).length ∧ Dd.readRun p q i := by
  unfold readFlags readRun
  by_cases hi : i < (Dd.portSegs p q).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp [hi]

/-- **The entering read runs are read** (Lemma 14.34): at every node, every entering run holding the letter of a
representative start is one letter without decoration, read by the reader of that start at the port of the run, at its
place in the word of the port. -/
def DecoReadRuns (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ReadRunsRead (Dd.prog p) (Dd.segsAt p) (Dd.addrOf p) (Dd.words p) (readEnd (Dd.prog p)) (Dd.entOf p)
    (Dd.readFlags p) (startPieces Dd.progOf Dd.addrOf p) v.2

/-- **A coupon node starts the strands of its leaving segments** (Lemma 14.34): their members are the unit, in every
group. -/
def DecoCouponFresh (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, v.2[k]? = some q →
    (Dd.portSegs p q)[i]? = some s → s.2.2.1 = true → ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
      (Dd.memOf p v s).eval leaf fr = 1

section Tables

variable (R) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (mem : ℕ × Bool × Bool × ℕ → AccTerm)

/-- **The tables of a recipe carry the members of their sources** (Lemma 14.34: gates, host passages, transports and
junctions carry the list `1`): at every table `l` between the words at `s` and `t`, the output segment `j` with a source
`tableSrc l (ra s) (ra t) j = some i` carries the member of the segment `i` among the input segments followed by the
output segments (an output segment as source: the other end of a bend inside the table). -/
def TablesSrc : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => NT.listOne l = true → ∀ j < (segs (ra t)).length, ∀ i, tableSrc l (ra s) (ra t) j = some i →
      ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G), (mem ((segs (ra t)).getD j (0, false, false, 0))).eval leaf fr =
        (mem ((segs (ra s) ++ segs (ra t)).getD i (0, false, false, 0))).eval leaf fr
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => TablesSrc f ∧ TablesSrc g
  | .tensor f g => TablesSrc f ∧ TablesSrc g

end Tables

variable (R) in
/-- **The tables of every owner carry the members of their inputs** (Lemma 14.34), with the source of every output
segment of a table given by `tableSrc`. -/
def DecoTable (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
    TablesSrc R NT tableSrc (Dd.raOf p) (Dd.segsAt p) (Dd.memOf p v) recipe

/-- **The frames of a leaving member are entering runs of smaller rank** (Lemmas 14.23 and 14.34: the rank of a segment
is its distance in passages from the starts of its strands). -/
def SegsPassage_frames (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ (k : ℕ) (q : ℕ × Bool), v.2[k]? = some q → ∀ (i : ℕ) s, (Dd.portSegs p q)[i]? = some s →
    s.2.2.1 = true → ∀ j ∈ AccTerm.frames (Dd.memOf p v s), ∃ k' q' i', v.2[k']? = some q' ∧
      i' < (Dd.segsOf p q'.1).length ∧ j = runIndex (Dd.segsOf p) v.2 k' i' ∧ (Dd.entOf p q').getD i' false = true ∧
        Dd.rrOf p q' i' < Dd.rrOf p q i

section Starts

variable (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The output segment `j` of a coupon `(l, s, t)` of a recipe. -/
def outSeg (p : MacroState) (c : ℕ × ℕ × ℕ) (j : ℕ) : ℕ × Bool × Bool × ℕ :=
  (Dd.segsAt p (Dd.raOf p c.2.2)).getD j (0, false, false, 0)

/-- The output segments of a table `(l, s, t)` of a recipe that start their strands: those without a source segment,
leaving the table. -/
def tableStarts (p : MacroState) (c : ℕ × ℕ × ℕ) : List ℕ :=
  (List.range (Dd.segsAt p (Dd.raOf p c.2.2)).length).filter fun j =>
    (tableSrc c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j).isNone && (Dd.outSeg p c j).2.2.1

/-- The output segments of an occurrence `(l, s, t)` of a recipe that start their strands: those leaving it. -/
def occStarts (p : MacroState) (c : ℕ × ℕ × ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  (Dd.segsAt p (Dd.raOf p c.2.2)).filter fun s => s.2.2.1

/-- **The start letters of a coupon `(l, s, t)` of a recipe** (Lemma 14.34): at an occurrence (a coupon not of
list `1`) every letter of its leaving output segments, at a table every letter of a leaving output segment without a
source segment. -/
def recipeCouponStarts (p : MacroState) (c : ℕ × ℕ × ℕ) : List DecoLetter :=
  if NT.listOne c.1 then
    (Dd.tableStarts tableSrc p c).flatMap fun j => decoWordAt (Dd.prog p) (Dd.outSeg p c j).1 (Dd.outSeg p c j).2.1
  else (Dd.occStarts p c).flatMap fun s => decoWordAt (Dd.prog p) s.1 s.2.1

/-- The letters at which the strands of a node start: every letter of a leaving segment of a coupon node; at an owner,
the start letters of the coupons of its recipe (the outputs of its occurrences and the table starts). -/
def nodeStartLetters (p : MacroState) (v : MacroVertex) : List DecoLetter :=
  match v.1 with
  | .inl _ => v.2.flatMap fun q =>
      ((Dd.portSegs p q).filter fun s => s.2.2.1).flatMap fun s => decoWordAt (Dd.prog p) s.1 s.2.1
  | .inr recipe => (recipeTriples recipe).flatMap (Dd.recipeCouponStarts NT tableSrc p)

/-- The letters at which the nodes of a state start strands. -/
def nodesStartLetters (p : MacroState) : List DecoLetter := p.1.2.2.flatMap (Dd.nodeStartLetters NT tableSrc p)

/-- **Distinct node starts carry distinct labels** (Lemma 14.34: every strand has one start). -/
def NodeStartLabelsDistinct (p : MacroState) : Prop := ((Dd.nodesStartLetters NT tableSrc p).map fun t => t.2.1).Nodup

/-- The letters of the strand-start pieces of a state: the letters at which the compiled expression reads its start
variables. -/
def readLetters (p : MacroState) : List DecoLetter :=
  (startPieces Dd.progOf Dd.addrOf p).flatMap fun st => (Dd.prog p).word st.2.2.1

/-- **Every strand is read at most once** (Lemma 14.34): the letters of the strand-start pieces carry distinct
labels. -/
def ReadLabelsDistinct (p : MacroState) : Prop := ((Dd.readLetters p).map fun t => t.2.1).Nodup

variable (R) in
/-- **An occurrence of an owner recipe starts the strands of its leaving output segments** (Lemma 14.34): their members
are the unit. -/
def DecoOccFresh (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = false →
    ∀ s ∈ Dd.occStarts p c, ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G), (Dd.memOf p v s).eval leaf fr = 1

variable (R) in
/-- **A table of an owner recipe starts the strands of its leaving output segments without a source** (Lemma 14.34):
their members are the unit. -/
def DecoTableFresh (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
    ∀ j ∈ Dd.tableStarts tableSrc p c, ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
      (Dd.memOf p v (Dd.outSeg p c j)).eval leaf fr = 1

/-- **The letters at which an occurrence `(l, s, t)` of a recipe starts strands** (Lemmas 14.34 and 14.37): its
output letters whose segments leave it, but the last at a decoder whose target ends with the leg of its strand (the
leg continues the strand of the rail); none at a coupon that is no occurrence. -/
def occReadLetters (p : MacroState) (c : ℕ × ℕ × ℕ) : List DecoLetter :=
  match NT.occOf c.1 ((Dd.words p).word (Dd.raOf p c.2.1)) ((Dd.words p).word (Dd.raOf p c.2.2)) with
  | some k =>
      let ls := (Dd.segsAt p (Dd.raOf p c.2.2)).flatMap fun s =>
        (decoWordAt (Dd.prog p) s.1 s.2.1).map fun t => (t, s.2.2.1)
      ((if (decoderLeg NT (Dd.words p) c.1 (Dd.raOf p c.2.2) k).isSome then ls.dropLast else ls).filter
        fun x => x.2).map Prod.fst
  | none => []

/-- **The letters at which a table `(l, s, t)` of a recipe starts strands** (Lemma 14.34): the letters of its
source segments read at its input and leaving it (the current of a transport), then those of its output segments read
at their starts and leaving it. -/
def tableReadLetters (p : MacroState) (c : ℕ × ℕ × ℕ) : List DecoLetter :=
  (((List.range (Dd.segsAt p (Dd.raOf p c.2.1)).length).filter fun j =>
      segInFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j &&
        !((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).2.2.1).flatMap fun j =>
      decoWordAt (Dd.prog p) ((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).1
        ((Dd.segsAt p (Dd.raOf p c.2.1)).getD j (0, false, false, 0)).2.1) ++
    ((List.range (Dd.segsAt p (Dd.raOf p c.2.2)).length).filter fun j =>
      segFresh NT (Dd.segsAt p) c.1 (Dd.raOf p c.2.1) (Dd.raOf p c.2.2) j && (Dd.outSeg p c j).2.2.1).flatMap fun j =>
      decoWordAt (Dd.prog p) (Dd.outSeg p c j).1 (Dd.outSeg p c j).2.1

/-- **The letters of the cuts of a word of a recipe** (Lemma 14.34: a chosen start at a cut of a circle): the letters
of the segments of the word at the cuts. -/
def cutLetters (p : MacroState) (w : ℕ) : List DecoLetter :=
  (Dd.cutsAt p w).flatMap fun c =>
    decoWordAt (Dd.prog p) ((Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0)).1
      ((Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0)).2.1

/-- **The letters at which a node starts strands, read by its start variables** (Section 12): every
letter of a leaving segment of a coupon node not of list `1`; at an owner, the start letters of the occurrences and
the tables of its recipe, and the letters of the cuts of its words. -/
def startLetters (p : MacroState) (v : MacroVertex) : List DecoLetter :=
  match v.1 with
  | .inl l => if NT.listOne l then [] else v.2.flatMap fun q =>
      ((Dd.portSegs p q).filter fun s => s.2.2.1).flatMap fun s => decoWordAt (Dd.prog p) s.1 s.2.1
  | .inr recipe =>
      (recipeTriples recipe).flatMap (fun c =>
        if NT.listOne c.1 then Dd.tableReadLetters NT p c else Dd.occReadLetters NT p c) ++
      recipe.addresses.flatMap (Dd.cutLetters p)

/-- **A label starts at a node** (Lemma 14.34: one start is chosen and every further start
equals its transported slot): a letter at which a node starts a strand carries it. The read of such a label continues
its strand. -/
def NodeStarted (p : MacroState) (lab : StrandStart) : Prop :=
  ∃ v ∈ p.1.2.2, lab ∈ (Dd.startLetters NT p v).map fun t => t.2.1

/-- **The run of a reset read** (Lemma 14.34): the run of a read start whose label no node starts; there the
read starts the strand anew. -/
def resetRun (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Prop :=
  Dd.readRun p q i ∧ ∀ lab ∈ positionLabel p
    (q.1, if q.2 then (Dd.segsAt p (Dd.addrOf p q.1)).length - 1 - i else i), ¬ Dd.NodeStarted NT p lab

open Classical in
/-- **The reset flags of the runs of a port** (Lemma 14.34): the read flags with the runs of the labels a node
starts cleared. -/
def resetFlags (p : MacroState) (q : ℕ × Bool) : List Bool :=
  (List.range (Dd.portSegs p q).length).map fun i => decide (Dd.resetRun NT p q i)

/-- A reset flag is set exactly at a reset run of the port. -/
theorem resetFlags_getD (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    (Dd.resetFlags NT p q).getD i false = true ↔ i < (Dd.portSegs p q).length ∧ Dd.resetRun NT p q i := by
  unfold resetFlags
  by_cases hi : i < (Dd.portSegs p q).length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [hi]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp [hi]

/-- **A reset run is a read run.** -/
theorem resetFlags_le (p : MacroState) (q : ℕ × Bool) (i : ℕ) (h : (Dd.resetFlags NT p q).getD i false = true) :
    (Dd.readFlags p q).getD i false = true := by
  obtain ⟨hi, hr⟩ := (Dd.resetFlags_getD NT p q i).mp h
  exact (Dd.readFlags_getD p q i).mpr ⟨hi, hr.1⟩

/-- **The entering reset runs are read**: the reset runs are among the read runs (`resetFlags_le`). -/
theorem decoReadRuns_reset (p : MacroState) (h : Dd.DecoReadRuns p) :
    ∀ v ∈ p.1.2.2, ReadRunsRead (Dd.prog p) (Dd.segsAt p) (Dd.addrOf p) (Dd.words p) (readEnd (Dd.prog p))
      (Dd.entOf p) (Dd.resetFlags NT p) (startPieces Dd.progOf Dd.addrOf p) v.2 :=
  fun v hv q hq i hi he hr => h v hv q hq i hi he (Dd.resetFlags_le NT p q i hr)

/-- Two lists of segments agreeing up to their ranks agree up to their ranks at every place. -/
theorem segKey_getD {l l' : List (ℕ × Bool × Bool × ℕ)} (h : l.map segKey = l'.map segKey) (j : ℕ)
    (d : ℕ × Bool × Bool × ℕ) : segKey (l.getD j d) = segKey (l'.getD j d) := by
  have hj := congrArg (fun m => m[j]?) h
  simp only [List.getElem?_map] at hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases h1 : l[j]? with
  | none =>
      cases h2 : l'[j]? with
      | none => rfl
      | some b =>
          rw [h1, h2] at hj
          exact absurd hj (by simp)
  | some a =>
      cases h2 : l'[j]? with
      | none =>
          rw [h1, h2] at hj
          exact absurd hj (by simp)
      | some b =>
          rw [h1, h2] at hj
          exact Option.some.inj hj

/-- **The start letters of a node depend on the segments up to their ranks** (`segKey`): two decorated replays with
one program, one address map and one set of cuts, whose segments agree up to their ranks, start the same letters. -/
theorem startLetters_congr {Dd' : ReplayDeco} (p : MacroState) (hprog : Dd.progOf = Dd'.progOf)
    (haddr : Dd.addrOf = Dd'.addrOf) (hra : Dd.raOf = Dd'.raOf) (hcuts : Dd.cutsAt = Dd'.cutsAt)
    (hsegs : ∀ a, (Dd.segsAt p a).map segKey = (Dd'.segsAt p a).map segKey) (v : MacroVertex) :
    Dd.startLetters NT p v = Dd'.startLetters NT p v := by
  obtain ⟨prog, addr, ra, cuts, segs, loc⟩ := Dd
  obtain ⟨prog', addr', ra', cuts', segs', loc'⟩ := Dd'
  dsimp only at hprog haddr hra hcuts hsegs
  subst hprog haddr hra hcuts
  have hlen : ∀ a, (segs p a).length = (segs' p a).length := fun a => by
    simpa using congrArg List.length (hsegs a)
  have hkey : ∀ a j, segKey ((segs p a).getD j (0, false, false, 0)) =
      segKey ((segs' p a).getD j (0, false, false, 0)) := fun a j => segKey_getD (hsegs a) j _
  have h1 : ∀ a j, ((segs p a).getD j (0, false, false, 0)).1 = ((segs' p a).getD j (0, false, false, 0)).1 :=
    fun a j => congrArg (fun k => k.1) (hkey a j)
  have h21 : ∀ a j, ((segs p a).getD j (0, false, false, 0)).2.1 =
      ((segs' p a).getD j (0, false, false, 0)).2.1 := fun a j => congrArg (fun k => k.2.1) (hkey a j)
  have h221 : ∀ a j, ((segs p a).getD j (0, false, false, 0)).2.2.1 =
      ((segs' p a).getD j (0, false, false, 0)).2.2.1 := fun a j => congrArg (fun k => k.2.2) (hkey a j)
  have hin : ∀ l s t j, segInFresh NT (segs p) l s t j = segInFresh NT (segs' p) l s t j := fun l s t j => by
    unfold segInFresh segInFlags
    rw [hlen, hlen]
  have hfr : ∀ l s t j, segFresh NT (segs p) l s t j = segFresh NT (segs' p) l s t j := fun l s t j => by
    unfold segFresh segFlags
    rw [hlen, hlen]
  have hocc : ∀ a, ((segs p a).flatMap fun s =>
      (decoWordAt (compressDeco prog addr p) s.1 s.2.1).map fun t => (t, s.2.2.1)) =
        (segs' p a).flatMap fun s => (decoWordAt (compressDeco prog addr p) s.1 s.2.1).map fun t => (t, s.2.2.1) := by
    intro a
    have e : ∀ l : List (ℕ × Bool × Bool × ℕ), (l.flatMap fun s =>
        (decoWordAt (compressDeco prog addr p) s.1 s.2.1).map fun t => (t, s.2.2.1)) =
          (l.map segKey).flatMap fun k => (decoWordAt (compressDeco prog addr p) k.1 k.2.1).map fun t => (t, k.2.2) :=
      fun l => by rw [List.flatMap_map]; rfl
    rw [e, e, hsegs]
  have hport : ∀ q, ((portSegsAt (segs p) (addr p) q).filter fun s => s.2.2.1).flatMap
      (fun s => decoWordAt (compressDeco prog addr p) s.1 s.2.1) =
        ((portSegsAt (segs' p) (addr p) q).filter fun s => s.2.2.1).flatMap
          fun s => decoWordAt (compressDeco prog addr p) s.1 s.2.1 := by
    intro q
    have e : ∀ l : List (ℕ × Bool × Bool × ℕ), (l.filter fun s => s.2.2.1).flatMap
        (fun s => decoWordAt (compressDeco prog addr p) s.1 s.2.1) =
          ((l.map segKey).filter fun k => k.2.2).flatMap fun k => decoWordAt (compressDeco prog addr p) k.1 k.2.1 :=
      fun l => by rw [List.filter_map, List.flatMap_map]; rfl
    rw [e, e, map_segKey_portSegsAt (s₁ := segs p) (s₂ := segs' p) (addr := addr p) q (hsegs _)]
  have hcut : ReplayDeco.cutLetters ⟨prog, addr, ra, cuts, segs, loc⟩ p =
      ReplayDeco.cutLetters ⟨prog, addr, ra, cuts, segs', loc'⟩ p := by
    funext w
    simp only [ReplayDeco.cutLetters, ReplayDeco.prog, h1, h21]
  rcases v with ⟨l | recipe, ports⟩
  · simp only [ReplayDeco.startLetters, ReplayDeco.portSegs, ReplayDeco.prog, hport]
  · simp only [ReplayDeco.startLetters, ReplayDeco.tableReadLetters, ReplayDeco.occReadLetters, ReplayDeco.outSeg,
      ReplayDeco.prog, ReplayDeco.words, hlen, hin, hfr, h1, h21, h221, hocc, hcut]

/-- **The reset runs depend on the segments up to their ranks** (`startLetters_congr`). -/
theorem resetRun_congr {Dd' : ReplayDeco} (p : MacroState) (hprog : Dd.progOf = Dd'.progOf)
    (haddr : Dd.addrOf = Dd'.addrOf) (hra : Dd.raOf = Dd'.raOf) (hcuts : Dd.cutsAt = Dd'.cutsAt)
    (hsegs : ∀ a, (Dd.segsAt p a).map segKey = (Dd'.segsAt p a).map segKey) (q : ℕ × Bool) (i : ℕ) :
    Dd.resetRun NT p q i ↔ Dd'.resetRun NT p q i := by
  have hlen : (Dd.segsAt p (Dd.addrOf p q.1)).length = (Dd'.segsAt p (Dd'.addrOf p q.1)).length := by
    rw [← haddr]
    simpa using congrArg List.length (hsegs (Dd.addrOf p q.1))
  have hst : ∀ lab, Dd.NodeStarted NT p lab ↔ Dd'.NodeStarted NT p lab := fun lab => by
    unfold NodeStarted
    simp only [Dd.startLetters_congr NT p hprog haddr hra hcuts hsegs]
  unfold resetRun readRun
  rw [hlen]
  simp only [hst]

/-- **The reset flags depend on the segments up to their ranks** (`startLetters_congr`). -/
theorem resetFlags_congr {Dd' : ReplayDeco} (p : MacroState) (hprog : Dd.progOf = Dd'.progOf)
    (haddr : Dd.addrOf = Dd'.addrOf) (hra : Dd.raOf = Dd'.raOf) (hcuts : Dd.cutsAt = Dd'.cutsAt)
    (hsegs : ∀ a, (Dd.segsAt p a).map segKey = (Dd'.segsAt p a).map segKey) (q : ℕ × Bool) :
    Dd.resetFlags NT p q = Dd'.resetFlags NT p q := by
  have hlen : (Dd.portSegs p q).length = (Dd'.portSegs p q).length := by
    show (portSegsAt (Dd.segsAt p) (Dd.addrOf p) q).length = (portSegsAt (Dd'.segsAt p) (Dd'.addrOf p) q).length
    rw [← haddr]
    simpa using congrArg List.length
      (map_segKey_portSegsAt (s₁ := Dd.segsAt p) (s₂ := Dd'.segsAt p) (addr := Dd.addrOf p) q (hsegs _))
  unfold resetFlags
  rw [hlen]
  exact List.map_congr_left fun i _ =>
    decide_eq_decide.mpr (Dd.resetRun_congr NT p hprog haddr hra hcuts hsegs q i)

end Starts

/-- **An entering segment is the frame of its run** (Lemma 14.34): the runs of a node
numbered over its ports; the run of a reset read excepted (`resetRun`). At the read of a label that a node starts the
strand runs on through the read, and its entering segment there is the frame of its run. -/
def DecoEnterFrame (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, v.2[k]? = some q → (Dd.portSegs p q)[i]? = some s →
    s.2.2.1 = false → ¬ Dd.resetRun NT p q i →
      Dd.memOf p v s = .frame (((v.2.take k).map fun q => (Dd.portSegs p q).length).sum + i)

/-- **A reset read starts its strand at its entering end** (Section 12): the entering segment of the run
of a read start whose label no node starts has the unit as member; the read splits the strand, and the position
arriving at the read equals the value read there. -/
def DecoReadStart (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s, v.2[k]? = some q → (Dd.portSegs p q)[i]? = some s →
    s.2.2.1 = false → Dd.resetRun NT p q i → Dd.memOf p v s = .one

/-- **A cut starts its circle** (Lemma 14.34: a chosen start at a cut of a circle; Lemma 14.36): at every cut of a word
of an owner recipe, the member of the segment of the cut letter is the unit. -/
def DecoCutFresh (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, ∀ c ∈ Dd.cutsAt p w,
    ∀ ⦃G : Type⦄ [Group G] (leaf fr : ℕ → G),
      (Dd.memOf p v ((Dd.segsAt p (Dd.raOf p w)).getD c.1 (0, false, false, 0))).eval leaf fr = 1

/-- **The labelled program of a state has no decoration nodes** (every member is carried by its segments). -/
def DecoPlain (p : MacroState) : Prop := (Dd.prog p).Plain

/-- **The far word of an island strip and its dual surround the source** (Lemma 14.37: the far word is one
interval of a ribbon, read letter by letter): at every strip `l` of an owner recipe between the words at `s` and `t`,
the segments of the target are segments `σs` of the far word, those of the source, and the dual of `σs`. -/
def StripNode (stripL : ℕ → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, stripL c.1 = true →
    ∃ σs : List (ℕ × Bool × Bool × ℕ), Dd.segsAt p (Dd.raOf p c.2.2) =
      σs ++ (Dd.segsAt p (Dd.raOf p c.2.1) ++ dualSegs σs)

/-- **The words of the island core tables** (Lemma 14.37): at a unit or a split of the enlarged COPY every segment of
the source and target words is one letter; at an enlarged leaf the source word is the target word between one segment
before it and one after it. -/
def CoreLetterSegs (coreOf : ℕ → Option CoreKind) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe,
    ((∃ b, coreOf c.1 = some (.cu b) ∨ coreOf c.1 = some (.dp b)) →
      ∀ σ ∈ Dd.segsAt p (Dd.raOf p c.2.1) ++ Dd.segsAt p (Dd.raOf p c.2.2),
        (decoWordAt (Dd.prog p) σ.1 σ.2.1).length = 1) ∧
    (∀ b, coreOf c.1 = some (.dl b) →
      ∃ ρ ρ', Dd.segsAt p (Dd.raOf p c.2.1) = ρ :: (Dd.segsAt p (Dd.raOf p c.2.2) ++ [ρ']))

/-- **The words of a transport** (Section 14): at every transport of an owner recipe the source is the travelling
word followed by one segment of the current, and the target is one segment of the new current followed by the same
travelling word. -/
def TransportSegs (transportLabel : ℕ) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, c.1 = transportLabel →
    ∃ (X : List (ℕ × Bool × Bool × ℕ)) (μ ν : ℕ × Bool × Bool × ℕ),
      Dd.segsAt p (Dd.raOf p c.2.1) = X ++ [μ] ∧ Dd.segsAt p (Dd.raOf p c.2.2) = ν :: X

/-- The letters of the decorated words of a program without decoration nodes carry no decoration. -/
theorem decos_nil_of_plain {Q : DecoProgram} (hQ : Q.Plain) : ∀ i, ∀ t ∈ Q.word i, t.2.2 = [] := by
  have key : ∀ (acc : List DecoWord) (ps : DecoProgram), (∀ w ∈ acc, ∀ t ∈ w, t.2.2 = []) →
      (∀ n ∈ ps, ∀ h j, n ≠ .deco h j) → ∀ w ∈ DecoProgram.wordsFrom acc ps, ∀ t ∈ w, t.2.2 = [] := by
    intro acc ps
    induction ps generalizing acc with
    | nil => intro hacc _; exact hacc
    | cons n rest ih =>
        intro hacc hps
        refine ih _ ?_ fun n' hn' => hps n' (List.mem_cons_of_mem _ hn')
        intro w hw t ht
        rcases List.mem_append.mp hw with hw | hw
        · exact hacc w hw t ht
        · rw [List.mem_singleton] at hw
          subst hw
          have hget : ∀ i, ∀ t ∈ acc.getD i [], t.2.2 = [] := by
            intro i t ht
            rw [List.getD_eq_getElem?_getD] at ht
            cases hi : acc[i]? with
            | none => rw [hi] at ht; simp at ht
            | some w' => rw [hi] at ht; exact hacc w' (List.mem_of_getElem? hi) t ht
          cases n with
          | empty => simp [DecoNode.read] at ht
          | letter p => simp only [DecoNode.read, List.mem_singleton] at ht; subst ht; rfl
          | cat l r =>
              simp only [DecoNode.read, List.mem_append] at ht
              rcases ht with ht | ht
              · exact hget l t ht
              · exact hget r t ht
          | dual i =>
              simp only [DecoNode.read, List.mem_map, List.mem_reverse] at ht
              obtain ⟨u, hu, rfl⟩ := ht
              exact hget i u hu
          | deco h j => exact absurd rfl (hps _ List.mem_cons_self h j)
  intro i t ht
  unfold DecoProgram.word at ht
  rw [List.getD_eq_getElem?_getD] at ht
  cases hi : (DecoProgram.wordsFrom [] Q)[i]? with
  | none => rw [hi] at ht; simp at ht
  | some w => rw [hi] at ht; exact key [] Q (by simp) hQ w (List.mem_of_getElem? hi) t ht

/-- The letters of the decorated words of a program without decoration nodes, read in either orientation, carry no
decoration. -/
theorem decos_nil_decoWordAt {Q : DecoProgram} (hQ : Q.Plain) (i : ℕ) (b : Bool) :
    ∀ t ∈ decoWordAt Q i b, t.2.2 = [] := by
  intro t ht
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact decos_nil_of_plain hQ i u hu
  · simp only [decoWordAt, ↓reduceIte] at ht
    exact decos_nil_of_plain hQ i t ht

/-- **The statements of the decorated replay at a state** (Section 12). -/
structure ReplayDecoLaws (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool) (p : MacroState) : Prop where
  ribbons : Dd.RibbonSegs p
  owners : Dd.OwnerSegs X NT carries p
  threadIn : Dd.DecoThreadInAt NT rail p
  thread : Dd.DecoThread NT p
  dual : Dd.DecoDual rail p
  enter : Dd.DecoEnterFrame NT p
  readStart : Dd.DecoReadStart NT p
  readEnd : Dd.DecoReadEnd p
  readRuns : Dd.DecoReadRuns p
  couponFresh : Dd.DecoCouponFresh p
  table : Dd.DecoTable R NT tableSrc p
  passage : Dd.SegsPassage_frames p
  starts : Dd.NodeStartLabelsDistinct NT tableSrc p
  reads : Dd.ReadLabelsDistinct p
  occFresh : Dd.DecoOccFresh R NT p
  tableFresh : Dd.DecoTableFresh R NT tableSrc p
  cutFresh : Dd.DecoCutFresh p
  plain : Dd.DecoPlain p
  sorts : LabelSorts X (Dd.prog p)
  strips : Dd.StripNode stripL p
  coreLetters : Dd.CoreLetterSegs coreOf p
  transports : Dd.TransportSegs transportLabel p

end ReplayDeco

end SymPlGH.Record.Direct
