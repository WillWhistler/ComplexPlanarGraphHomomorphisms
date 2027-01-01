module

public import SymPlGH.Even.Direct.Core.CoreRead
public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramFold
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# The programs of the readers of the moves

Lemmas 14.7, 14.8, 14.23 and 14.34: the moves of the replay run in
polynomial time, so the data they read off the drawing are computed by programs. The corner of an original dart is
the first node of the drawing that passes the corner test (`cornerAtProgram`), and its colour, shore, incoming host ribbon
and position are read off it (`readBlackProgram`, `readShoreProgram`, `readHostInProgram`, `cornerIdxProgram`). The node on a ribbon other
than a given one is found the same way (`portNodeProgram`). The walk along a stem is a fold with one step per node
(`walkStepP`, `walkFromProgram`): every number of its state is a port name of the drawing, the start or a position, and it
passes at most one link per step, so its states are quadratic in the input (`walkFromProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run addP
  addP_run consP consP_run optCaseE optCaseE_run boundedFold boundedFold_run)

/-- The encoding of a node. -/
abbrev VB : BitEncoding MacroVertex := macroVertexBits
/-- The encoding of a list of nodes. -/
abbrev VsB : BitEncoding (List MacroVertex) := listBitEncoding macroVertexBits
/-- The encoding of a node with its position. -/
abbrev iVB : BitEncoding (ℕ × MacroVertex) := prodBitEncoding natBitEncoding macroVertexBits
/-- The encoding of a port. -/
abbrev PortB : BitEncoding (ℕ × Bool) := prodBitEncoding natBitEncoding boolBitEncoding
/-- The encoding of a link of a stem. -/
abbrev LinkB : BitEncoding StripLink :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))
/-- The encoding of the state of the walk. -/
abbrev wSB : BitEncoding WalkState :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding LinkB)
    boolBitEncoding))

/-! ## Booleans and nodes -/

section Bools

variable {I : Type} {eI : BitEncoding I}

/-- The conjunction of two tests. -/
def bandProgram (x y : Program I Bool eI BB) : Program I Bool eI BB :=
  (ofFiniteDomain (prodBitEncoding BB BB) BB fun p => p.1 && p.2).comp (x.fanout y)

/-- Running the program `bandProgram x y` on `i` returns `(x.run i && y.run i)`. -/
@[simp] theorem bandProgram_run (x y : Program I Bool eI BB) (i : I) : (bandProgram x y).run i = (x.run i && y.run i) := by
  simp [bandProgram, ofFiniteDomain_run]

/-- The disjunction of two tests. -/
def borProgram (x y : Program I Bool eI BB) : Program I Bool eI BB :=
  (ofFiniteDomain (prodBitEncoding BB BB) BB fun p => p.1 || p.2).comp (x.fanout y)

/-- Running the program `borProgram x y` on `i` returns `(x.run i || y.run i)`. -/
@[simp] theorem borProgram_run (x y : Program I Bool eI BB) (i : I) : (borProgram x y).run i = (x.run i || y.run i) := by
  simp [borProgram, ofFiniteDomain_run]

/-- The equality of two numbers. -/
abbrev eqP := @SymPlGH.Record.Direct.CompileProg.eqP

/-- Running the program `eqP x y` on `i` returns `decide (x.run i = y.run i)`. -/
@[simp] theorem eqP_run (x y : Program I ℕ eI NB) (i : I) : (eqP x y).run i = decide (x.run i = y.run i) := by
  simp [eqP, equal_run]

end Bools

/-- **The label test of a node.** -/
def labelP (l : ℕ) : Program MacroVertex Bool VB BB :=
  (twoWaySumProgram (isNatProgram (Program.identity NB) l) (constant exprBits BB false)).comp
    (projectFirst (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB))

/-- Running the program `labelP l` on `v` returns `hasLabel l v`. -/
@[simp] theorem labelP_run (l : ℕ) (v : MacroVertex) : (labelP l).run v = hasLabel l v := by
  rcases v with ⟨a | e, ps⟩
  · by_cases h : a = l <;> simp [labelP, hasLabel, isNatProgram_run, Program.identity_run, h]
  · simp [labelP, hasLabel, constant_run]

/-- **The ribbon at a port of a node.** -/
def portAtP (j : ℕ) : Program MacroVertex ℕ VB NB :=
  (projectFirst NB BB).comp (getDP (constant VB NB j)
    (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)) (0,false))

/-- Running the program `portAtP j` on `v` returns `portAt v j`. -/
@[simp] theorem portAtP_run (j : ℕ) (v : MacroVertex) : (portAtP j).run v = portAt v j := by
  simp [portAtP, portAt, getDP_run, constant_run]

/-- The number of ports of a node. -/
def nPortsProgram : Program MacroVertex ℕ VB NB :=
  (lengthFramedList PortB).comp (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB))

/-- Running the program `nPortsProgram` on `v` returns `v.2.length`. -/
@[simp] theorem nPortsProgram_run (v : MacroVertex) : nPortsProgram.run v = v.2.length := by
  simp [nPortsProgram, lengthFramedList_run]

/-! ## Selection of the first node passing a test -/

/-- The head of the filtered pairs is the head of the filtered list. -/
theorem attach_filter_head {α β : Type} (l : List α) (c : β) (f : α × β → Bool) :
    (((l.map fun a => (a,c)).filter f).map Prod.fst)[0]? = (l.filter fun a => f (a,c)).head? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : f (a,c) = true
      · simp [h]
      · simp only [List.map_cons, List.filter_cons, h]
        simpa using ih

/-- The first node of a list, with its position, passing a test that reads a context. -/
def firstWithProgram {X : Type} {eX : BitEncoding X} (test : Program ((ℕ × MacroVertex) × X) Bool (prodBitEncoding iVB eX) BB) :
    Program (List MacroVertex × X) (Option (ℕ × MacroVertex)) (prodBitEncoding VsB eX) (optionBitEncoding iVB) :=
  let idx : Program (List MacroVertex × X) (List (ℕ × MacroVertex)) (prodBitEncoding VsB eX) (listBitEncoding iVB) :=
    (enumerateFramedList VB).comp (projectFirst VsB eX)
  let att := (attachRetainedToFramedList iVB eX).comp (idx.fanout (projectSecond VsB eX))
  let back := (mapFramedList (projectFirst iVB eX)).comp ((filterFramedList test).comp att)
  (selectOptionalFramedList iVB).comp ((constant _ NB 0).fanout back)

/-- Running the program `firstWithProgram test` on `(vs,x)` returns `((indexed vs).filter fun p =>
test.run (p,x)).head?`. -/
theorem firstWithProgram_run {X : Type} {eX : BitEncoding X}
    (test : Program ((ℕ × MacroVertex) × X) Bool (prodBitEncoding iVB eX) BB) (vs : List MacroVertex) (x : X) :
    (firstWithProgram test).run (vs,x) = ((indexed vs).filter fun p => test.run (p,x)).head? := by
  have hpf : (projectFirst iVB eX).run = Prod.fst := funext fun _ => rfl
  simp only [firstWithProgram, Program.comp_run, Program.fanout_run, constant_run, selectOptionalFramedList_run,
    mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run,
    projectFirst_run, projectSecond_run, hpf]
  exact attach_filter_head _ x test.run

/-! ## Corners -/

/-- The corner test at an indexed node and an original dart. -/
def cornerTestProgram (C : CoreLabels) : Program ((ℕ × MacroVertex) × ℕ) Bool (prodBitEncoding iVB NB) BB :=
  let v : Program ((ℕ × MacroVertex) × ℕ) MacroVertex (prodBitEncoding iVB NB) VB :=
    (projectSecond NB VB).comp (projectFirst iVB NB)
  let o : Program ((ℕ × MacroVertex) × ℕ) ℕ (prodBitEncoding iVB NB) NB := projectSecond iVB NB
  bandProgram (bandProgram (borProgram ((labelP C.cornerP).comp v) ((labelP C.cornerQ).comp v)) (ltP (constant _ NB 0) (nPortsProgram.comp v)))
    (eqP ((portAtP 0).comp v) (addP (addP o o) o))

/-- Running the program `cornerTestProgram C` on `(p,o)` returns `isCornerOf C o p.2`. -/
@[simp] theorem cornerTestProgram_run (C : CoreLabels) (p : ℕ × MacroVertex) (o : ℕ) :
    (cornerTestProgram C).run (p,o) = isCornerOf C o p.2 := by
  simp only [cornerTestProgram, bandProgram_run, borProgram_run, Program.comp_run, labelP_run, projectSecond_run, projectFirst_run,
    ltP_run, constant_run, nPortsProgram_run, eqP_run, portAtP_run, addP_run, isCornerOf, legName,
    show o + o + o = 3 * o by omega]
  rfl

/-- **The corner of an original dart**, with its position. -/
def cornerAtProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) (Option (ℕ × MacroVertex)) (prodBitEncoding VsB NB)
    (optionBitEncoding iVB) :=
  firstWithProgram (cornerTestProgram C)

/-- Running the program `cornerAtProgram C` on `(vs,o)` returns `cornerAt? C vs o`. -/
@[simp] theorem cornerAtProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (cornerAtProgram C).run (vs,o) = cornerAt? C vs o := by
  simp [cornerAtProgram, firstWithProgram_run, cornerAt?]

/-- The node of a found corner. -/
abbrev foundNode {X : Type} (eX : BitEncoding X) : Program ((ℕ × MacroVertex) × X) MacroVertex (prodBitEncoding iVB eX) VB :=
  (projectSecond NB VB).comp (projectFirst iVB eX)

/-- **The colour of an original dart.** -/
def readBlackProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) Bool (prodBitEncoding VsB NB) BB :=
  optCaseE (cornerAtProgram C) (constant _ BB true) (constant _ BB false)

/-- Running the program `readBlackProgram C` on `(vs,o)` returns `readBlack C vs o`. -/
@[simp] theorem readBlackProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readBlackProgram C).run (vs,o) = readBlack C vs o := by
  simp only [readBlackProgram, optCaseE_run, cornerAtProgram_run, readBlack]
  cases cornerAt? C vs o <;> rfl

/-- **The shore of an original dart.** -/
def readShoreProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) Bool (prodBitEncoding VsB NB) BB :=
  optCaseE (cornerAtProgram C) ((labelP C.cornerQ).comp (foundNode (prodBitEncoding VsB NB))) (constant _ BB false)

/-- Running the program `readShoreProgram C` on `(vs,o)` returns `readShore C vs o`. -/
@[simp] theorem readShoreProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readShoreProgram C).run (vs,o) = readShore C vs o := by
  simp only [readShoreProgram, optCaseE_run, cornerAtProgram_run, readShore]
  cases cornerAt? C vs o <;> simp [constant_run]

/-- **The incoming host ribbon of an original dart.** -/
def readHostInProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) ℕ (prodBitEncoding VsB NB) NB :=
  optCaseE (cornerAtProgram C) ((portAtP 1).comp (foundNode (prodBitEncoding VsB NB))) (constant _ NB 0)

/-- Running the program `readHostInProgram C` on `(vs,o)` returns `readHostIn C vs o`. -/
@[simp] theorem readHostInProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readHostInProgram C).run (vs,o) = readHostIn C vs o := by
  simp only [readHostInProgram, optCaseE_run, cornerAtProgram_run, readHostIn]
  cases cornerAt? C vs o <;> simp [constant_run]

/-- **The position of the corner of an original dart.** -/
def cornerIdxProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) ℕ (prodBitEncoding VsB NB) NB :=
  optCaseE (cornerAtProgram C) ((projectFirst NB VB).comp (projectFirst iVB (prodBitEncoding VsB NB)))
    ((lengthFramedList VB).comp (projectFirst VsB NB))

/-- Running the program `cornerIdxProgram C` on `(vs,o)` returns `cornerIdx C vs o`. -/
@[simp] theorem cornerIdxProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (cornerIdxProgram C).run (vs,o) = cornerIdx C vs o := by
  simp only [cornerIdxProgram, optCaseE_run, cornerAtProgram_run, cornerIdx]
  cases cornerAt? C vs o <;> simp [lengthFramedList_run]

/-! ## The node on a ribbon -/

/-- Membership of a number in a list of numbers. -/
def memP {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB) (l : Program I (List ℕ) eI (listBitEncoding NB)) :
    Program I Bool eI BB :=
  ltP ((firstIndexFramedList natBitEncoding).comp (x.fanout l)) ((lengthFramedList natBitEncoding).comp l)

/-- Running the program `memP x l` on `i` returns `decide (x.run i ∈ l.run i)`. -/
@[simp] theorem memP_run {I : Type} {eI : BitEncoding I} (x : Program I ℕ eI NB)
    (l : Program I (List ℕ) eI (listBitEncoding NB)) (i : I) :
    (memP x l).run i = decide (x.run i ∈ l.run i) := by
  simp only [memP, ltP_run, Program.comp_run, Program.fanout_run, firstIndexFramedList_run, lengthFramedList_run]
  exact decide_eq_decide.mpr List.idxOf_lt_length_iff

/-- The ribbons at the ports of a node. -/
def portNamesProgram : Program MacroVertex (List ℕ) VB (listBitEncoding NB) :=
  (mapFramedList (projectFirst NB BB)).comp
    (projectSecond (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB))

/-- Running the program `portNamesProgram` on `v` returns `v.2.map Prod.fst`. -/
@[simp] theorem portNamesProgram_run (v : MacroVertex) : portNamesProgram.run v = v.2.map Prod.fst := by
  simp [portNamesProgram]

/-- The test of the node on a ribbon at a position other than `avoid`. -/
def portTestProgram : Program ((ℕ × MacroVertex) × (ℕ × ℕ)) Bool (prodBitEncoding iVB (prodBitEncoding NB NB)) BB :=
  let i : Program ((ℕ × MacroVertex) × (ℕ × ℕ)) ℕ (prodBitEncoding iVB (prodBitEncoding NB NB)) NB :=
    (projectFirst NB VB).comp (projectFirst iVB (prodBitEncoding NB NB))
  let r : Program ((ℕ × MacroVertex) × (ℕ × ℕ)) ℕ (prodBitEncoding iVB (prodBitEncoding NB NB)) NB :=
    (projectFirst NB NB).comp (projectSecond iVB (prodBitEncoding NB NB))
  let a : Program ((ℕ × MacroVertex) × (ℕ × ℕ)) ℕ (prodBitEncoding iVB (prodBitEncoding NB NB)) NB :=
    (projectSecond NB NB).comp (projectSecond iVB (prodBitEncoding NB NB))
  bandProgram (notP (eqP i a)) (memP r (portNamesProgram.comp (foundNode (prodBitEncoding NB NB))))

/-- Running the program `portTestProgram` on `(p,(r,a))` returns `(decide (p.1 ≠ a) && decide (r ∈
p.2.2.map Prod.fst))`. -/
@[simp] theorem portTestProgram_run (p : ℕ × MacroVertex) (r a : ℕ) :
    portTestProgram.run (p,(r,a)) = (decide (p.1 ≠ a) && decide (r ∈ p.2.2.map Prod.fst)) := by
  simp only [portTestProgram, bandProgram_run, notP_run, eqP_run, memP_run, Program.comp_run, portNamesProgram_run, projectFirst_run,
    projectSecond_run, foundNode, decide_not]
  rfl

/-- **The node on a ribbon** other than the node at a position. -/
def portNodeProgram : Program (List MacroVertex × (ℕ × ℕ)) (Option (ℕ × MacroVertex)) (prodBitEncoding VsB (prodBitEncoding NB NB))
    (optionBitEncoding iVB) :=
  firstWithProgram portTestProgram

/-- Running the program `portNodeProgram` on `(vs,(r,a))` returns `portNode? vs r a`. -/
@[simp] theorem portNodeProgram_run (vs : List MacroVertex) (r a : ℕ) : portNodeProgram.run (vs,(r,a)) = portNode? vs r a := by
  simp [portNodeProgram, firstWithProgram_run, portNode?]

/-- An indexed member has its index in range and is a member. -/
theorem mem_indexed {vs : List MacroVertex} {k : ℕ} {v : MacroVertex} (h : (k,v) ∈ indexed vs) :
    k < vs.length ∧ v ∈ vs := by
  unfold indexed at h
  rw [List.mem_iff_getElem] at h
  obtain ⟨i, hi, e⟩ := h
  rw [List.length_mapIdx] at hi
  rw [List.getElem_mapIdx] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨hi, List.getElem_mem hi⟩

/-- A port node found by the search has its index in range and is a member. -/
theorem portNode?_mem {vs : List MacroVertex} {r a k : ℕ} {v : MacroVertex} (h : portNode? vs r a = some (k,v)) :
    k < vs.length ∧ v ∈ vs := by
  unfold portNode? at h
  have := List.mem_of_mem_head? h
  exact mem_indexed (List.mem_filter.mp this).1

/-! ## The walk along a stem -/

section Walk

/-- The input of the step of the walk. -/
abbrev WIB : BitEncoding (List MacroVertex × WalkState) := prodBitEncoding VsB wSB

/-- The leg ribbon of the state of the walk. -/
def wR : Program (List MacroVertex × WalkState) ℕ WIB NB := (projectFirst NB _).comp (projectSecond VsB wSB)
/-- The position of the last node of the state of the walk. -/
def wCur : Program (List MacroVertex × WalkState) ℕ WIB NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp (projectSecond VsB wSB))
/-- The links of the state of the walk. -/
def wAcc : Program (List MacroVertex × WalkState) (List StripLink) WIB (listBitEncoding LinkB) :=
  (projectFirst (listBitEncoding LinkB) BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectSecond VsB wSB)))
/-- Whether the walk has stopped. -/
def wDone : Program (List MacroVertex × WalkState) Bool WIB BB :=
  (projectSecond (listBitEncoding LinkB) BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    (projectSecond VsB wSB)))

/-- A state of the walk from its fields. -/
def mkWP {I : Type} {eI : BitEncoding I} (r cur : Program I ℕ eI NB) (acc : Program I (List StripLink) eI
    (listBitEncoding LinkB)) (done : Program I Bool eI BB) : Program I WalkState eI wSB :=
  r.fanout (cur.fanout (acc.fanout done))

/-- Running the program `mkWP r cur acc done` on `i` returns `(r.run i, cur.run i, acc.run i,
done.run i)`. -/
@[simp] theorem mkWP_run {I : Type} {eI : BitEncoding I} (r cur : Program I ℕ eI NB)
    (acc : Program I (List StripLink) eI (listBitEncoding LinkB)) (done : Program I Bool eI BB) (i : I) :
    (mkWP r cur acc done).run i = (r.run i, cur.run i, acc.run i, done.run i) := rfl

/-- A link from its fields. -/
def mkLinkProgram {I : Type} {eI : BitEncoding I} (a b c : Program I ℕ eI NB) (f : Program I Bool eI BB) :
    Program I StripLink eI LinkB :=
  a.fanout (b.fanout (c.fanout f))

/-- Running the program `mkLinkProgram a b c f` on `i` returns `(a.run i, b.run i, c.run i, f.run i)`. -/
@[simp] theorem mkLinkProgram_run {I : Type} {eI : BitEncoding I} (a b c : Program I ℕ eI NB) (f : Program I Bool eI BB)
    (i : I) : (mkLinkProgram a b c f).run i = (a.run i, b.run i, c.run i, f.run i) := rfl

/-- The stopped state of the walk. -/
def wStopProgram : Program (List MacroVertex × WalkState) WalkState WIB wSB :=
  mkWP wR wCur wAcc (constant _ BB true)

/-- The step of the walk at the node found on the current leg ribbon. -/
def wFoundProgram (strip : ℕ) : Program ((ℕ × MacroVertex) × (List MacroVertex × WalkState)) WalkState
    (prodBitEncoding iVB WIB) wSB :=
  let k : Program ((ℕ × MacroVertex) × (List MacroVertex × WalkState)) ℕ (prodBitEncoding iVB WIB) NB :=
    (projectFirst NB VB).comp (projectFirst iVB WIB)
  let v := foundNode WIB
  let st : Program ((ℕ × MacroVertex) × (List MacroVertex × WalkState)) (List MacroVertex × WalkState)
      (prodBitEncoding iVB WIB) WIB := projectSecond iVB WIB
  let r := wR.comp st
  let acc := wAcc.comp st
  let p := fun j => (portAtP j).comp v
  let stop := wStopProgram.comp st
  ifProgram (bandProgram ((labelP strip).comp v) (isNatProgram (nPortsProgram.comp v) 4))
    (ifProgram (eqP (p 2) r) (mkWP (p 0) k (consP (mkLinkProgram (p 1) (p 3) r (constant _ BB true)) acc) (constant _ BB false))
      (ifProgram (eqP (p 0) r)
        (mkWP (p 2) k (consP (mkLinkProgram (p 1) (p 3) r (constant _ BB false)) acc) (constant _ BB false)) stop))
    stop

/-- **The step of the walk along a stem.** -/
def walkStepP (strip : ℕ) : Program (List MacroVertex × WalkState) WalkState WIB wSB :=
  ifProgram wDone (projectSecond VsB wSB)
    (optCaseE (portNodeProgram.comp ((projectFirst VsB wSB).fanout (wR.fanout wCur))) (wFoundProgram strip) wStopProgram)

/-- Running the program `walkStepP strip` on `(vs,w)` returns `walkStep strip vs w`. -/
theorem walkStepP_run (strip : ℕ) (vs : List MacroVertex) (w : WalkState) :
    (walkStepP strip).run (vs,w) = walkStep strip vs w := by
  obtain ⟨r, cur, acc, done⟩ := w
  cases done
  · simp only [walkStepP, ifProgram_run, wDone, Program.comp_run, projectFirst_run, projectSecond_run, Bool.false_eq_true,
      ↓reduceIte, optCaseE_run, Program.fanout_run, wR, wCur, portNodeProgram_run, walkStep]
    cases hp : portNode? vs r cur with
    | none => simp [wStopProgram, wR, wCur, wAcc]
    | some kv =>
        obtain ⟨k, v⟩ := kv
        simp only [wFoundProgram, ifProgram_run, bandProgram_run, Program.comp_run, labelP_run, foundNode, projectSecond_run,
          projectFirst_run, isNatProgram_run, nPortsProgram_run, eqP_run, portAtP_run, wR, mkWP_run, consP_run, mkLinkProgram_run,
          constant_run, wAcc, wStopProgram, wCur]
        by_cases h1 : (hasLabel strip v && decide (v.2.length = 4)) = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : portAt v 2 = r
          · simp [h2]
          · by_cases h3 : portAt v 0 = r
            · simp [h2, h3]
            · simp [h2, h3]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
  · simp [walkStepP, wDone, walkStep]

/-- The client of the walk fold: the nodes are kept, the state takes one step. -/
def walkClientProgram (strip : ℕ) : Program ((List MacroVertex × WalkState) × MacroVertex) (List MacroVertex × WalkState)
    (prodBitEncoding WIB VB) WIB :=
  ((projectFirst VsB wSB).comp (projectFirst WIB VB)).fanout ((walkStepP strip).comp (projectFirst WIB VB))

/-- Folding the walk client is folding the walk step. -/
theorem walkClient_foldl (strip : ℕ) (vs : List MacroVertex) :
    ∀ (es : List MacroVertex) (w : WalkState),
      es.foldl (fun s x => (walkClientProgram strip).run (s,x)) (vs,w) =
        (vs, es.foldl (fun w _ => walkStep strip vs w) w)
  | [], _ => rfl
  | e :: es, w => by
      rw [List.foldl_cons, List.foldl_cons]
      simp only [walkClientProgram, Program.fanout_run, Program.comp_run, projectFirst_run, walkStepP_run]
      exact walkClient_foldl strip vs es _

/-- The numbers of a state of the walk have at most `S` bits. -/
def WalkSmall (S : ℕ) (w : WalkState) : Prop :=
  Nat.size w.1 ≤ S ∧ Nat.size w.2.1 ≤ S ∧
    ∀ l ∈ w.2.2.1, Nat.size l.1 ≤ S ∧ Nat.size l.2.1 ≤ S ∧ Nat.size l.2.2.1 ≤ S

/-- The size of a port address of a node is at most the size of the node list. -/
theorem natSize_portAt_le {vs : List MacroVertex} {v : MacroVertex} (hv : v ∈ vs) (j : ℕ) :
    Nat.size (portAt v j) ≤ VsB.size vs := by
  have h1 : (prodBitEncoding (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB)).size v ≤ VsB.size vs :=
    elementSize_le_listBitEncodingSize VB hv
  unfold portAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : v.2[j]? with
  | none => simp
  | some q =>
      have hq : q ∈ v.2 := List.mem_of_getElem? hj
      have h2 : (prodBitEncoding natBitEncoding boolBitEncoding).size q ≤ (listBitEncoding PortB).size v.2 :=
        elementSize_le_listBitEncodingSize PortB hq
      have e1 := prodBitEncoding_size (sumBitEncoding natBitEncoding exprBits) (listBitEncoding PortB) v
      have e2 := prodBitEncoding_size natBitEncoding boolBitEncoding q
      rw [natBitEncoding_size_eq_natSize] at e2
      simp only [Option.getD_some]
      omega

/-- A walk step keeps the walk small and adds at most one entry. -/
theorem walkStep_small {strip : ℕ} {vs : List MacroVertex} {S : ℕ} (hS : VsB.size vs ≤ S) {w : WalkState}
    (hw : WalkSmall S w) : WalkSmall S (walkStep strip vs w) ∧
      (walkStep strip vs w).2.2.1.length ≤ w.2.2.1.length + 1 := by
  obtain ⟨r, cur, acc, done⟩ := w
  obtain ⟨hr, hc, ha⟩ := hw
  cases done
  · simp only [walkStep]
    cases hp : portNode? vs r cur with
    | none => exact ⟨⟨hr, hc, ha⟩, by simp⟩
    | some kv =>
        obtain ⟨k, v⟩ := kv
        obtain ⟨hk, hv⟩ := portNode?_mem hp
        have hkS : Nat.size k ≤ S := by
          have : vs.length ≤ VsB.size vs := length_le_listBitEncodingSize VB vs
          exact (natSize_le_self k).trans (by omega)
        have hp0 := natSize_portAt_le hv 0
        have hp1 := natSize_portAt_le hv 1
        have hp2 := natSize_portAt_le hv 2
        have hp3 := natSize_portAt_le hv 3
        simp only
        split_ifs
        · refine ⟨⟨by simp only; omega, by simp only; omega, fun l hl => ?_⟩, by simp⟩
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
          · exact ha l hl
        · refine ⟨⟨by simp only; omega, by simp only; omega, fun l hl => ?_⟩, by simp⟩
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
          · exact ha l hl
        · exact ⟨⟨hr, hc, ha⟩, by simp⟩
        · exact ⟨⟨hr, hc, ha⟩, by simp⟩
  · exact ⟨⟨hr, hc, ha⟩, by simp [walkStep]⟩

/-- Folding the walk step keeps the walk small. -/
theorem walk_small {strip : ℕ} {vs : List MacroVertex} {S : ℕ} (hS : VsB.size vs ≤ S) :
    ∀ (es : List MacroVertex) (w : WalkState), WalkSmall S w →
      WalkSmall S (es.foldl (fun w _ => walkStep strip vs w) w) ∧
        (es.foldl (fun w _ => walkStep strip vs w) w).2.2.1.length ≤ w.2.2.1.length + es.length
  | [], _, hw => ⟨hw, by simp⟩
  | e :: es, w, hw => by
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := walkStep_small (strip := strip) hS hw
      obtain ⟨h3, h4⟩ := walk_small hS es _ h1
      exact ⟨h3, by simp only [List.length_cons]; omega⟩

/-- The bit size of a small walk state is linear in its length and in `S`. -/
theorem walkState_size_le {S : ℕ} {w : WalkState} (hw : WalkSmall S w) :
    wSB.size w ≤ 2 * S + 1 + (2 * S + 1 + (2 * (2 * (w.2.2.1.length * (6 * S + 6) + 1)) + 1 + 1)) := by
  obtain ⟨r, cur, acc, done⟩ := w
  obtain ⟨hr, hc, ha⟩ := hw
  have hacc : (listBitEncoding LinkB).size acc ≤ 2 * (acc.length * (6 * S + 5 + 1) + 1) := by
    refine listBitEncoding_size_le LinkB acc (6 * S + 5) fun l hl => ?_
    obtain ⟨h1, h2, h3⟩ := ha l hl
    simp only [LinkB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
    omega
  simp only [wSB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  dsimp only at hr hc ⊢
  have : acc.length * (6 * S + 5 + 1) = acc.length * (6 * S + 6) := by ring
  omega

/-- The constant of the cap of the walk fold. -/
def walkCapC : ℕ := 64

/-- **The walk along a stem** from a leg ribbon and the position of the node it leaves, as a bounded fold with one
step per node. -/
def walkFromProgram (strip : ℕ) : Program (List MacroVertex × (ℕ × ℕ)) WalkState (prodBitEncoding VsB (prodBitEncoding NB NB))
    wSB :=
  let vsP : Program (List MacroVertex × (ℕ × ℕ)) (List MacroVertex) (prodBitEncoding VsB (prodBitEncoding NB NB)) VsB :=
    projectFirst VsB (prodBitEncoding NB NB)
  let init : Program (List MacroVertex × (ℕ × ℕ)) (List MacroVertex × WalkState)
      (prodBitEncoding VsB (prodBitEncoding NB NB)) WIB :=
    vsP.fanout (mkWP ((projectFirst NB NB).comp (projectSecond VsB (prodBitEncoding NB NB)))
      ((projectSecond NB NB).comp (projectSecond VsB (prodBitEncoding NB NB)))
      (constant _ (listBitEncoding LinkB) []) (constant _ BB false))
  (projectSecond VsB wSB).comp
    ((boundedFold WIB VB (walkClientProgram strip) ([], (0, 0, [], true)) walkCapC 2).comp (init.fanout vsP))

/-- Running the program `walkFromProgram strip` on `(vs,(r₀,c₀))` returns `walkFrom strip vs r₀ c₀`. -/
theorem walkFromProgram_run (strip : ℕ) (vs : List MacroVertex) (r₀ c₀ : ℕ) :
    (walkFromProgram strip).run (vs,(r₀,c₀)) = walkFrom strip vs r₀ c₀ := by
  simp only [walkFromProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mkWP_run,
    constant_run]
  rw [boundedFold_run]
  · rw [walkClient_foldl]
    rfl
  intro consumed remaining hsplit
  set n := (prodBitEncoding WIB (listBitEncoding VB)).size ((vs, (r₀, c₀, [], false)), vs) with hn
  have e1 : n = 2 * WIB.size (vs, (r₀, c₀, [], false)) + 1 + VsB.size vs := prodBitEncoding_size _ _ _
  have e2 : WIB.size (vs, (r₀, c₀, [], false)) = 2 * VsB.size vs + 1 + wSB.size (r₀, c₀, [], false) :=
    prodBitEncoding_size _ _ _
  have e3 : wSB.size (r₀, c₀, [], false) = 2 * Nat.size r₀ + 1 + (2 * Nat.size c₀ + 1 +
      (2 * (listBitEncoding LinkB).size [] + 1 + 1)) := by
    simp only [wSB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  have hvs : VsB.size vs ≤ n := by omega
  have h0 : WalkSmall n (r₀, c₀, [], false) := ⟨by dsimp only; omega, by dsimp only; omega, by simp⟩
  have hst : stateAfter (walkClientProgram strip).run (vs, (r₀, c₀, [], false)) consumed =
      (vs, consumed.foldl (fun w _ => walkStep strip vs w) (r₀, c₀, [], false)) :=
    walkClient_foldl strip vs consumed _
  rw [hst]
  obtain ⟨hsm, hlen⟩ := walk_small (strip := strip) hvs consumed _ h0
  have hcons : consumed.length ≤ n := by
    have h1 := congrArg List.length hsplit
    simp only [List.length_append] at h1
    have h2 : vs.length ≤ VsB.size vs := length_le_listBitEncodingSize VB vs
    omega
  have hws := walkState_size_le hsm
  set wk := consumed.foldl (fun w _ => walkStep strip vs w) (r₀, c₀, [], false) with hwk
  have e4 : WIB.size (vs, wk) = 2 * VsB.size vs + 1 + wSB.size wk := prodBitEncoding_size _ _ _
  set L := wk.2.2.1.length
  have hL : L ≤ n := by simp only [List.length_nil] at hlen; omega
  have hm : L * (6 * n + 6) ≤ n * (6 * n + 6) := Nat.mul_le_mul_right _ hL
  have e5 : walkCapC * (n + 1) ^ 2 = 64 * (n * n) + 128 * n + 64 := by unfold walkCapC; ring
  have e6 : n * (6 * n + 6) = 6 * (n * n) + 6 * n := by ring
  show WIB.size (vs, wk) ≤ walkCapC * (n + 1) ^ 2
  rw [e4, e5]
  omega

end Walk

/-! ## Stems -/

/-- The input of the walk along the stem of an original dart. -/
def stemInProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) (List MacroVertex × (ℕ × ℕ)) (prodBitEncoding VsB NB)
    (prodBitEncoding VsB (prodBitEncoding NB NB)) :=
  let o : Program (List MacroVertex × ℕ) ℕ (prodBitEncoding VsB NB) NB := projectSecond VsB NB
  (projectFirst VsB NB).fanout ((addP (addP o o) o).fanout (cornerIdxProgram C))

/-- **The walk along the stem of an original dart**, through the strips of its shore. -/
def stemWalkProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) WalkState (prodBitEncoding VsB NB) wSB :=
  ifProgram (readShoreProgram C) ((walkFromProgram C.stripT).comp (stemInProgram C)) ((walkFromProgram C.stripF).comp (stemInProgram C))

/-- Running the program `stemWalkProgram C` on `(vs,o)` returns `stemWalk C vs o`. -/
@[simp] theorem stemWalkProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (stemWalkProgram C).run (vs,o) = stemWalk C vs o := by
  have h3 : o + o + o = legName o := by unfold legName; omega
  unfold stemWalkProgram stemWalk
  rw [ifProgram_run, readShoreProgram_run]
  cases readShore C vs o <;>
    simp [stemInProgram, walkFromProgram_run, cornerIdxProgram_run, addP_run, h3, CoreLabels.strip]

/-- **The root of the stem of an original dart.** -/
def readRootProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) ℕ (prodBitEncoding VsB NB) NB :=
  (projectFirst NB _).comp (stemWalkProgram C)

/-- Running the program `readRootProgram C` on `(vs,o)` returns `readRoot C vs o`. -/
@[simp] theorem readRootProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readRootProgram C).run (vs,o) = readRoot C vs o := by
  simp [readRootProgram, readRoot]

/-- **The links of the stem of an original dart.** -/
def readStemProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) (List StripLink) (prodBitEncoding VsB NB)
    (listBitEncoding LinkB) :=
  (projectFirst (listBitEncoding LinkB) BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (stemWalkProgram C)))

/-- Running the program `readStemProgram C` on `(vs,o)` returns `readStem C vs o`. -/
@[simp] theorem readStemProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readStemProgram C).run (vs,o) = readStem C vs o := by
  simp [readStemProgram, readStem]

/-- **The legs of the COPY node at the root of the stem of an original dart.** -/
def readLegsProgram (C : CoreLabels) : Program (List MacroVertex × ℕ) (List ℕ) (prodBitEncoding VsB NB) (listBitEncoding NB) :=
  let w := stemWalkProgram C
  optCaseE (portNodeProgram.comp ((projectFirst VsB NB).fanout (((projectFirst NB _).comp w).fanout
      ((projectFirst NB _).comp ((projectSecond NB _).comp w)))))
    (portNamesProgram.comp (foundNode (prodBitEncoding VsB NB))) (constant _ (listBitEncoding NB) [])

/-- Running the program `readLegsProgram C` on `(vs,o)` returns `readLegs C vs o`. -/
@[simp] theorem readLegsProgram_run (C : CoreLabels) (vs : List MacroVertex) (o : ℕ) :
    (readLegsProgram C).run (vs,o) = readLegs C vs o := by
  simp only [readLegsProgram, optCaseE_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    stemWalkProgram_run, portNodeProgram_run, readLegs]
  cases portNode? vs (stemWalk C vs o).1 (stemWalk C vs o).2.1 <;> simp [constant_run]

end SymPlGH.Record.Direct.CoreProg
