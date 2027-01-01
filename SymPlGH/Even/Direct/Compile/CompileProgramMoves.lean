module

public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Complexity.Structured.FramedListLookup
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Programs for the moves of the elimination

See Section 14. The moves of the greedy elimination on tokens are
structured programs: the identity of a row (`idRowProgram`), `k` rotations of a node in closed
form (`rotKT_closed`, `rotProgram`), the cap at the front of a node, the fusion of two nodes, the
cap of a loop, one step of the elimination (`elimStepProgram`, whose run is `elimStepT`) and the
closing tensor product (`closeProgram`). The context of every move is the number `e0` of an empty
word and the ribbon address table, read as two lists (`tblAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct

/-- The context of the moves: the address of an empty word, the ribbon names and their addresses. -/
abbrev Ctx := ℕ × (List ℕ × List ℕ)

/-- The bit encoding of a list of naturals. -/
abbrev LNB : BitEncoding (List ℕ) := listBitEncoding natBitEncoding
/-- The bit encoding of the context of the moves. -/
abbrev CtxB : BitEncoding Ctx := prodBitEncoding NB (prodBitEncoding LNB LNB)

/-- The address of a ribbon in a table given by its keys and values (`0` off the table). -/
def tblAddr (keys vals : List ℕ) (e : ℕ) : ℕ := vals[keys.idxOf e]?.getD 0

/-- The address map of a context. -/
abbrev ctxAddr (c : Ctx) : ℕ → ℕ := tblAddr c.2.1 c.2.2

/-- Looking up in a table with default zero is the table address. -/
theorem lookup_eq_tblAddr : ∀ (t : List (ℕ × ℕ)) (e : ℕ), (t.lookup e).getD 0 = tblAddr (t.map Prod.fst) (t.map Prod.snd) e
  | [], _ => rfl
  | a :: t, e => by
    by_cases h : e = a.1
    · subst h
      simp [List.lookup, tblAddr]
    · have hb : (e == a.1) = false := by simp [h]
      have hi : (a.1 :: t.map Prod.fst).idxOf e = (t.map Prod.fst).idxOf e + 1 := by
        rw [List.idxOf_cons]
        simp [Ne.symm h]
      simp only [List.lookup, hb, List.map_cons, tblAddr, hi, List.getElem?_cons_succ]
      exact lookup_eq_tblAddr t e

/-! ## Small programs -/

section Small

variable {I : Type} {eI : BitEncoding I}

/-- Run a program on the input paired with an intermediate value. -/
def letProgram {A O : Type} {eA : BitEncoding A} {eO : BitEncoding O} (a : Program I A eI eA)
    (b : Program (A × I) O (prodBitEncoding eA eI) eO) : Program I O eI eO :=
  b.comp (a.fanout (Program.identity eI))

/-- Running the program `letProgram a b` on `i` returns `b.run (a.run i,i)`. -/
@[simp] theorem letProgram_run {A O : Type} {eA : BitEncoding A} {eO : BitEncoding O} (a : Program I A eI eA)
    (b : Program (A × I) O (prodBitEncoding eA eI) eO) (i : I) : (letProgram a b).run i = b.run (a.run i,i) := by
  simp [letProgram]

/-- Cons a token on a token list. -/
def consP (a : Program I CToken eI ctokenBits) (r : Program I (List CToken) eI TB) : Program I (List CToken) eI TB :=
  (consFramedList ctokenBits).comp (a.fanout r)

/-- Running the program `consP a r` on `i` returns `a.run i :: r.run i`. -/
@[simp] theorem consP_run (a : Program I CToken eI ctokenBits) (r : Program I (List CToken) eI TB) (i : I) :
    (consP a r).run i = a.run i :: r.run i := by
  simp [consP]

/-- Append two token lists. -/
def appP (a b : Program I (List CToken) eI TB) : Program I (List CToken) eI TB :=
  (appendFramedList ctokenBits).comp (a.fanout b)

/-- Running the program `appP a b` on `i` returns `a.run i ++ b.run i`. -/
@[simp] theorem appP_run (a b : Program I (List CToken) eI TB) (i : I) : (appP a b).run i = a.run i ++ b.run i := by
  simp [appP, appendFramedList_run]

/-- A fixed token. -/
abbrev tokC (t : CToken) : Program I CToken eI ctokenBits := constant eI ctokenBits t

/-- The empty token list. -/
abbrev nilProgram : Program I (List CToken) eI TB := constant eI TB []

/-- The token of tag `tag` on a computed port. -/
def tokOn (tag : ℕ) (w : Program I (ℕ × Bool) eI PB) : Program I CToken eI ctokenBits :=
  (constant eI NB tag).fanout ((constant eI NB 0).fanout (w.fanout (constant eI PB (0,false))))

/-- Running the program `tokOn tag w` on `i` returns `(tag,0,w.run i,(0,false))`. -/
@[simp] theorem tokOn_run (tag : ℕ) (w : Program I (ℕ × Bool) eI PB) (i : I) :
    (tokOn tag w).run i = (tag,0,w.run i,(0,false)) := by
  simp [tokOn, constant_run]

end Small

/-- `(p, c) ↦ portAt (ctxAddr c) p`. -/
def portAtProgram : Program ((ℕ × Bool) × Ctx) (ℕ × Bool) (prodBitEncoding PB CtxB) PB :=
  ((firstValueForKey NB NB 0).comp (((projectFirst NB BB).comp (projectFirst PB CtxB)).fanout
      ((projectSecond NB (prodBitEncoding LNB LNB)).comp (projectSecond PB CtxB)))).fanout
    ((projectSecond NB BB).comp (projectFirst PB CtxB))

/-- Running the program `portAtProgram` on `(p,c)` returns `portAt (ctxAddr c) p`. -/
@[simp] theorem portAtProgram_run (p : ℕ × Bool) (c : Ctx) : portAtProgram.run (p,c) = portAt (ctxAddr c) p := by
  obtain ⟨e0,keys,vals⟩ := c
  simp [portAtProgram, portAt, tblAddr, projectFirst_run, projectSecond_run, firstValueForKey_run]

/-- A constant program runs as a constant function. -/
theorem constant_run_fun {I O : Type} (eI : BitEncoding I) (eO : BitEncoding O) (v : O) :
    (constant eI eO v).run = fun _ => v := funext fun i => constant_run eI eO v i

/-- **The tokens of the identity of a row.** -/
def idRowProgram : Program (List (ℕ × Bool) × Ctx) (List CToken) (prodBitEncoding RB CtxB) TB :=
  appP ((mapFramedList (tokOn 3 portAtProgram)).comp (attachRetainedToFramedList PB CtxB))
    (consP (tokOn 3 (((projectFirst NB (prodBitEncoding LNB LNB)).comp (projectSecond RB CtxB)).fanout
        (constant _ BB false)))
      ((mapFramedList (constant PB ctokenBits tensTok)).comp (projectFirst RB CtxB)))

/-- Running the program `idRowProgram` on `(row,c)` returns `idRowT c.1 (ctxAddr c) row`. -/
@[simp] theorem idRowProgram_run (row : List (ℕ × Bool)) (c : Ctx) :
    idRowProgram.run (row,c) = idRowT c.1 (ctxAddr c) row := by
  simp [idRowProgram, idRowT, mapFramedList_run, constant_run_fun, projectFirst_run, projectSecond_run,
    Function.comp_def]

/-! ## Rotations in closed form -/

section Closed

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- The tokens put before a node by its rotation at a port. -/
def preChunkT (p : ℕ × Bool) : List CToken := [cupTok (mate (portAt addr p)), idTok (mate (portAt addr p))]

/-- The tokens put after a node by its rotation at a port, the rest of the row being `rest`. -/
def postChunkT (p : ℕ × Bool) (rest : List (ℕ × Bool)) : List CToken :=
  [tensTok, idTok (portAt addr p), tensTok, compTok, capTok (portAt addr p)] ++ idRowT e0 addr rest ++
    [tensTok, idTok (portAt addr p), tensTok, compTok]

/-- The tokens of a rotated node are the prefix chunk, the old tokens and the suffix chunk. -/
theorem rotNodeT_eq (p : ℕ × Bool) (row : List (ℕ × Bool)) (t : List CToken) :
    rotNodeT e0 addr p row t = preChunkT addr p ++ t ++ postChunkT e0 addr p row := by
  simp [rotNodeT, preChunkT, postChunkT]

/-- Indexed maps agree when their functions agree below the length. -/
theorem mapIdx_congr_lt {α β : Type} (l : List α) (f g : ℕ → α → β) (h : ∀ i < l.length, ∀ a, f i a = g i a) :
    l.mapIdx f = l.mapIdx g :=
  List.mapIdx_eq_mapIdx_iff.mpr fun i hi => h i hi _

/-- **`k` rotations of a node in closed form**, for `k` at most the length of its row. -/
theorem rotKT_closed : ∀ (k : ℕ) (row : List (ℕ × Bool)) (t : List CToken), k ≤ row.length →
    rotKT e0 addr k (row,t) = (row.drop k ++ row.take k,
      (row.take k).reverse.flatMap (preChunkT addr) ++ t ++
        ((row.take k).mapIdx fun i q => postChunkT e0 addr q (row.drop (i+1) ++ row.take i)).flatten)
  | 0, row, t, _ => by simp [rotKT]
  | k + 1, [], t, h => by simp at h
  | k + 1, p :: r, t, h => by
    have hk : k ≤ r.length := by simpa using h
    rw [rotKT, rotKT_closed k (r ++ [p]) _ (by simp; omega), rotNodeT_eq]
    have ht : (r ++ [p]).take k = r.take k := List.take_append_of_le_length hk
    have hd : (r ++ [p]).drop k = r.drop k ++ [p] := List.drop_append_of_le_length hk
    rw [ht, hd]
    have post : ((r.take k).mapIdx fun i q => postChunkT e0 addr q ((r ++ [p]).drop (i+1) ++ (r ++ [p]).take i)) =
        ((r.take k).mapIdx fun i q => postChunkT e0 addr q ((p :: r).drop (i+1+1) ++ (p :: r).take (i+1))) := by
      apply mapIdx_congr_lt
      intro i hi a
      have hi' : i + 1 ≤ r.length := by
        have := List.length_take_le k r
        omega
      rw [List.drop_append_of_le_length hi', List.take_append_of_le_length (by omega)]
      simp
    rw [post]
    simp [List.mapIdx_cons]

end Closed

/-- `(i, q), (row, c) ↦` the tokens after the rotation at the `i`-th port `q` of `row`. -/
def postEntryProgram : Program ((ℕ × (ℕ × Bool)) × (List (ℕ × Bool) × Ctx)) (List CToken)
    (prodBitEncoding (prodBitEncoding NB PB) (prodBitEncoding RB CtxB)) TB :=
  let I := prodBitEncoding (prodBitEncoding NB PB) (prodBitEncoding RB CtxB)
  let i : Program _ ℕ I NB := (projectFirst NB PB).comp (projectFirst _ _)
  let q : Program _ (ℕ × Bool) I PB := (projectSecond NB PB).comp (projectFirst _ _)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB CtxB).comp (projectSecond _ _)
  let c : Program _ Ctx I CtxB := (projectSecond RB CtxB).comp (projectSecond _ _)
  let w : Program _ (ℕ × Bool) I PB := portAtProgram.comp (q.fanout c)
  let rest : Program _ (List (ℕ × Bool)) I RB :=
    (appendFramedList PB).comp (((dropVariableFramedList PB).comp ((add.comp (i.fanout (constant I NB 1))).fanout row)).fanout
      ((takeFramedList PB).comp (i.fanout row)))
  consP (tokC tensTok) (consP (tokOn 3 w) (consP (tokC tensTok) (consP (tokC compTok) (consP (tokOn 5 w)
    (appP (idRowProgram.comp (rest.fanout c))
      (consP (tokC tensTok) (consP (tokOn 3 w) (consP (tokC tensTok) (consP (tokC compTok) nilProgram)))))))))

/-- Running the program `postEntryProgram` on `(x,(row,c))` returns `postChunkT c.1 (ctxAddr c) x.2
(row.drop (x.1+1) ++ row.take x.1)`. -/
@[simp] theorem postEntryProgram_run (x : ℕ × (ℕ × Bool)) (row : List (ℕ × Bool)) (c : Ctx) :
    postEntryProgram.run (x,(row,c)) = postChunkT c.1 (ctxAddr c) x.2 (row.drop (x.1+1) ++ row.take x.1) := by
  simp [postEntryProgram, postChunkT, add_run, projectFirst_run, projectSecond_run]

/-- `(p, c) ↦` the tokens before a node rotated at `p`. -/
def preEntryProgram : Program ((ℕ × Bool) × Ctx) (List CToken) (prodBitEncoding PB CtxB) TB :=
  consP (tokOn 4 (matePort.comp portAtProgram)) (consP (tokOn 3 (matePort.comp portAtProgram)) nilProgram)

/-- Running the program `preEntryProgram` on `(p,c)` returns `preChunkT (ctxAddr c) p`. -/
@[simp] theorem preEntryProgram_run (p : ℕ × Bool) (c : Ctx) :
    preEntryProgram.run (p,c) = preChunkT (ctxAddr c) p := by
  simp [preEntryProgram, preChunkT]

/-- Mapping after pairing with indices is an indexed map. -/
theorem map_mapIdx_pair {α β : Type} (l : List α) (g : ℕ × α → β) :
    (l.mapIdx fun i a => (i,a)).map g = l.mapIdx fun i a => g (i,a) := by
  apply List.ext_getElem <;> simp

/-- **`k` rotations of a node**, input `((k, node), c)`. -/
def rotProgram : Program ((ℕ × TNode) × Ctx) TNode (prodBitEncoding (prodBitEncoding NB NodeB) CtxB) NodeB :=
  let I := prodBitEncoding (prodBitEncoding NB NodeB) CtxB
  let k : Program _ ℕ I NB := (projectFirst NB NodeB).comp (projectFirst _ _)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB TB).comp ((projectSecond NB NodeB).comp (projectFirst _ _))
  let t : Program _ (List CToken) I TB := (projectSecond RB TB).comp ((projectSecond NB NodeB).comp (projectFirst _ _))
  let c : Program _ Ctx I CtxB := projectSecond _ _
  let taken : Program _ (List (ℕ × Bool)) I RB := (takeFramedList PB).comp (k.fanout row)
  let rowOut : Program _ (List (ℕ × Bool)) I RB :=
    (appendFramedList PB).comp (((dropVariableFramedList PB).comp (k.fanout row)).fanout taken)
  let pre : Program _ (List CToken) I TB :=
    (flattenFramedList ctokenBits).comp ((mapFramedList preEntryProgram).comp
      ((attachRetainedToFramedList PB CtxB).comp (((reverseFramedList PB).comp taken).fanout c)))
  let post : Program _ (List CToken) I TB :=
    (flattenFramedList ctokenBits).comp ((mapFramedList postEntryProgram).comp
      ((attachRetainedToFramedList (prodBitEncoding NB PB) (prodBitEncoding RB CtxB)).comp
        (((enumerateFramedList PB).comp taken).fanout (row.fanout c))))
  rowOut.fanout (appP (appP pre t) post)

/-- Under `hk`, running the program `rotProgram` on `((k,x),c)` returns `rotKT c.1 (ctxAddr c) k x`. -/
theorem rotProgram_run (k : ℕ) (x : TNode) (c : Ctx) (hk : k ≤ x.1.length) :
    rotProgram.run ((k,x),c) = rotKT c.1 (ctxAddr c) k x := by
  obtain ⟨row,t⟩ := x
  rw [rotKT_closed _ _ k row t hk]
  simp only [rotProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    appendFramedList_run, dropVariableFramedList_run, takeFramedList_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, reverseFramedList_run, enumerateFramedList_run, List.map_map, Function.comp_def,
    preEntryProgram_run, postEntryProgram_run]
  rw [map_mapIdx_pair (row.take k) (fun x => postChunkT c.1 (ctxAddr c) x.2 (row.drop (x.1+1) ++ row.take x.1))]
  simp [List.flatMap]

/-! ## Caps, fusions, steps -/

/-- The tokens of a cap at the front of a node, input `((p', (row, t)), c)`. -/
def capNodeProgram : Program (((ℕ × Bool) × TNode) × Ctx) (List CToken)
    (prodBitEncoding (prodBitEncoding PB NodeB) CtxB) TB :=
  let I := prodBitEncoding (prodBitEncoding PB NodeB) CtxB
  let p : Program _ (ℕ × Bool) I PB := (projectFirst PB NodeB).comp (projectFirst _ _)
  let row : Program _ (List (ℕ × Bool)) I RB := (projectFirst RB TB).comp ((projectSecond PB NodeB).comp (projectFirst _ _))
  let t : Program _ (List CToken) I TB := (projectSecond RB TB).comp ((projectSecond PB NodeB).comp (projectFirst _ _))
  let c : Program _ Ctx I CtxB := projectSecond _ _
  appP t (consP (tokOn 5 (portAtProgram.comp (p.fanout c)))
    (appP (idRowProgram.comp (row.fanout c)) (consP (tokC tensTok) (consP (tokC compTok) nilProgram))))

/-- Running the program `capNodeProgram` on `((p,x),c)` returns `capNodeT c.1 (ctxAddr c) p x.1
x.2`. -/
@[simp] theorem capNodeProgram_run (p : ℕ × Bool) (x : TNode) (c : Ctx) :
    capNodeProgram.run ((p,x),c) = capNodeT c.1 (ctxAddr c) p x.1 x.2 := by
  simp [capNodeProgram, capNodeT, projectFirst_run, projectSecond_run]

/-- The rows after the fusion of two rows: `x.1 ++ y.1` and the tokens `x.2 ++ y.2 ++ [tensTok]`. -/
def tensorNodes : Program (TNode × TNode) TNode (prodBitEncoding NodeB NodeB) NodeB :=
  ((appendFramedList PB).comp (((projectFirst RB TB).comp (projectFirst NodeB NodeB)).fanout
      ((projectFirst RB TB).comp (projectSecond NodeB NodeB)))).fanout
    (appP (appP ((projectSecond RB TB).comp (projectFirst NodeB NodeB)) ((projectSecond RB TB).comp (projectSecond NodeB NodeB)))
      (consP (tokC tensTok) nilProgram))

/-- Running the program `tensorNodes` on `(x,y)` returns `(x.1 ++ y.1,x.2 ++ y.2 ++ [tensTok])`. -/
@[simp] theorem tensorNodes_run (x y : TNode) : tensorNodes.run (x,y) = (x.1 ++ y.1,x.2 ++ y.2 ++ [tensTok]) := by
  simp [tensorNodes, projectFirst_run, projectSecond_run, appendFramedList_run]

/-- **The fusion of two nodes**, input `((p, (x, y)), c)`. -/
def fuseProgram : Program (((ℕ × Bool) × (TNode × TNode)) × Ctx) TNode
    (prodBitEncoding (prodBitEncoding PB (prodBitEncoding NodeB NodeB)) CtxB) NodeB :=
  let I := prodBitEncoding (prodBitEncoding PB (prodBitEncoding NodeB NodeB)) CtxB
  let p : Program _ (ℕ × Bool) I PB := (projectFirst PB _).comp (projectFirst _ _)
  let x : Program _ TNode I NodeB := (projectFirst NodeB NodeB).comp ((projectSecond PB _).comp (projectFirst _ _))
  let y : Program _ TNode I NodeB := (projectSecond NodeB NodeB).comp ((projectSecond PB _).comp (projectFirst _ _))
  let c : Program _ Ctx I CtxB := projectSecond _ _
  let xi : Program _ ℕ I NB := add.comp (((firstIndexFramedList PB).comp (p.fanout ((projectFirst RB TB).comp x))).fanout
    (constant I NB 1))
  let yi : Program _ ℕ I NB := (firstIndexFramedList PB).comp ((matePort.comp p).fanout ((projectFirst RB TB).comp y))
  let xr : Program _ TNode I NodeB := rotProgram.comp ((xi.fanout x).fanout c)
  let yr : Program _ TNode I NodeB := rotProgram.comp ((yi.fanout y).fanout c)
  -- the pair of rotated nodes, then the third rotation
  let I2 := prodBitEncoding (prodBitEncoding NodeB NodeB) I
  let xr2 : Program _ TNode I2 NodeB := (projectFirst NodeB NodeB).comp (projectFirst _ _)
  let tk : Program _ ℕ I2 NB := subtract.comp (((lengthFramedList PB).comp ((projectFirst RB TB).comp xr2)).fanout
    (constant I2 NB 1))
  let tr : Program _ TNode I2 NodeB := rotProgram.comp ((tk.fanout (tensorNodes.comp (projectFirst _ _))).fanout
    (c.comp (projectSecond _ _)))
  let I3 := prodBitEncoding NodeB I2
  let dropped : Program _ (List (ℕ × Bool)) I3 RB := (dropVariableFramedList PB).comp ((constant I3 NB 2).fanout
    ((projectFirst RB TB).comp (projectFirst _ _)))
  let pI3 : Program _ (ℕ × Bool) I3 PB := p.comp ((projectSecond _ _).comp (projectSecond _ _))
  let cI3 : Program _ Ctx I3 CtxB := c.comp ((projectSecond _ _).comp (projectSecond _ _))
  let out : Program _ TNode I3 NodeB := dropped.fanout (capNodeProgram.comp
    (((matePort.comp pI3).fanout (dropped.fanout ((projectSecond RB TB).comp (projectFirst _ _)))).fanout cI3))
  letProgram (xr.fanout yr) (letProgram tr out)

/-- Under `hp`, running the program `fuseProgram` on `((p,(x,y)),c)` returns `fuseNodesT c.1
(ctxAddr c) p.1 p.2 x y`. -/
theorem fuseProgram_run (p : ℕ × Bool) (x y : TNode) (c : Ctx) (hp : p ∈ x.1) :
    fuseProgram.run ((p,(x,y)),c) = fuseNodesT c.1 (ctxAddr c) p.1 p.2 x y := by
  obtain ⟨e,b⟩ := p
  have hx : x.1.idxOf (e,b) + 1 ≤ x.1.length := List.idxOf_lt_length_iff.mpr hp
  have hy : y.1.idxOf (e,!b) ≤ y.1.length := List.idxOf_le_length
  simp only [fuseProgram, letProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, add_run, constant_run, matePort_run, lengthFramedList_run, subtract_run,
    tensorNodes_run, dropVariableFramedList_run, capNodeProgram_run]
  rw [rotProgram_run _ _ _ hx, rotProgram_run _ _ _ hy, rotProgram_run]
  · rfl
  · simp only [List.length_append]
    omega

/-- **The cap of a loop of a node**, input `((p, x), c)`. -/
def capLoopProgram : Program (((ℕ × Bool) × TNode) × Ctx) TNode (prodBitEncoding (prodBitEncoding PB NodeB) CtxB) NodeB :=
  let I := prodBitEncoding (prodBitEncoding PB NodeB) CtxB
  let p : Program _ (ℕ × Bool) I PB := (projectFirst PB NodeB).comp (projectFirst _ _)
  let x : Program _ TNode I NodeB := (projectSecond PB NodeB).comp (projectFirst _ _)
  let c : Program _ Ctx I CtxB := projectSecond _ _
  let xi : Program _ ℕ I NB := (firstIndexFramedList PB).comp (p.fanout ((projectFirst RB TB).comp x))
  let xr : Program _ TNode I NodeB := rotProgram.comp ((xi.fanout x).fanout c)
  let I2 := prodBitEncoding NodeB I
  let dropped : Program _ (List (ℕ × Bool)) I2 RB := (dropVariableFramedList PB).comp ((constant I2 NB 2).fanout
    ((projectFirst RB TB).comp (projectFirst _ _)))
  let out : Program _ TNode I2 NodeB := dropped.fanout (capNodeProgram.comp
    (((matePort.comp (p.comp (projectSecond _ _))).fanout (dropped.fanout ((projectSecond RB TB).comp (projectFirst _ _)))).fanout
      (c.comp (projectSecond _ _))))
  letProgram xr out

/-- Running the program `capLoopProgram` on `((p,x),c)` returns `capLoopT c.1 (ctxAddr c) p.1 p.2
x`. -/
theorem capLoopProgram_run (p : ℕ × Bool) (x : TNode) (c : Ctx) :
    capLoopProgram.run ((p,x),c) = capLoopT c.1 (ctxAddr c) p.1 p.2 x := by
  obtain ⟨e,b⟩ := p
  have hx : x.1.idxOf (e,b) ≤ x.1.length := List.idxOf_le_length
  simp only [capLoopProgram, letProgram_run, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    firstIndexFramedList_run, constant_run, matePort_run, dropVariableFramedList_run, capNodeProgram_run]
  rw [rotProgram_run _ _ _ hx]
  rfl

/-- **One step of the elimination**, input `(nodes, c)`. -/
def elimStepProgram : Program (List TNode × Ctx) (List TNode) (prodBitEncoding nodesB CtxB) nodesB :=
  let I := prodBitEncoding nodesB CtxB
  let nodes : Program _ (List TNode) I nodesB := projectFirst _ _
  let c : Program _ Ctx I CtxB := projectSecond _ _
  let FB := prodBitEncoding PB (prodBitEncoding NodeB (prodBitEncoding NodeB nodesB))
  let CB := prodBitEncoding PB (prodBitEncoding NodeB nodesB)
  let fused : Program (((ℕ × Bool) × TNode × TNode × List TNode) × (List TNode × Ctx)) (List TNode)
      (prodBitEncoding FB I) nodesB :=
    (consFramedList NodeB).comp ((fuseProgram.comp
      ((((projectFirst PB _).comp (projectFirst _ _)).fanout
        (((projectFirst NodeB _).comp ((projectSecond PB _).comp (projectFirst _ _))).fanout
          ((projectFirst NodeB nodesB).comp ((projectSecond NodeB _).comp ((projectSecond PB _).comp (projectFirst _ _)))))).fanout
        (c.comp (projectSecond _ _)))).fanout
      ((projectSecond NodeB nodesB).comp ((projectSecond NodeB _).comp ((projectSecond PB _).comp (projectFirst _ _)))))
  let capped : Program (((ℕ × Bool) × TNode × List TNode) × (List TNode × Ctx)) (List TNode)
      (prodBitEncoding CB I) nodesB :=
    (consFramedList NodeB).comp ((capLoopProgram.comp
      ((((projectFirst PB _).comp (projectFirst _ _)).fanout
        ((projectFirst NodeB nodesB).comp ((projectSecond PB _).comp (projectFirst _ _)))).fanout
        (c.comp (projectSecond _ _)))).fanout
      ((projectSecond NodeB nodesB).comp ((projectSecond PB _).comp (projectFirst _ _))))
  optCase (fuseSplitProgram.comp nodes) ((0,false),([],[]),([],[]),[]) fused
    (optCase (capSplitProgram.comp nodes) ((0,false),([],[]),[]) capped nodes)

/-- Running the program `elimStepProgram` on `(nodes,c)` returns `elimStepT c.1 (ctxAddr c) nodes`. -/
theorem elimStepProgram_run (nodes : List TNode) (c : Ctx) :
    elimStepProgram.run (nodes,c) = elimStepT c.1 (ctxAddr c) nodes := by
  simp only [elimStepProgram]
  rw [optCase_run]
  simp only [Program.comp_run, projectFirst_run, fuseSplitProgram_run]
  unfold elimStepT
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    have hp := (fuseSplit_spec hf).2.1
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, consFramedList_run]
    rw [fuseProgram_run _ _ _ _ hp]
  | none =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, projectFirst_run, capSplitProgram_run]
    cases capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, consFramedList_run]
      rw [capLoopProgram_run]
    | none => rfl

/-- The tokens of closed nodes are the node tokens, an identity token, and one tensor token per
node. -/
theorem closeNodesT_eq (e0 : ℕ) : ∀ nodes : List TNode,
    closeNodesT e0 nodes = (nodes.map Prod.snd).flatten ++ idTok (e0,false) :: nodes.map fun _ => tensTok
  | [] => rfl
  | x :: rest => by
    rw [closeNodesT, closeNodesT_eq e0 rest]
    simp [List.map_const']
    rw [← List.replicate_succ', List.replicate_succ]

/-- **The tokens of the tensor product of the nodes**, input `(e0, nodes)`. -/
def closeProgram : Program (ℕ × List TNode) (List CToken) (prodBitEncoding NB nodesB) TB :=
  appP ((flattenFramedList ctokenBits).comp ((mapFramedList (projectSecond RB TB)).comp (projectSecond NB nodesB)))
    (consP (tokOn 3 ((projectFirst NB nodesB).fanout (constant _ BB false)))
      ((mapFramedList (constant NodeB ctokenBits tensTok)).comp (projectSecond NB nodesB)))

/-- Running the program `closeProgram` on `(e0,nodes)` returns `closeNodesT e0 nodes`. -/
@[simp] theorem closeProgram_run (e0 : ℕ) (nodes : List TNode) :
    closeProgram.run (e0,nodes) = closeNodesT e0 nodes := by
  rw [closeNodesT_eq]
  simp only [closeProgram, appP_run, consP_run, tokOn_run, Program.comp_run, Program.fanout_run, flattenFramedList_run,
    mapFramedList_run, projectFirst_run, projectSecond_run, constant_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
