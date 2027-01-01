module

public import SymPlGH.Even.Direct.Compile.CompileProgramCuts
public import SymPlGH.Even.Direct.Replay.ReplayStepFlat

/-!
# The steps of the forward replay as programs

Lemma 14.34 (the forward calculation). The forward replay on the decorated word program with its
address table (`stepT`) is built from frozen pieces (`pieceFrozen`, a cut of the program followed by one node) and
pushed concatenations. Each is a program: a frozen piece (`pieceFrozenProgram`), the slice of a ribbon at an interval
(`sliceTProgram`), the writing of a word over an interval (`writeTProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The encoding of a table state: the program and its address table. -/
abbrev TSB : BitEncoding TableState := prodBitEncoding decoProgramBits tableB

/-- The encoding of an address in a program. -/
abbrev pNB : BitEncoding (DecoProgram × ℕ) := prodBitEncoding decoProgramBits NB

/-- **A frozen piece** (`pieceFrozen`), input `(ps, (i, k, front))`. -/
def pieceFrozenProgram : Program (DecoProgram × (ℕ × ℕ × Bool)) (DecoProgram × ℕ) pInB pNB :=
  pushCopyProgram.comp (pieceProgram.fanout (constant pInB NB 0))

/-- Running the program `pieceFrozenProgram` on `(ps,(i,k,f))` returns `pieceFrozen ps i k f`. -/
theorem pieceFrozenProgram_run (ps : DecoProgram) (i k : ℕ) (f : Bool) :
    pieceFrozenProgram.run (ps,(i,k,f)) = pieceFrozen ps i k f := by
  simp only [pieceFrozenProgram, Program.comp_run, Program.fanout_run, constant_run, pieceProgram_run]
  rfl

/-- **The slice of a ribbon at an interval** (`sliceD` of the state of a table), input `(ts, iv)`. -/
def sliceTProgram : Program (TableState × (ℕ × ℕ × ℕ)) (DecoProgram × ℕ) (prodBitEncoding TSB CodeB) pNB :=
  let I := prodBitEncoding TSB CodeB
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp (projectFirst _ _)
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ _).comp (projectFirst _ _)
  let r : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let o : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let n : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let addr : Program _ ℕ I NB := tableAddrProgram.comp (r.fanout tbl)
  let d : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (ps.fanout (addr.fanout (o.fanout (constant I BB false))))
  pieceFrozenProgram.comp ((projectFirst _ NB).comp d |>.fanout
    (((projectSecond _ NB).comp d).fanout (n.fanout (constant I BB true))))

/-- Running the program `sliceTProgram` on `(ts,iv)` returns `sliceD ts.toState iv`. -/
theorem sliceTProgram_run (ts : TableState) (iv : WiringInterval) :
    sliceTProgram.run (ts,iv) = sliceD ts.toState iv := by
  simp only [sliceTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, tableAddrProgram_run, pieceFrozenProgram_run]
  rfl

/-- `(ps, a) ↦ push ps (.dual a)`. -/
def pushDualProgram : Program (DecoProgram × ℕ) (DecoProgram × ℕ) pNB pNB :=
  let I := pNB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let a : Program _ ℕ I NB := projectSecond _ _
  let codes : Program _ (List (ℕ × ℕ × ℕ × ℕ × Bool)) I (listBitEncoding dCB) :=
    (singletonFramedList dCB).comp ((constant I NB 3).fanout (a.fanout ((constant I NB 0).fanout
      ((constant I NB 0).fanout (constant I BB false)))))
  let node : Program _ DecoProgram I decoProgramBits :=
    Structured.Program.ofEncodedWord decoProgramBits ((encodeAsBits (listBitEncoding dCB)).comp codes)
      (fun x => [DecoNode.dual x.2]) fun x => by
        simp only [Program.comp_run, encodeAsBits_run]
        have : codes.run x = [DecoNode.dual x.2].map decoNodeCode := by
          simp [codes, constant_run, projectSecond_run, decoNodeCode, a]
        rw [this]
        exact listBitEncoding_encode_map_of_encode_eq decoNodeBits dCB decoNodeCode (fun _ => rfl) _
  ((appendFramedList decoNodeBits).comp (ps.fanout node)).fanout ((lengthFramedList decoNodeBits).comp ps)

/-- Running the program `pushDualProgram` on `(ps,a)` returns `push ps (.dual a)`. -/
theorem pushDualProgram_run (ps : DecoProgram) (a : ℕ) : pushDualProgram.run (ps,a) = push ps (.dual a) := by
  simp [pushDualProgram, push, projectFirst_run, appendFramedList_run, lengthFramedList_run]

/-- The writing of a word over an interval (`writeT`), input `((ts, pc), iv)`. -/
def writeTProgram : Program ((TableState × (DecoProgram × ℕ)) × (ℕ × ℕ × ℕ)) TableState
    (prodBitEncoding (prodBitEncoding TSB pNB) CodeB) TSB :=
  let I := prodBitEncoding (prodBitEncoding TSB pNB) CodeB
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let pcP : Program _ DecoProgram I decoProgramBits := (projectFirst _ NB).comp ((projectSecond _ _).comp
      (projectFirst _ _))
  let pcA : Program _ ℕ I NB := (projectSecond _ NB).comp ((projectSecond _ _).comp (projectFirst _ _))
  let r : Program _ ℕ I NB := (projectFirst NB _).comp (projectSecond _ _)
  let o : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let n : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp (projectSecond _ _))
  let old : Program _ ℕ I NB := tableAddrProgram.comp (r.fanout tbl)
  let pre : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (pcP.fanout (old.fanout (o.fanout (constant I BB true))))
  let post : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (((projectFirst _ NB).comp pre).fanout (old.fanout
      ((add.comp (o.fanout n)).fanout (constant I BB false))))
  let mid : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp ((((projectFirst _ NB).comp post).fanout ((projectSecond _ NB).comp pre)).fanout pcA)
  let new : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp (mid.fanout ((projectSecond _ NB).comp post))
  ((projectFirst _ NB).comp new).fanout ((consFramedList (prodBitEncoding NB NB)).comp
    ((r.fanout ((projectSecond _ NB).comp new)).fanout tbl))

/-- Running the program `writeTProgram` on `((ts,pc),iv)` returns `writeT ts pc iv`. -/
theorem writeTProgram_run (ts : TableState) (pc : DecoProgram × ℕ) (iv : WiringInterval) :
    writeTProgram.run ((ts,pc),iv) = writeT ts pc iv := by
  simp only [writeTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, add_run, tableAddrProgram_run, pieceFrozenProgram_run, pushCopyProgram_run, consFramedList_run]
  simp only [writeT, writeD, TableState.toState, Function.update_self, pushCopy]
  rfl

/-- The encoding of three intervals. -/
abbrev iV3B : BitEncoding ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := prodBitEncoding CodeB
    (prodBitEncoding CodeB CodeB)

/-- **The cut event** (`cutT`), input `(ts, (a, b, c))`. -/
def cutTProgram : Program (TableState × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) TableState
    (prodBitEncoding TSB iV3B) TSB :=
  let I := prodBitEncoding TSB iV3B
  let ts : Program _ TableState I TSB := projectFirst _ _
  let a : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp (projectSecond _ _)
  let b : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let c : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let bn : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp b)
  let sl : Program _ (DecoProgram × ℕ) I pNB := sliceTProgram.comp (ts.fanout a)
  let t₁ : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (((projectFirst _ NB).comp sl).fanout (((projectSecond _ NB).comp sl).fanout
      (bn.fanout (constant I BB true))))
  let ts₁ : Program _ TableState I TSB := writeTProgram.comp ((ts.fanout t₁).fanout b)
  let t₂ : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (((projectFirst _ _).comp ts₁).fanout (((projectSecond _ NB).comp sl).fanout
      (bn.fanout (constant I BB false))))
  writeTProgram.comp ((ts₁.fanout t₂).fanout c)

/-- Running the program `cutTProgram` on `(ts,(a,b,c))` returns `cutT ts a b c`. -/
theorem cutTProgram_run (ts : TableState) (a b c : WiringInterval) :
    cutTProgram.run (ts,(a,b,c)) = cutT ts a b c := by
  simp only [cutTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    sliceTProgram_run, pieceFrozenProgram_run, writeTProgram_run]
  rfl

/-- **The join event** (`joinT`), input `(ts, (a, b, c))`. -/
def joinTProgram : Program (TableState × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) TableState
    (prodBitEncoding TSB iV3B) TSB :=
  let I := prodBitEncoding TSB iV3B
  let ts : Program _ TableState I TSB := projectFirst _ _
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ _).comp ts
  let a : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp (projectSecond _ _)
  let b : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let c : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let sa : Program _ (DecoProgram × ℕ) I pNB := sliceTProgram.comp (ts.fanout a)
  let sb : Program _ (DecoProgram × ℕ) I pNB :=
    sliceTProgram.comp ((((projectFirst _ NB).comp sa).fanout tbl).fanout b)
  let pc : Program _ (DecoProgram × ℕ) I pNB :=
    pushCopyProgram.comp ((((projectFirst _ NB).comp sb).fanout ((projectSecond _ NB).comp sa)).fanout
      ((projectSecond _ NB).comp sb))
  writeTProgram.comp ((ts.fanout pc).fanout c)

/-- Running the program `joinTProgram` on `(ts,(a,b,c))` returns `joinT ts a b c`. -/
theorem joinTProgram_run (ts : TableState) (a b c : WiringInterval) :
    joinTProgram.run (ts,(a,b,c)) = joinT ts a b c := by
  simp only [joinTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceTProgram_run, pushCopyProgram_run, writeTProgram_run]
  rfl

/-- **The turn event** (`turnT`), input `(ts, (a, b))`. -/
def turnTProgram : Program (TableState × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) TableState
    (prodBitEncoding TSB (prodBitEncoding CodeB CodeB)) TSB :=
  let I := prodBitEncoding TSB (prodBitEncoding CodeB CodeB)
  let ts : Program _ TableState I TSB := projectFirst _ _
  let a : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp (projectSecond _ _)
  let b : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ _).comp (projectSecond _ _)
  let sa : Program _ (DecoProgram × ℕ) I pNB := sliceTProgram.comp (ts.fanout a)
  writeTProgram.comp ((ts.fanout (pushDualProgram.comp sa)).fanout b)

/-- Running the program `turnTProgram` on `(ts,(a,b))` returns `turnT ts a b`. -/
theorem turnTProgram_run (ts : TableState) (a b : WiringInterval) :
    turnTProgram.run (ts,(a,b)) = turnT ts a b := by
  simp only [turnTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceTProgram_run, writeTProgram_run]
  rfl

/-- **The continuation event** (`contT`), input `(ts, (a, b))`. -/
def contTProgram : Program (TableState × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) TableState
    (prodBitEncoding TSB (prodBitEncoding CodeB CodeB)) TSB :=
  let I := prodBitEncoding TSB (prodBitEncoding CodeB CodeB)
  let ts : Program _ TableState I TSB := projectFirst _ _
  let a : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectFirst _ _).comp (projectSecond _ _)
  let b : Program _ (ℕ × ℕ × ℕ) I CodeB := (projectSecond _ _).comp (projectSecond _ _)
  writeTProgram.comp ((ts.fanout (sliceTProgram.comp (ts.fanout a))).fanout b)

/-- Running the program `contTProgram` on `(ts,(a,b))` returns `contT ts a b`. -/
theorem contTProgram_run (ts : TableState) (a b : WiringInterval) :
    contTProgram.run (ts,(a,b)) = contT ts a b := by
  simp only [contTProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    sliceTProgram_run, writeTProgram_run]
  rfl

/-- The encoding of the state of the outputs of a subdivision: a table state and the address of the rest. -/
abbrev PSB : BitEncoding (TableState × ℕ) := prodBitEncoding TSB NB

/-- **One output of a subdivision** (`piecesStep`), input `((ts, r), o)`. -/
def piecesStepProgram : Program ((TableState × ℕ) × (ℕ × ℕ × ℕ)) (TableState × ℕ) (prodBitEncoding PSB CodeB) PSB :=
  let I := prodBitEncoding PSB CodeB
  let ts : Program _ TableState I TSB := (projectFirst _ _).comp (projectFirst _ _)
  let ps : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp ts
  let r : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let o : Program _ (ℕ × ℕ × ℕ) I CodeB := projectSecond _ _
  let n : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond NB _).comp o)
  let t : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (ps.fanout (r.fanout (n.fanout (constant I BB true))))
  let ts₁ : Program _ TableState I TSB := writeTProgram.comp ((ts.fanout t).fanout o)
  let rest : Program _ (DecoProgram × ℕ) I pNB :=
    pieceFrozenProgram.comp (((projectFirst _ _).comp ts₁).fanout (r.fanout (n.fanout (constant I BB false))))
  (((projectFirst _ NB).comp rest).fanout ((projectSecond _ _).comp ts₁)).fanout ((projectSecond _ NB).comp rest)

/-- Running the program `piecesStepProgram` on `(st,o)` returns `piecesStep st o`. -/
theorem piecesStepProgram_run (st : TableState × ℕ) (o : WiringInterval) :
    piecesStepProgram.run (st,o) = piecesStep st o := by
  simp only [piecesStepProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    pieceFrozenProgram_run, writeTProgram_run]
  rfl

end SymPlGH.Record.Direct.CompileProg
