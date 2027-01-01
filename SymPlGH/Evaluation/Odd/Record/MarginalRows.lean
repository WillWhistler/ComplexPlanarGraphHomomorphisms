module

public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe
public import SymPlGH.Complexity.Structured.FramedListEqual
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Finite

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rows of the test codes from the physical traces

Theorem 15.20 and Lemma 15.24.

The rows of the test codes of a shaped input are the rows of its vertices and then of its caps (`margRows_eq`); they
are printed when each part is (`margRowsPrinted_of_rows`). The code of a stored block is read from three tests: it fits
the pieces at the positions, it is a unit vector, and a physical value equals a second one (`codeOfTests`); a fixed
program reads a row of codes from the row of values, the positions, the word of pieces and the second value
(`codeRowProgram`). At the atom `e` of the reading the values of a vertex are the traces of the query states of the
stored blocks against the cut density, and the second value is the trace of the cut density (`treeTraces`). The rows
are read on the shared data through a table of pieces, at the inputs whose word of pieces lies over their word
(`VerShared.TreeRowsPrintedAt`; at a verification datum every input, `VerificationData.treeRowsPrinted_of_at`): when the
traces are printed there (`TracesPrinted`), the rows of the vertices are printed against the unit spinors of the tree
states (`treeRowsPrinted_of_traces`, by `margCode_treeSpinorAt`), the word and the positions from the pair with one
block everywhere.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum Bend HullProduct
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  {proj : R.LetterProjections V.base} {pass : R.Passages V.base}
  {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces}

open VerificationData (vertexPositions capPositions)

/-! ## The rows of the vertices and of the caps -/

variable (proj pass pa) in
/-- **The rows of the test codes of the vertices of a shaped input.** -/
def treeRows (Fsp : V.TreeSpinorFn) (x : ShapedInput R) : List (List ℕ) :=
  (List.range (treeVertices R.slotAct x.tree x.treeLabels).length).map fun n =>
    (List.finRange V.blockCount).map (V.margCode proj pass (V.pieceWordAt pa x) (vertexPositions x.tree x.treeLabels n)
      (Fsp (V.pieceWordAt pa x) x.tree x.treeLabels))

variable (proj pass pa) in
/-- **The rows of the vertices are printed on the table of pieces**: for every coding of the labels, one program reads
them from the token
word and the codes of the labels of every shaped input whose word of pieces read by `pa` lies over its word. -/
def TreeRowsPrintedAt (Fsp : V.TreeSpinorFn) : Prop :=
  ∀ {d : ℕ} (code : R.Perms ↪ Fin d),
    ∃ program : Program (List ExprToken × List (Fin d)) (List (List ℕ))
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (listBitEncoding (listBitEncoding natBitEncoding)),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        (V.pieceWordAt pa x).map V.base = x.word → Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = V.treeRows proj pass pa Fsp x

/-! ## The program of a row of codes -/

/-- **The test code from three tests**: `2` when the block fits, is a unit vector and the values agree; `1` when it
only fits; `0` otherwise. -/
def codeOfTests (x : Bool × Bool × Bool) : ℕ := if x.1 && x.2.1 && x.2.2 then 2 else if x.1 then 1 else 0

/-- The sites of the stored blocks as options, in the order of the blocks. -/
def sitesTable : List (List (Option (Fin V.pieces))) :=
  (List.finRange V.blockCount).map fun b => (V.blockSites b).map some

open Classical in
/-- Whether each stored block is a unit vector, in the order of the blocks. -/
def unitTable : List Bool :=
  (List.finRange V.blockCount).map fun b => decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)

/-- The encoding of a piece as an option. -/
abbrev optPieceBits : BitEncoding (Option (Fin V.pieces)) := optionBitEncoding (finBitEncoding V.pieces)

/-- The encoding of the context of a row: the positions, the word of pieces as options, the second value. -/
abbrev rowCtxBits : BitEncoding (List ℕ × (List (Option (Fin V.pieces)) × L.K)) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding (listBitEncoding V.optPieceBits) (fieldBits L))

/-- **The letters at positions** of a word of pieces given as options. -/
def lettersProgram : Program (List ℕ × List (Option (Fin V.pieces))) (List (Option (Fin V.pieces)))
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding V.optPieceBits))
    (listBitEncoding V.optPieceBits) :=
  (mapFramedList (selectFramedListGetD V.optPieceBits none)).comp
    (attachRetainedToFramedList natBitEncoding (listBitEncoding V.optPieceBits))

/-- Running `lettersProgram` on a list of positions and a word of pieces reads off the piece at each
position (`none` past the end). -/
theorem lettersProgram_run (pos : List ℕ) (U : List (Fin V.pieces)) :
    V.lettersProgram.run (pos, U.map some) = pos.map fun q => U[q]? := by
  simp only [lettersProgram, Program.comp_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine List.map_congr_left fun q _ => ?_
  rw [Function.comp_apply, selectFramedListGetD_run, List.getElem?_map]
  cases U[q]? <;> rfl

open Classical in
/-- **The program of one code**: from the index and the value of a block, the positions, the word of pieces as
options and the second value, the test code. -/
def codeProgram : Program ((ℕ × L.K) × (List ℕ × (List (Option (Fin V.pieces)) × L.K))) ℕ
    (prodBitEncoding (prodBitEncoding natBitEncoding (fieldBits L)) V.rowCtxBits) natBitEncoding :=
  let I := prodBitEncoding (prodBitEncoding natBitEncoding (fieldBits L)) V.rowCtxBits
  let NL := listBitEncoding natBitEncoding
  let OL := listBitEncoding V.optPieceBits
  let entry : Program ((ℕ × L.K) × (List ℕ × (List (Option (Fin V.pieces)) × L.K))) (ℕ × L.K) I
      (prodBitEncoding natBitEncoding (fieldBits L)) := projectFirst _ V.rowCtxBits
  let ctx : Program ((ℕ × L.K) × (List ℕ × (List (Option (Fin V.pieces)) × L.K)))
      (List ℕ × (List (Option (Fin V.pieces)) × L.K)) I V.rowCtxBits := projectSecond _ V.rowCtxBits
  let bP := (projectFirst natBitEncoding (fieldBits L)).comp entry
  let vP := (projectSecond natBitEncoding (fieldBits L)).comp entry
  let posProgram := (projectFirst NL (prodBitEncoding OL (fieldBits L))).comp ctx
  let wordP := (projectFirst OL (fieldBits L)).comp ((projectSecond NL (prodBitEncoding OL (fieldBits L))).comp ctx)
  let dtP := (projectSecond OL (fieldBits L)).comp ((projectSecond NL (prodBitEncoding OL (fieldBits L))).comp ctx)
  let fitP : Program _ Bool I boolBitEncoding := (equalFramedLists V.optPieceBits).comp
    ((V.lettersProgram.comp (posProgram.fanout wordP)).fanout
      ((selectFramedListGetD OL []).comp (bP.fanout (constant I (listBitEncoding OL) V.sitesTable))))
  let unitP : Program _ Bool I boolBitEncoding := (selectFramedListGetD boolBitEncoding false).comp
    (bP.fanout (constant I (listBitEncoding boolBitEncoding) V.unitTable))
  let eqP : Program _ Bool I boolBitEncoding := (equalFramedLists (fieldBits L)).comp
    (((singletonFramedList (fieldBits L)).comp vP).fanout ((singletonFramedList (fieldBits L)).comp dtP))
  (ofFiniteDomain (prodBitEncoding boolBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding)) natBitEncoding
    codeOfTests).comp (fitP.fanout (unitP.fanout eqP))

open Classical in
/-- Running `codeProgram` on a block `b`, a value `v`, positions, a word and a target `dt` returns
`2` when the letters at the positions are the sites of `b`, the norm-square test of `b` holds and `v
= dt`, returns `1` when only the sites match, and `0` otherwise. -/
theorem codeProgram_run (b : Fin V.blockCount) (v : L.K) (pos : List ℕ) (U : List (Fin V.pieces)) (dt : L.K) :
    V.codeProgram.run ((b.val, v), (pos, (U.map some, dt))) =
      if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
          v = dt then 2
      else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0 := by
  have hsites : V.sitesTable[b.val]?.getD [] = (V.blockSites b).map some := by
    simp [sitesTable]
  have hunit : V.unitTable[b.val]?.getD false = decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) := by
    simp [unitTable]
  have hfd : ∀ y, (ofFiniteDomain (prodBitEncoding boolBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding))
      natBitEncoding codeOfTests).run y = codeOfTests y := fun _ => rfl
  simp only [codeProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    selectFramedListGetD_run, singletonFramedList_run, equalFramedLists_run, lettersProgram_run, hsites, hunit, hfd]
  simp only [codeOfTests, beq_iff_eq]
  by_cases h1 : pos.map (fun q => U[q]?) = (V.blockSites b).map some <;>
    by_cases h2 : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 <;> by_cases h3 : v = dt <;> simp [h1, h2, h3]

/-- **The program of a row of codes**: from the values of the blocks in their order and the context of the row, the
codes of the blocks. -/
def codeRowProgram : Program (List L.K × (List ℕ × (List (Option (Fin V.pieces)) × L.K))) (List ℕ)
    (prodBitEncoding (listBitEncoding (fieldBits L)) V.rowCtxBits) (listBitEncoding natBitEncoding) :=
  (mapFramedList V.codeProgram).comp
    ((attachRetainedToFramedList (prodBitEncoding natBitEncoding (fieldBits L)) V.rowCtxBits).comp
      (((enumerateFramedList (fieldBits L)).comp (projectFirst (listBitEncoding (fieldBits L)) V.rowCtxBits)).fanout
        (projectSecond (listBitEncoding (fieldBits L)) V.rowCtxBits)))

open Classical in
/-- Running `codeRowProgram` on one value per block evaluates `codeProgram` at every block, giving
the row of codes in block order. -/
theorem codeRowProgram_run (f : Fin V.blockCount → L.K) (pos : List ℕ) (U : List (Fin V.pieces)) (dt : L.K) :
    V.codeRowProgram.run ((List.finRange V.blockCount).map f, (pos, (U.map some, dt))) =
      (List.finRange V.blockCount).map fun b =>
        if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
            f b = dt then 2
        else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0 := by
  simp only [codeRowProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_mapIdx, Function.comp_apply, List.getElem_finRange]
  have hi : i < V.blockCount := by simpa using h2
  exact V.codeProgram_run ⟨i, hi⟩ _ pos U dt

/-- **The word of pieces of a printed product pair.** -/
def pairWordProgram {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) :
    Program In (List (Fin V.pieces)) inBits (listBitEncoding (finBitEncoding V.pieces)) :=
  (projectFirst (listBitEncoding (finBitEncoding V.pieceAlphabet.types))
    (prodBitEncoding (listBitEncoding (blockBits V.blockCount)) (listBitEncoding (blockBits V.blockCount)))).comp keyed

/-- The program `pairWordProgram keyed` returns the word component of the keyed product pair. -/
theorem pairWordProgram_run {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) (x : In) :
    (V.pairWordProgram keyed).run x = (keyed.run x).1 :=
  rfl

/-- **The positions of the tree blocks of a printed product pair.** -/
def pairTreePosProgram {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) :
    Program In (List (List ℕ)) inBits (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (mapFramedList (projectSecond (finBitEncoding V.blockCount) (listBitEncoding natBitEncoding))).comp
    ((projectFirst (listBitEncoding (blockBits V.blockCount)) (listBitEncoding (blockBits V.blockCount))).comp
      ((projectSecond (listBitEncoding (finBitEncoding V.pieceAlphabet.types))
        (prodBitEncoding (listBitEncoding (blockBits V.blockCount)) (listBitEncoding (blockBits V.blockCount)))).comp
          keyed))

/-- The program `pairTreePosProgram keyed` returns the tree-vertex positions of the keyed product
pair. -/
theorem pairTreePosProgram_run {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) (x : In) :
    (V.pairTreePosProgram keyed).run x = (keyed.run x).2.1.map Prod.snd :=
  rfl

/-- **The positions of the cap blocks of a printed product pair.** -/
def pairCapPosProgram {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) :
    Program In (List (List ℕ)) inBits (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (mapFramedList (projectSecond (finBitEncoding V.blockCount) (listBitEncoding natBitEncoding))).comp
    ((projectSecond (listBitEncoding (blockBits V.blockCount)) (listBitEncoding (blockBits V.blockCount))).comp
      ((projectSecond (listBitEncoding (finBitEncoding V.pieceAlphabet.types))
        (prodBitEncoding (listBitEncoding (blockBits V.blockCount)) (listBitEncoding (blockBits V.blockCount)))).comp
          keyed))

/-- The program `pairCapPosProgram keyed` returns the cap positions of the keyed product pair. -/
theorem pairCapPosProgram_run {In : Type} {inBits : BitEncoding In}
    (keyed : Program In (RawProductPair V.pieceAlphabet V.blockCount) inBits
      (rawProductPairBits V.pieceAlphabet V.blockCount)) (x : In) :
    (V.pairCapPosProgram keyed).run x = (keyed.run x).2.2.map Prod.snd :=
  rfl

/-- The pieces as options, as a program. -/
def somePieceProgram : Program (Fin V.pieces) (Option (Fin V.pieces)) (finBitEncoding V.pieces) V.optPieceBits :=
  ofFiniteDomain (finBitEncoding V.pieces) V.optPieceBits some

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- `VerShared.treeRows` at the projections and passages of the letters and the table of pieces. -/
abbrev treeRows := V.toShared.treeRows V.proj V.pass V.pieceAt

end VerificationData

/-! ## The traces of the tree states -/

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {W : R.WholeLifts laws} {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces} {rd :
      R.PieceReaders V.base} {Ch : W.LocalCharts rd}

open Classical in
variable (W Ch proj pass) in
/-- **The trace of the query state of a stored block, gated by the two finite tests** (Section 15): the
trace of the query state at the positions `pos` against the cut density when the block fits the pieces there and is a
unit vector, else `0`. -/
def gatedTrace {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (pos : List ℕ) (b : Fin V.blockCount) : L.K :=
  if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 then
    W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b)
  else 0

open Classical in
/-- **The gated trace gives the same test code** as the trace of the query state. -/
theorem code_gatedTrace {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base)) (pos : List ℕ) (b : Fin V.blockCount) (dt : L.K) :
    (if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
        W.gatedTrace proj pass Ch ρ U f pos b = dt then 2
      else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0) =
    (if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
        W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos b) = dt then 2
      else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0) := by
  by_cases h : pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1
  · unfold gatedTrace
    rw [ite_eq_left h]
  · have h1 : ¬ (pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧
        nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧ W.gatedTrace proj pass Ch ρ U f pos b = dt) :=
      fun h' => h ⟨h'.1, h'.2.1⟩
    have h2 : ¬ (pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧
        nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧ W.placedTrace Ch e U f (W.queryState proj pass Ch ρ U pos
            b) = dt) :=
      fun h' => h ⟨h'.1, h'.2.1⟩
    rw [ite_eq_right h1, ite_eq_right h2]

variable (W Ch proj pass pa) in
/-- **The physical traces of the tree state of a shaped input** (Section 15): for every vertex the gated
traces of the query states of the stored blocks at its positions against the cut density, and the trace of the cut
density, at the atom of the reading `ρ`. -/
def treeTraces {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (x : ShapedInput R)
    (hw : (V.pieceWordAt pa x).map V.base = x.word) : List (List L.K) × L.K :=
  ((List.range (treeVertices R.slotAct x.tree x.treeLabels).length).map fun n =>
      (List.finRange V.blockCount).map
        (W.gatedTrace proj pass Ch ρ (V.pieceWordAt pa x) (termOn laws (V.pieceWordAt pa x) hw x.tree x.treeLabels)
          (VerificationData.vertexPositions x.tree x.treeLabels n)),
    densTrace laws rd e (V.pieceWordAt pa x) (termOn laws (V.pieceWordAt pa x) hw x.tree x.treeLabels))

variable (W Ch proj pass pa) in
/-- **The physical traces of the tree states are printed** (Theorem 15.20: the coordinates are computed in polynomial
time; Lemma 15.24): for every coding of the labels, one program reads them from the token word and the codes of the
labels. -/
def TracesPrinted {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) : Prop :=
  ∀ {d : ℕ} (code : R.Perms ↪ Fin d),
    ∃ program : Program (List ExprToken × List (Fin d)) (List (List L.K) × L.K)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (prodBitEncoding (listBitEncoding (listBitEncoding (fieldBits L))) (fieldBits L)),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        ∀ hw : (V.pieceWordAt pa x).map V.base = x.word, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = W.treeTraces proj pass pa Ch ρ x hw

/-- **The rows of the vertices are printed from the traces** (Theorem 15.20 and Lemma 15.24): when the physical
traces of the tree states are printed at the atom `e` of the reading and the components at the gaps are printed, the
rows of the test codes of the vertices against the unit spinors of the tree states are printed. -/
theorem treeRowsPrinted_of_traces (hA : W.CarriesActual CL X Ch) (hW : W.Laws) (hC : Ch.Laws) (hRd : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) (hb : R.StandardBends)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hmul : ∀ (U : List (Fin V.pieces)) {x y : R.OMap [] (W.wword (U.map Ch.ty))}, R.OBimod laws x →
      R.OBimod laws y → W.act Ch U (W.stateMul (U.map Ch.ty) x y) = ocomp laws (W.act Ch U x) (W.act Ch U y))
    (htrp : ∀ (L' : List (Fin V.pieces)) {e k : W.Atom}, W.trm rd e L' = some k → ∀ {U U' : List W.T}
      {f : R.OMap (W.wword U) (W.wword U')}, W.NeutralMap f → ocut R k.1 f = f →
        W.NeutralMap (W.transportPath Ch L' f) ∧ ocut R e.1 (W.transportPath Ch L' f) = W.transportPath Ch L' f ∧
          ocomp laws (W.rpassWord rd L' U') (otensor laws (W.transportPath Ch L' f) (readerWord laws rd L')) =
            ocomp laws (otensor laws (readerWord laws rd L') f) (W.rpassWord rd L' U))
    (hT : W.TransportStateLaws Ch) {par : W.Atom → Fin V.pieces → ℕ → ZMod 2}
    (ρ : ∀ k : W.Atom, W.AtomReading Ch.ty V.spin (par k) k) {Fa : W.Atom → Prop} (hρ : ∀ k, Fa k → (ρ k).Laws)
    (hFa : ∀ (L' : List (Fin V.pieces)) {k k' : W.Atom}, Fa k → W.trm rd k L' = some k' → Fa k')
    (hneu : ∀ (M : List (Fin V.pieces)) (t' : Expr R.signature [] (M.map V.base)), IsFlatTreeState t' →
      ∀ ℓ', W.NeutralMap (U := []) (W.bentTree Ch M t' ℓ'))
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {e : W.Atom} (hFe : Fa e) (hpar : par e = V.parity)
    (htr : W.TracesPrinted proj pass pa Ch (ρ e)) : V.TreeRowsPrintedAt proj pass pa (W.treeSpinorAt Ch (ρ e)) := by
  classical
  intro d code
  obtain ⟨tp, htp⟩ := htr code
  -- the rows of values, the trace of the density
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let KB := fieldBits L
  let NL := listBitEncoding natBitEncoding
  let OL := listBitEncoding V.optPieceBits
  let rowsP := (projectFirst (listBitEncoding (listBitEncoding KB)) KB).comp tp
  let dtP := (projectSecond (listBitEncoding (listBitEncoding KB)) KB).comp tp
  by_cases hB : 0 < V.blockCount
  swap
  · -- no stored block: every row is empty
    refine ⟨(mapFramedList (constant (listBitEncoding KB) NL [])).comp rowsP, fun hr x z hw hdec => ?_⟩
    rw [Program.comp_run, Program.comp_run, htp hr x z hw hdec, projectFirst_run, mapFramedList_run]
    unfold VerShared.treeRows treeTraces
    rw [List.map_map]
    refine List.map_congr_left fun n _ => ?_
    have h0 : V.blockCount = 0 := by omega
    simp only [Function.comp_apply, constant_run]
    refine (List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_).symm
    obtain ⟨b, -, -⟩ := List.mem_map.mp hy
    exact absurd b.isLt (by omega)
  let b₀ : Fin V.blockCount := ⟨0, hB⟩
  obtain ⟨pp, hpp⟩ := V.exists_pairProgramConstAt pa code b₀
  let posProgram := V.pairTreePosProgram pp
  let wordOptP := (mapFramedList V.somePieceProgram).comp (V.pairWordProgram pp)
  let zipP := (zipFramedListsWithDefault (listBitEncoding KB) NL []).comp (rowsP.fanout posProgram)
  let attP := (attachRetainedToFramedList (prodBitEncoding (listBitEncoding KB) NL) (prodBitEncoding OL KB)).comp
    (zipP.fanout (wordOptP.fanout dtP))
  let reassoc : Program ((List L.K × List ℕ) × (List (Option (Fin V.pieces)) × L.K))
      (List L.K × (List ℕ × (List (Option (Fin V.pieces)) × L.K)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding KB) NL) (prodBitEncoding OL KB))
      (prodBitEncoding (listBitEncoding KB) V.rowCtxBits) :=
    ((projectFirst (listBitEncoding KB) NL).comp (projectFirst _ (prodBitEncoding OL KB))).fanout
      (((projectSecond (listBitEncoding KB) NL).comp (projectFirst _ (prodBitEncoding OL KB))).fanout
        (projectSecond (prodBitEncoding (listBitEncoding KB) NL) (prodBitEncoding OL KB)))
  refine ⟨(mapFramedList (V.codeRowProgram.comp reassoc)).comp attP, fun hr x z hw hdec => ?_⟩
  have htx := htp hr x z hw hdec
  have hpx := hpp hr x z hdec
  -- the positions printed by the pair are those of the vertices
  have hpos : (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels).map Prod.snd =
      (List.range (treeVertices R.slotAct x.tree x.treeLabels).length).map
        (VerificationData.vertexPositions x.tree x.treeLabels) := by
    refine List.ext_getElem (by simp [treeBlockList]) fun n h1 h2 => ?_
    have hn : n < (treeVertices R.slotAct x.tree x.treeLabels).length := by simpa using h2
    simp [treeBlockList, VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
  simp only [attP, zipP, rowsP, dtP, posProgram, wordOptP, Program.comp_run, Program.fanout_run, htx,
    V.pairTreePosProgram_run, V.pairWordProgram_run, projectFirst_run, projectSecond_run, mapFramedList_run,
    attachRetainedToFramedList_run, treeTraces]
  rw [hpx, hpos, zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp)]
  unfold VerShared.treeRows
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  have hn : n < (treeVertices R.slotAct x.tree x.treeLabels).length := by simpa using h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range, reassoc, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run]
  have hsome : (V.pieceWordAt pa x).map V.somePieceProgram.run = (V.pieceWordAt pa x).map some := rfl
  rw [hsome, V.codeRowProgram_run]
  refine List.map_congr_left fun b _ => ?_
  rw [code_gatedTrace]
  exact (margCode_treeSpinorAt hA hW hC hRd hrb hri hra snake hb hlsupp hmul htrp hT ρ hρ hFa hneu hreach hFe hpar
    (V.pieceWordAt pa x) hw x.isTree x.treeLabels n hn b).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
