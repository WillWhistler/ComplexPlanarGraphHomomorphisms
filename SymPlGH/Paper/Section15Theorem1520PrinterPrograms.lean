module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralPairing
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram
public import SymPlGH.Evaluation.Odd.Phase.PhaseSolveProgram
public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrinted

@[expose] public section

attribute [local simp] Function.swap

/-!
# The printer of Theorem 15.20 for general trees: the programs

See Section 15 (Theorem 15.20, Step 7).

The printer reads, from the context of a tree map, the word of pieces `U`, the physical tree of its distributed tree in
preorder over any tree alphabet `T`, whether the tree has a distributed tree, the scalar `P` of its nodes and its
clusters. The pairing of the contour trees for a query (`xqueryPairProgram`) is the pairing program of
`contourPairProgram` at the codes of the contour types along the word; the cell of a stored block (`xcellProgram`) is
`conj(P) P` times the pairing for the block at the positions when the block fits the pieces there, is a unit vector
and the tree has a distributed tree, and `0` otherwise; the density cell (`xdensProgram`) is `conj(P) P` times the
pairing for the density, gated in the same way. The index of a cluster (`xidxProgram`) is the row index of the test
codes of its cells against the density cell (`xtraceCode`): the first block of code `2`, otherwise of code `1`,
otherwise a default. The printer (`xprinterProgram`) prints the word of pieces, the nonempty clusters with their
indices (`xtraceBlocks`), the zero test of the density cell and the density cell times a fixed scalar.

At the physical alphabet of a dictionary, for a printed tree whose encoder is correct at its nodes, the cells are the
gated traces and the density cell is the trace of the cut density (`xcellProgram_eq_gatedTrace`,
`xdensProgram_eq_densTrace`), so the printer prints the indices read from the gated traces, the zero test of the
trace of the cut density and that trace times the scalar (`xprinterProgram_run_printed`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open HullProduct
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PWT ContourData pairValue)
open SymPlGH.Paper.EntryForm

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

local notation "NL" => listBitEncoding natBitEncoding
local notation "OB" => optionBitEncoding (finBitEncoding V.blockCount)
local notation "KB" => fieldBits L

/-! ### The context and the scalar -/

variable (V) in
/-- The encoding of the context of the printer: the word of pieces, a tree in preorder, whether the tree map has a
distributed tree, and the scalar of its nodes. -/
abbrev xctxBits (n : ℕ) : BitEncoding (List (Fin V.pieces) × (List (Fin n) × (Bool × L.K))) :=
  prodBitEncoding (listBitEncoding (finBitEncoding V.pieces))
    (prodBitEncoding (listBitEncoding (finBitEncoding n)) (prodBitEncoding boolBitEncoding KB))

variable (R) in
/-- **The square of the absolute value of a scalar** as a program: `conj(P) P`. -/
def normSqProgram : Program L.K L.K KB KB :=
  Phase.pairMulProgram L (Phase.Solve.conjProgram (Phase.VP L) R.conj) (Program.identity _)

/-- Running `normSqProgram` computes `conj(P) P`. -/
theorem normSqProgram_run (c : L.K) : (normSqProgram R).run c = R.conj c * c := rfl

/-- The context without the scalar, as a program. -/
def xctxDropProgram (n : ℕ) :
    Program (List (Fin V.pieces) × (List (Fin n) × (Bool × L.K))) (List (Fin V.pieces) × (List (Fin n) × Bool))
      (xctxBits V n) (ctxBits V n) :=
  (projectFirst _ _).fanout (((projectFirst _ _).comp (projectSecond _ _)).fanout
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))))

theorem xctxDropProgram_run (n : ℕ) (U : List (Fin V.pieces)) (pre : List (Fin n)) (sm : Bool) (c : L.K) :
    (xctxDropProgram (V := V) n).run (U, (pre, (sm, c))) = (U, (pre, sm)) := rfl

/-- The `conj(P) P` of the scalar of a context, as a program. -/
def xnormProgram (n : ℕ) : Program (List (Fin V.pieces) × (List (Fin n) × (Bool × L.K))) L.K (xctxBits V n) KB :=
  (normSqProgram R).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

theorem xnormProgram_run (n : ℕ) (U : List (Fin V.pieces)) (pre : List (Fin n)) (sm : Bool) (c : L.K) :
    (xnormProgram (R := R) (V := V) n).run (U, (pre, (sm, c))) = R.conj c * c := rfl

/-! ### The pairing, the cells and the density over any tree alphabet -/

variable (W Ch) in
/-- **The pairing of the contour trees of a physical tree for a query** over a tree alphabet `T`, from the word, the
positions, the query and the tree in preorder. -/
def xqueryPairProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program ((List (Fin V.pieces) × (List ℕ × Option (Fin V.blockCount))) × List (Fin T.nodes)) L.K
      (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding V.pieces)) (prodBitEncoding NL OB))
        (listBitEncoding (finBitEncoding T.nodes))) KB :=
  (R.contourPairProgram T (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).comp
    ((projectSecond _ _).fanout ((typeCodesProgram V).comp (projectFirst _ _)))

/-- Running `xqueryPairProgram` is the pairing program at the codes of the contour types. -/
theorem xqueryPairProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (U : List (Fin V.pieces)) (pos : List ℕ) (β : Option (Fin V.blockCount))
    (pre : List (Fin T.nodes)) :
    (W.xqueryPairProgram Ch ρ T).run ((U, (pos, β)), pre) =
      (R.contourPairProgram T (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run (pre, typeCodes V β pos U) := by
  simp only [xqueryPairProgram, Program.comp_run]
  exact congrArg _ (Prod.ext rfl (typeCodesProgram_run U pos β))

open Classical in
variable (W Ch) in
/-- The cell of a stored block over a tree alphabet, before the scalar: the pairing for the block at the positions
when it fits the pieces there, is a unit vector and the tree map has a distributed tree, else `0`. -/
def xcellPairProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program (Fin V.blockCount × (List ℕ × (List (Fin V.pieces) × (List (Fin T.nodes) × Bool)))) L.K
      (prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (ctxBits V T.nodes))) KB :=
  let I := prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (ctxBits V T.nodes))
  let bP : Program _ (Fin V.blockCount) I (finBitEncoding V.blockCount) := projectFirst _ _
  let restP : Program _ (List ℕ × (List (Fin V.pieces) × (List (Fin T.nodes) × Bool))) I
      (prodBitEncoding NL (ctxBits V T.nodes)) := projectSecond _ _
  let posProgram : Program _ (List ℕ) I NL := (projectFirst _ _).comp restP
  let ctxP : Program _ (List (Fin V.pieces) × (List (Fin T.nodes) × Bool)) I (ctxBits V T.nodes) :=
    (projectSecond _ _).comp restP
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces)) := (projectFirst _ _).comp ctxP
  let preProgram : Program _ (List (Fin T.nodes)) I (listBitEncoding (finBitEncoding T.nodes)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ctxP)
  let smP : Program _ Bool I boolBitEncoding := (projectSecond _ _).comp ((projectSecond _ _).comp ctxP)
  let fitP : Program _ Bool I boolBitEncoding := (equalFramedLists V.optPieceBits).comp
    ((V.lettersProgram.comp (posProgram.fanout ((mapFramedList V.somePieceProgram).comp UP))).fanout
      ((ofFiniteDomain (finBitEncoding V.blockCount) (listBitEncoding V.optPieceBits)
        fun b => (V.blockSites b).map some).comp bP))
  let unitP : Program _ Bool I boolBitEncoding := (ofFiniteDomain (finBitEncoding V.blockCount) boolBitEncoding
    fun b => decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)).comp bP
  let valP := (W.xqueryPairProgram Ch ρ T).comp
    ((UP.fanout (posProgram.fanout ((ofFiniteDomain (finBitEncoding V.blockCount) OB some).comp bP))).fanout preProgram)
  (selectByBool KB).comp ((TreePrint.andB (TreePrint.andB fitP unitP) smP).fanout (valP.fanout (constant I KB 0)))

open Classical in
/-- Running `xcellPairProgram` computes the gated pairing. -/
theorem xcellPairProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b : Fin V.blockCount) (pos : List ℕ) (U : List (Fin V.pieces))
    (pre : List (Fin T.nodes)) (sm : Bool) :
    (W.xcellPairProgram Ch ρ T).run (b, (pos, (U, (pre, sm)))) =
      if (pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) ∧
          sm = true then
        (R.contourPairProgram T (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run (pre, typeCodes V (some b) pos U)
      else 0 := by
  have hsome : U.map V.somePieceProgram.run = U.map some := rfl
  have hs : (ofFiniteDomain (finBitEncoding V.blockCount) (listBitEncoding V.optPieceBits)
      fun b => (V.blockSites b).map some).run b = (V.blockSites b).map some := rfl
  have hu : (ofFiniteDomain (finBitEncoding V.blockCount) boolBitEncoding
      fun b => decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)).run b =
        decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) := rfl
  have ho : (ofFiniteDomain (finBitEncoding V.blockCount) OB some).run b = some b := rfl
  simp only [xcellPairProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hsome, V.lettersProgram_run, hs, hu, ho, equalFramedLists_run, TreePrint.andB_run,
    selectByBool_run, constant_run]
  rw [← xqueryPairProgram_run ρ T U pos (some b) pre]
  by_cases h1 : pos.map (fun q => U[q]?) = (V.blockSites b).map some <;>
    by_cases h2 : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 <;> cases sm <;> simp [h1, h2]

variable (W Ch) in
/-- **The cell of a stored block** over a tree alphabet, from the positions and the context: `conj(P) P` times the
pairing for the block at the positions when it fits the pieces there, is a unit vector and the tree map has a
distributed tree, else `0`. -/
def xcellProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program (Fin V.blockCount × (List ℕ × (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))))) L.K
      (prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (xctxBits V T.nodes))) KB :=
  let ctxP : Program _ _ (prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (xctxBits V T.nodes)))
      (xctxBits V T.nodes) := (projectSecond _ _).comp (projectSecond _ _)
  Phase.pairMulProgram L ((xnormProgram T.nodes).comp ctxP)
    ((W.xcellPairProgram Ch ρ T).comp ((projectFirst _ _).fanout
      (((projectFirst _ _).comp (projectSecond _ _)).fanout ((xctxDropProgram T.nodes).comp ctxP))))

open Classical in
/-- Running `xcellProgram` computes `conj(P) P` times the gated pairing. -/
theorem xcellProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b : Fin V.blockCount) (pos : List ℕ) (U : List (Fin V.pieces))
    (pre : List (Fin T.nodes)) (sm : Bool) (c : L.K) :
    (W.xcellProgram Ch ρ T).run (b, (pos, (U, (pre, (sm, c))))) =
      if (pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) ∧
          sm = true then
        R.conj c * c *
          (R.contourPairProgram T (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run (pre, typeCodes V (some b) pos U)
      else 0 := by
  have h := xcellPairProgram_run (W := W) (Ch := Ch) ρ T b pos U pre sm
  change R.conj c * c * (W.xcellPairProgram Ch ρ T).run (b, (pos, (U, (pre, sm)))) = _
  rw [h]
  split_ifs <;> simp

variable (W Ch) in
/-- **The density cell** over a tree alphabet, from the context: `conj(P) P` times the pairing for the density when
the tree map has a distributed tree, else `0`. -/
def xdensProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))) L.K (xctxBits V T.nodes) KB :=
  let I := xctxBits V T.nodes
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces)) := projectFirst _ _
  let preProgram : Program _ (List (Fin T.nodes)) I (listBitEncoding (finBitEncoding T.nodes)) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let smP : Program _ Bool I boolBitEncoding := (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let valP := Phase.pairMulProgram L (xnormProgram T.nodes) ((W.xqueryPairProgram Ch ρ T).comp
    ((UP.fanout (constant I (prodBitEncoding NL OB) ([], none))).fanout preProgram))
  (selectByBool KB).comp (smP.fanout (valP.fanout (constant I KB 0)))

/-- Running `xdensProgram` computes `conj(P) P` times the gated pairing for the density. -/
theorem xdensProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (U : List (Fin V.pieces)) (pre : List (Fin T.nodes)) (sm : Bool) (c : L.K) :
    (W.xdensProgram Ch ρ T).run (U, (pre, (sm, c))) =
      if sm = true then
        R.conj c * c *
          (R.contourPairProgram T (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run (pre, typeCodes V none [] U)
      else 0 := by
  simp only [xdensProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectByBool_run, Phase.pairMulProgram_run, xnormProgram_run]
  rw [xqueryPairProgram_run]

variable (W Ch) in
/-- **The row of a cluster** over a tree alphabet, from its positions and the context: the cells of the stored
blocks. -/
def xrowProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program (List ℕ × (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K)))) (List L.K)
      (prodBitEncoding NL (xctxBits V T.nodes)) (listBitEncoding KB) :=
  (mapFramedList (W.xcellProgram Ch ρ T)).comp
    ((attachRetainedToFramedList (finBitEncoding V.blockCount) (prodBitEncoding NL (xctxBits V T.nodes))).comp
      ((constant _ (listBitEncoding (finBitEncoding V.blockCount)) (List.finRange V.blockCount)).fanout
        (Program.identity _)))

/-- Running `xrowProgram` computes the row of cells. -/
theorem xrowProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (pos : List ℕ)
    (ctx : List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))) :
    (W.xrowProgram Ch ρ T).run (pos, ctx) =
      (List.finRange V.blockCount).map fun b => (W.xcellProgram Ch ρ T).run (b, (pos, ctx)) := by
  simp only [xrowProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  rfl

variable (W Ch) in
/-- **The traces of a tree map** over a tree alphabet, from its clusters and the context: the row of every cluster and
the density cell. -/
def xtracesProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) :
    Program (List (List ℕ) × (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K)))) (List (List L.K) × L.K)
      (prodBitEncoding (listBitEncoding NL) (xctxBits V T.nodes))
      (prodBitEncoding (listBitEncoding (listBitEncoding KB)) KB) :=
  ((mapFramedList (W.xrowProgram Ch ρ T)).comp (attachRetainedToFramedList NL (xctxBits V T.nodes))).fanout
    ((W.xdensProgram Ch ρ T).comp (projectSecond _ _))

/-- Running `xtracesProgram` computes the rows of the clusters and the density cell. -/
theorem xtracesProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (cl : List (List ℕ))
    (ctx : List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))) :
    (W.xtracesProgram Ch ρ T).run (cl, ctx) =
      (cl.map fun pos => (List.finRange V.blockCount).map fun b => (W.xcellProgram Ch ρ T).run (b, (pos, ctx)),
        (W.xdensProgram Ch ρ T).run ctx) := by
  simp only [xtracesProgram, Program.comp_run, Program.fanout_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine Prod.ext ?_ rfl
  refine List.map_congr_left fun pos _ => ?_
  exact xrowProgram_run ρ T pos ctx

/-! ### The indices of the blocks -/

open Classical in
variable (V) in
/-- **The test code of a stored block at a cluster from traces**: `2` when the block fits the pieces at the
positions, is a unit vector and its trace `tr pos b` equals the trace `dt` of the density; `1` when it only fits;
`0` otherwise. -/
def xtraceCode (U : List (Fin V.pieces)) (tr : List ℕ → Fin V.blockCount → L.K) (dt : L.K) (pos : List ℕ)
    (b : Fin V.blockCount) : ℕ :=
  if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
      tr pos b = dt then 2
  else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0

variable (V) in
/-- **The clusters with the indices read from the test codes of their traces**: at each cluster the first block of
code `2`, otherwise of code `1`, otherwise `b₀`. -/
def xtraceBlocks (b₀ : Fin V.blockCount) (U : List (Fin V.pieces)) (tr : List ℕ → Fin V.blockCount → L.K) (dt : L.K)
    (ps : List (List ℕ)) : List (Fin V.blockCount × List ℕ) :=
  ps.map fun pos => (VerificationData.rowIdx b₀ ((List.finRange V.blockCount).map (xtraceCode V U tr dt pos)), pos)

/-- The indices read from the traces depend only on the traces at the clusters. -/
theorem xtraceBlocks_congr (b₀ : Fin V.blockCount) (U : List (Fin V.pieces))
    {tr tr' : List ℕ → Fin V.blockCount → L.K} {dt dt' : L.K} (ps : List (List ℕ))
    (htr : ∀ pos ∈ ps, ∀ b, tr pos b = tr' pos b) (hdt : dt = dt') :
    xtraceBlocks V b₀ U tr dt ps = xtraceBlocks V b₀ U tr' dt' ps := by
  subst hdt
  unfold xtraceBlocks
  refine List.map_congr_left fun pos hpos => ?_
  have h : (List.finRange V.blockCount).map (xtraceCode V U tr dt pos) =
      (List.finRange V.blockCount).map (xtraceCode V U tr' dt pos) := by
    refine List.map_congr_left fun b _ => ?_
    unfold xtraceCode
    rw [htr pos hpos b]
  rw [h]

variable (W Ch) in
/-- **The index of a cluster** as a program, from its positions and the context: the row index of the test codes of
its cells against the density cell, with the positions. -/
def xidxProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b₀ : Fin V.blockCount) :
    Program (List ℕ × (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K)))) (Fin V.blockCount × List ℕ)
      (prodBitEncoding NL (xctxBits V T.nodes)) (prodBitEncoding (finBitEncoding V.blockCount) NL) :=
  let I := prodBitEncoding NL (xctxBits V T.nodes)
  let posProgram : Program _ (List ℕ) I NL := projectFirst _ _
  let ctxP : Program _ _ I (xctxBits V T.nodes) := projectSecond _ _
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces)) := (projectFirst _ _).comp ctxP
  let codesP := V.codeRowProgram.comp ((W.xrowProgram Ch ρ T).fanout
    (posProgram.fanout (((mapFramedList V.somePieceProgram).comp UP).fanout ((W.xdensProgram Ch ρ T).comp ctxP))))
  ((TreePrint.toFinProgram V.blockCount (Nat.lt_of_le_of_lt (Nat.zero_le _) b₀.isLt)).comp
    ((rowIdxProgram b₀.val).comp codesP)).fanout posProgram

open Classical in
/-- Running `xidxProgram` reads the index of the cluster from the test codes of its cells. -/
theorem xidxProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b₀ : Fin V.blockCount) (pos : List ℕ)
    (ctx : List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))) :
    (W.xidxProgram Ch ρ T b₀).run (pos, ctx) =
      (VerificationData.rowIdx b₀ ((List.finRange V.blockCount).map
        (xtraceCode V ctx.1 (fun pos b => (W.xcellProgram Ch ρ T).run (b, (pos, ctx)))
          ((W.xdensProgram Ch ρ T).run ctx) pos)), pos) := by
  obtain ⟨U, rest⟩ := ctx
  have hsome : U.map V.somePieceProgram.run = U.map some := rfl
  simp only [xidxProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hsome, xrowProgram_run, V.codeRowProgram_run]
  refine Prod.ext ?_ rfl
  have hc : ((List.finRange V.blockCount).map fun b =>
      if pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 ∧
          (W.xcellProgram Ch ρ T).run (b, (pos, (U, rest))) = (W.xdensProgram Ch ρ T).run (U, rest) then 2
      else if pos.map (fun q => U[q]?) = (V.blockSites b).map some then 1 else 0) =
      (List.finRange V.blockCount).map (xtraceCode V U (fun pos b => (W.xcellProgram Ch ρ T).run (b, (pos, (U, rest))))
        ((W.xdensProgram Ch ρ T).run (U, rest)) pos) := by
    refine List.map_congr_left fun b _ => ?_
    unfold xtraceCode
    congr 1
  rw [hc, rowIdxProgram_finRange, TreePrint.toFinProgram_run]
  unfold TreePrint.toFinVal
  rw [dite_eq_left_of_eq_true (eq_true (VerificationData.rowIdx _ _).isLt)]

/-! ### The printer -/

/-- Whether a list of positions is nonempty, as a program. -/
def nonemptyProgram : Program (List ℕ) Bool NL boolBitEncoding :=
  lessThan.comp ((constant NL natBitEncoding 0).fanout (lengthFramedList natBitEncoding))

theorem nonemptyProgram_run (pos : List ℕ) : nonemptyProgram.run pos = decide (0 < pos.length) := by
  simp only [nonemptyProgram, Program.comp_run, Program.fanout_run, constant_run, lengthFramedList_run, lessThan_run]

variable (W Ch) in
/-- **The printer of Theorem 15.20 for general trees** over a tree alphabet, at a fixed scalar `κ`: from the clusters
and the context, the word of pieces, the blocks selected at the nonempty clusters, the zero test of the density cell
and the density cell times `κ`. -/
def xprinterProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b₀ : Fin V.blockCount) (κ : L.K) :
    Program (List (List ℕ) × (List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))))
      ((List (Fin V.pieceAlphabet.types) × List (Fin V.blockCount × List ℕ)) × (Bool × L.K))
      (prodBitEncoding (listBitEncoding NL) (xctxBits V T.nodes))
      (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding V.pieceAlphabet.types))
        (listBitEncoding (prodBitEncoding (finBitEncoding V.blockCount) NL))) (prodBitEncoding boolBitEncoding KB)) :=
  let I := prodBitEncoding (listBitEncoding NL) (xctxBits V T.nodes)
  let ctxP : Program _ _ I (xctxBits V T.nodes) := projectSecond _ _
  let UP : Program _ (List (Fin V.pieceAlphabet.types)) I (listBitEncoding (finBitEncoding V.pieceAlphabet.types)) :=
    (projectFirst _ _).comp ctxP
  let clP : Program _ (List (List ℕ)) I (listBitEncoding NL) :=
    (filterFramedList nonemptyProgram).comp (projectFirst _ _)
  let blP := (mapFramedList (W.xidxProgram Ch ρ T b₀)).comp
    ((attachRetainedToFramedList NL (xctxBits V T.nodes)).comp (clP.fanout ctxP))
  let dP := (W.xdensProgram Ch ρ T).comp ctxP
  (UP.fanout blP).fanout (((Overlap.Doubling.zeroFlag L).comp dP).fanout
    (Phase.pairMulProgram L dP (constant I KB κ)))

/-- Running `xprinterProgram` prints the word, the indices of the nonempty clusters, the zero test and the scaled
density cell. -/
theorem xprinterProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (T : TreeAlphabet L R.physSites) (b₀ : Fin V.blockCount) (κ : L.K) (cl : List (List ℕ))
    (ctx : List (Fin V.pieces) × (List (Fin T.nodes) × (Bool × L.K))) :
    (W.xprinterProgram Ch ρ T b₀ κ).run (cl, ctx) =
      ((ctx.1, xtraceBlocks V b₀ ctx.1 (fun pos b => (W.xcellProgram Ch ρ T).run (b, (pos, ctx)))
          ((W.xdensProgram Ch ρ T).run ctx) (cl.filter fun pos => decide (0 < pos.length))),
        ((Overlap.Doubling.zeroFlag L).run ((W.xdensProgram Ch ρ T).run ctx),
          (W.xdensProgram Ch ρ T).run ctx * κ)) := by
  have hf : (List.filter nonemptyProgram.run cl) = cl.filter fun pos => decide (0 < pos.length) :=
    List.filter_congr fun pos _ => nonemptyProgram_run pos
  simp only [xprinterProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    filterFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, Phase.pairMulProgram_run,
    constant_run, hf, List.map_map]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  unfold xtraceBlocks
  refine List.map_congr_left fun pos _ => ?_
  exact xidxProgram_run ρ T b₀ pos ctx

/-! ### The printer of a printed tree -/

variable {D : NodeDict R} {enc : NodeEnc R D} {N : ℕ}

variable (laws enc) in
/-- **The physical tree of a printed tree at its labels in preorder**, over the physical alphabet of a dictionary:
that of its distributed tree, empty when it has none. -/
def xpreOf (C : R.XPhysCodes D) {w : List (Fin R.letters)} (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) : List (Fin (R.xphysAlphabetId laws D C).nodes) :=
  ((xtreeOf laws enc p ℓ).map fun A => (R.xphysTreeOf laws D C A.1 A.2).preorder).getD []

variable (laws enc) in
/-- **The context of a printed tree at its labels** on a word of pieces: the word, the physical tree of its
distributed tree in preorder, whether it has one, and its scalar. -/
def xctxOf (C : R.XPhysCodes D) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) :
    List (Fin V.pieces) × (List (Fin (R.xphysAlphabetId laws D C).nodes) × (Bool × L.K)) :=
  (U, (xpreOf laws enc C p ℓ, ((xtreeOf laws enc p ℓ).isSome, xscalar enc p ℓ)))

open Classical in
variable (proj pass) in
/-- **The cell of a stored block at a printed tree is its gated trace** (Section 15): at increasing positions inside
the word. -/
theorem xcellProgram_eq_gatedTrace (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) (hn : NodesOK laws enc p ℓ) (pos : List ℕ) (hpos : pos.Pairwise (· < ·))
    (hlt : ∀ q ∈ pos, q < U.length) (b : Fin V.blockCount) :
    (W.xcellProgram Ch ρ (R.xphysAlphabetId laws D C)).run (b, (pos, xctxOf laws enc C U p ℓ)) =
      W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ) pos b := by
  unfold xctxOf xpreOf
  rw [xcellProgram_run]
  cases hA : xtreeOf laws enc p ℓ with
  | none =>
    rw [xgatedTrace_printed_none_of_nodesOK ρ U hw p ℓ hn hA pos b]
    simp
  | some A =>
    rw [xgatedTrace_printed_some_of_nodesOK hr hW hC hR hrb hri hra snake ρ C U hw p ℓ hn A hA pos hpos hlt b]
    simp

/-- **The density cell at a printed tree is the trace of its cut density** (Section 15). -/
theorem xdensProgram_eq_densTrace (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D)
    (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w) (p : PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) (hn : NodesOK laws enc p ℓ) :
    (W.xdensProgram Ch ρ (R.xphysAlphabetId laws D C)).run (xctxOf laws enc C U p ℓ) =
      densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) := by
  unfold xctxOf xpreOf
  rw [xdensProgram_run]
  cases hA : xtreeOf laws enc p ℓ with
  | none =>
    rw [xdensTrace_printed_none_of_nodesOK hrb hri hra e U hw p ℓ hn hA]
    simp
  | some A =>
    rw [xdensTrace_printed_some_of_nodesOK hr hW hC hR hrb hri hra snake ρ C U hw p ℓ hn A hA]
    simp

variable (proj pass) in
/-- **The printer of a printed tree** (Theorem 15.20, Step 7): from the clusters, at increasing positions inside the
word, and the context of a printed tree whose encoder is correct at its nodes, the printer prints the word of pieces,
the blocks selected at the nonempty clusters from the gated traces and the trace of the cut density, the zero test of
that trace and the trace times `κ`. -/
theorem xprinterProgram_run_printed (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake)
    {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.XPhysCodes D)
    (b₀ : Fin V.blockCount) (κ : L.K) (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w)
    (p : PrintedTree R.signature N w) (ℓ : Expr.Labels R.Perms R.readerCount p.toExpr) (hn : NodesOK laws enc p ℓ)
    (cl : List (List ℕ))
    (hcl : ∀ pos ∈ cl, pos.Pairwise (· < ·) ∧ ∀ q ∈ pos, q < U.length) :
    (W.xprinterProgram Ch ρ (R.xphysAlphabetId laws D C) b₀ κ).run (cl, xctxOf laws enc C U p ℓ) =
      ((U, xtraceBlocks V b₀ U (W.gatedTrace proj pass Ch ρ U (termOn laws U hw p.toExpr ℓ))
          (densTrace laws rd e U (termOn laws U hw p.toExpr ℓ)) (cl.filter fun pos => decide (0 < pos.length))),
        ((Overlap.Doubling.zeroFlag L).run (densTrace laws rd e U (termOn laws U hw p.toExpr ℓ)),
          densTrace laws rd e U (termOn laws U hw p.toExpr ℓ) * κ)) := by
  have hd := xdensProgram_eq_densTrace hr hW hC hR hrb hri hra snake ρ C U hw p ℓ hn
  rw [xprinterProgram_run, hd]
  refine Prod.ext (Prod.ext rfl (xtraceBlocks_congr b₀ U _ (fun pos hpos b => ?_) rfl)) rfl
  have hm := (List.mem_filter.mp hpos).1
  exact xcellProgram_eq_gatedTrace proj pass hr hW hC hR hrb hri hra snake ρ C U hw p ℓ hn pos (hcl pos hm).1
    (hcl pos hm).2 b

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

