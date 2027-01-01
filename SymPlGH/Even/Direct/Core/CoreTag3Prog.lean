module

public import SymPlGH.Even.Direct.Core.CoreChordState
public import SymPlGH.Even.Direct.Core.CoreGatherFuses
public import SymPlGH.Even.Direct.Tag3.Tag3ProgClearEvents
public import SymPlGH.Even.Direct.Tag3.Tag3Scale

/-!
# The move of tag 3 on a white bigon as one program

Theorem 14.10 and Lemmas 14.20, 14.23 and 14.34: the
move of tag 3 on a white bigon (`ReplayTable.tag3State`) is the clearing, the gather and the move on the chord they
read, on the state with the empty word appended; its scale is the scale of the gather (`ReplayTable.tag3Scale`) times
`q⁻¹`. The wires born in the gather start new strands and are listed in the record by continuations onto themselves
(`MacroState.afterBorn`, `bornEvents`, `bornStarts`).

On a state with a ledger, a table of its drawing data and the darts the move reads off the live map (`T3Ctx`,
`t3Ctx`), the move is one program (`tag3Program`): the clearing (`tag3ClearProg`, its events `tag3ClearEvProg`), the inner
side `w` read off the clearing up to the bundling of the stem of `P`, the gather (`gatherP`), the state after the
gather (`afterBornProgram`), the move on the chord (`chordStateProgram`), and the ledger of the state times the ledger of the
gather and the inverse of the ledger of `q`. When the table holds the drawing data of the state and the fusions of the
gather take their disks, with tables and ledgers of the folded extraction, its run is the move of tag 3 and a ledger
whose value is the value of the ledger of the state times the scale of the move and `q⁻¹` (`tag3P_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run)

/-! ## The state after the gather -/

/-- Pairing indices with a constant and projecting gives the range paired with the constant. -/
theorem mapIdx_fst_eq_range {α : Type} (c : ℕ) (l : List α) :
    ((l.mapIdx fun j a => (j, a)).map fun q => (c, q.1)) = (List.range l.length).map fun j => (c, j) := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp

section Born

variable {I : Type} {eI : BitEncoding I}

/-- The continuations of born wires onto themselves (`bornEvents`). -/
def bornEventsProgram (B : Program I (List (ℕ × Word)) eI bornB) : Program I (List WiringEvent) eI
    (listBitEncoding wiringEventBits) :=
  let p : Program ((ℕ × Word) × I) (ℕ × Word) (prodBitEncoding (prodBitEncoding NB (listBitEncoding PortB)) eI)
    (prodBitEncoding NB (listBitEncoding PortB)) := entProgram _
  let iv := ivProgram ((projectFirst NB _).comp p) (lengthProgram ((projectSecond NB _).comp p))
  mapWithProgram B (evP WiringEvent.continuation (consP iv (singleProgram iv)))

/-- Running the program `bornEventsProgram B` on `i` returns `bornEvents (B.run i)`. -/
@[simp] theorem bornEventsProgram_run (B : Program I (List (ℕ × Word)) eI bornB) (i : I) :
    (bornEventsProgram B).run i = bornEvents (B.run i) := by
  simp [bornEventsProgram, bornEvents]

/-- The starts of born wires (`bornStarts`). -/
def bornStartsProgram (B : Program I (List (ℕ × Word)) eI bornB) : Program I (List StrandStart) eI
    (listBitEncoding (prodBitEncoding NB NB)) :=
  let PB := prodBitEncoding NB (listBitEncoding PortB)
  let p : Program ((ℕ × Word) × I) (ℕ × Word) (prodBitEncoding PB eI) PB := entProgram _
  flatMapWithProgram B (mapWithProgram (enumProgram ((projectSecond NB _).comp p))
    ((inProgram ((projectFirst NB _).comp p)).fanout ((projectFirst NB PortB).comp (entProgram _))))

/-- Running the program `bornStartsProgram B` on `i` returns `bornStarts (B.run i)`. -/
@[simp] theorem bornStartsProgram_run (B : Program I (List (ℕ × Word)) eI bornB) (i : I) :
    (bornStartsProgram B).run i = bornStarts (B.run i) := by
  simp only [bornStartsProgram, flatMapWithProgram_run, mapWithProgram_run, enumProgram_run, Program.comp_run, projectSecond_run,
    entProgram_run, inProgram_run, projectFirst_run, Program.fanout_run, bornStarts]
  congr 1
  funext p
  exact mapIdx_fst_eq_range p.1 p.2

/-- **The replay state after a move with born wires** (`MacroState.afterBorn`). -/
def afterBornProgram (s : Program I MacroState eI MSB) (d' : Program I Macro eI MB)
    (events : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits))
    (B : Program I (List (ℕ × Word)) eI bornB) :
    Program I MacroState eI MSB :=
  let rest := (projectSecond MB _).comp s
  let wiring := (projectFirst _ _).comp rest
  let strands := (projectFirst _ _).comp ((projectSecond _ _).comp rest)
  let probes := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp rest))
  d'.fanout ((appP (appP wiring events) (bornEventsProgram B)).fanout ((appP strands (bornStartsProgram B)).fanout
    (probes.fanout (nestingOfProgram.comp d'))))

/-- Running the program `afterBornProgram s d' events B` on `i` returns `(s.run i).afterBorn (d'.run i)
(events.run i) (B.run i)`. -/
@[simp] theorem afterBornProgram_run (s : Program I MacroState eI MSB) (d' : Program I Macro eI MB)
    (events : Program I (List WiringEvent) eI (listBitEncoding wiringEventBits))
    (B : Program I (List (ℕ × Word)) eI bornB) (i : I) :
    (afterBornProgram s d' events B).run i = (s.run i).afterBorn (d'.run i) (events.run i) (B.run i) := by
  simp [afterBornProgram, MacroState.afterBorn]

end Born

/-! ## The move of tag 3 -/

section Move

/-- **The darts the move of tag 3 reads off the live map**: the deleted `P` and `Q`, the surviving `Q` and `P`, the
darts after the surviving corners at their vertices, and the context of the move on the chord. -/
abbrev T3Ctx := (DartCtx × (DartCtx × (DartCtx × DartCtx))) × ((List ℕ × List ℕ) × ChordCtx)

/-- The encoding of the darts the move of tag 3 reads. -/
abbrev t3CB : BitEncoding T3Ctx :=
  prodBitEncoding (prodBitEncoding dartCB (prodBitEncoding dartCB (prodBitEncoding dartCB dartCB)))
    (prodBitEncoding (prodBitEncoding nsB nsB) chCB)

/-- The darts the move of tag 3 at the white bigon `d` reads. -/
def t3Ctx (M : LiveMap) (d : ℕ) : T3Ctx :=
  ((dartCtx M (M.bigonP d), dartCtx M (M.bigonQ d), dartCtx M (M.face (M.bigonQ d)), dartCtx M (M.face (M.bigonP d))),
    ((M.vertexAfter (M.face (M.bigonQ d)), M.vertexAfter (M.face (M.bigonP d))), chordCtx M d))

/-- **The input of the move of tag 3**: the state with its ledger, the table of its drawing data and the darts. -/
abbrev T3In (G : Type) [CommGroup G] (k : ℕ) := (MacroState × ScalarLedger G k) × (DataTab × T3Ctx)

/-- The encoding of the input of the move of tag 3. -/
abbrev t3InB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (T3In G k) :=
  prodBitEncoding (prodBitEncoding MSB (scalarLedgerBits G k)) (prodBitEncoding dTB t3CB)

/-- The output of the move of tag 3: the state and its ledger. -/
abbrev T3Out (G : Type) [CommGroup G] (k : ℕ) := MacroState × ScalarLedger G k

/-- The encoding of the output of the move of tag 3. -/
abbrev t3OutB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (T3Out G k) :=
  prodBitEncoding MSB (scalarLedgerBits G k)

section Stages

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The state. -/
def t3SP : Program (T3In G k) MacroState (t3InB G k) MSB :=
  (projectFirst MSB _).comp ((projectFirst _ _).comp (Program.identity (t3InB G k)))

/-- The ledger of the state. -/
def t3LedProgram : Program (T3In G k) (ScalarLedger G k) (t3InB G k) (scalarLedgerBits G k) :=
  (projectSecond MSB _).comp ((projectFirst _ _).comp (Program.identity (t3InB G k)))

/-- The table of drawing data. -/
def t3TP : Program (T3In G k) DataTab (t3InB G k) dTB :=
  (projectFirst dTB _).comp ((projectSecond _ _).comp (Program.identity (t3InB G k)))

/-- The darts the move reads. -/
def t3CP : Program (T3In G k) T3Ctx (t3InB G k) t3CB :=
  (projectSecond dTB _).comp ((projectSecond _ _).comp (Program.identity (t3InB G k)))

/-- The fresh base of the state. -/
def t3BP : Program (T3In G k) ℕ (t3InB G k) NB := freshBaseProgram t3SP

/-- The empty word of the state: the length of its word program. -/
def t3E₀P : Program (T3In G k) ℕ (t3InB G k) NB := lengthProgram (wordsP ((projectFirst MB _).comp t3SP))

/-- The dart of the deleted `Q`. -/
def t3QP : Program (T3In G k) DartCtx (t3InB G k) dartCB :=
  (projectFirst dartCB _).comp ((projectSecond dartCB _).comp ((projectFirst _ _).comp t3CP))

/-- **The input of the clearing**: the state with the empty word appended, its table and the context of the
clearing. -/
def t3ClrInProgram : Program (T3In G k) ClrPIn (t3InB G k) clrPInB :=
  ((extendEmptyProgram.comp ((projectFirst MB _).comp t3SP)).fanout t3TP).fanout
    (((projectFirst _ _).comp t3CP).fanout ((t3BP.fanout t3E₀P).fanout
      ((projectFirst _ _).comp ((projectSecond _ _).comp t3CP))))

/-- Running the program `t3SP` on `y` returns `y.1.1`. -/
@[simp] theorem t3SP_run (y : T3In G k) : t3SP.run y = y.1.1 := rfl
/-- Running the program `t3LedProgram` on `y` returns `y.1.2`. -/
@[simp] theorem t3LedProgram_run (y : T3In G k) : t3LedProgram.run y = y.1.2 := rfl
/-- Running the program `t3TP` on `y` returns `y.2.1`. -/
@[simp] theorem t3TP_run (y : T3In G k) : t3TP.run y = y.2.1 := rfl
/-- Running the program `t3CP` on `y` returns `y.2.2`. -/
@[simp] theorem t3CP_run (y : T3In G k) : t3CP.run y = y.2.2 := rfl

/-- Running the program `t3BP` on `y` returns `y.1.1.freshBase`. -/
theorem t3BP_run (y : T3In G k) : t3BP.run y = y.1.1.freshBase := by
  simp [t3BP]

/-- Running the program `t3E₀P` on `y` returns `y.1.1.1.1.length`. -/
theorem t3E₀P_run (y : T3In G k) : t3E₀P.run y = y.1.1.1.1.length := by
  simp [t3E₀P]

/-- Running the program `t3QP` on `((s, led), (t₀, t3Ctx M d))` returns `dartCtx M (M.bigonQ d)`. -/
theorem t3QP_run (M : LiveMap) (d : ℕ) (s : MacroState) (led : ScalarLedger G k) (t₀ : DataTab) :
    t3QP.run ((s, led), (t₀, t3Ctx M d)) = dartCtx M (M.bigonQ d) := rfl

/-- Running the clearing input program extends the words by an empty word and gives the clearing
context. -/
theorem t3ClrInProgram_run (M : LiveMap) (d : ℕ) (s : MacroState) (led : ScalarLedger G k) (t₀ : DataTab) :
    t3ClrInProgram.run ((s, led), (t₀, t3Ctx M d)) = ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase
      s.1.1.length (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))) := by
  simp only [t3ClrInProgram, Program.fanout_run, Program.comp_run, extendEmptyProgram_run, projectFirst_run, t3SP_run, t3TP_run,
    t3CP_run, t3BP_run, t3E₀P_run, projectSecond_run]
  rfl

/-- **The inner side `w` after the clearing** (`ReplayTable.tag3ClearW`): read off the stem of `Q` in the state of
the clearing before its last step. -/
def t3WP (C : CoreLabels) : Program (T3In G k) ℕ (t3InB G k) NB :=
  ifProgram (isNilProgram (ddStemProgram (tabAtProgram ((projectSecond MB dTB).comp ((clrS₅ C).comp t3ClrInProgram)) (dcI t3QP))))
    (sweepNameProgram t3BP (natProgram 6) (natProgram 1)) (sweepNameProgram t3BP (natProgram 7) (natProgram 3))

/-- Running the program `t3WP (ofTable T)` on `((s, led), (t₀, t3Ctx M d))` returns the value of
`T.tag3ClearW` given in the statement. -/
theorem t3WP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (d : ℕ) (s : MacroState)
    (led : ScalarLedger G k) (t₀ : DataTab) :
    (t3WP (ofTable T)).run ((s, led), (t₀, t3Ctx M d)) = T.tag3ClearW M (toClear (s.1.extendWords [.empty]) t₀) d
      s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))) := by
  have h := clrS₅_sameCore T M (s.1.extendWords [.empty]) t₀ d s.freshBase s.1.1.length
    (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))
  have hs : (tabAt ((clrS₅ (ofTable T)).run ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase s.1.1.length
      (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))))).2 (M.bigonQ d)).2.2.2.1 =
      (T.tag3ClearP M (toClear (s.1.extendWords [.empty]) t₀) d s.freshBase s.1.1.length
        (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))).stem (M.bigonQ d) := by
    rw [h.stem]
    rfl
  have hq : (dartCtx M (M.bigonQ d)).1 = M.bigonQ d := rfl
  simp only [t3WP, ifProgram_run, isNilProgram_run, ddStemProgram_run, tabAtProgram_run, Program.comp_run, projectSecond_run, t3ClrInProgram_run,
    dcI_run, t3QP_run, sweepNameProgram_run, natProgram_run, t3BP_run, hq, hs, decide_eq_true_eq, ReplayTable.tag3ClearW]

end Stages

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- The gather on the state after the clearing. -/
def t3GP (C : CoreLabels) (pl : List ℕ) : Program (T3In G k) (GathOut G k) (t3InB G k) (gathOutB G k) :=
  (gatherP tab lt C pl).comp (((tag3ClearProg C).comp t3ClrInProgram).fanout (t3QP.fanout ((t3BP.fanout t3E₀P).fanout
    (t3WP C))))

/-- **The move of tag 3 on a white bigon as one program**, for the labels `pl` of the physical coupons. -/
def tag3Program (C : CoreLabels) (pl : List ℕ) : Program (T3In G k) (T3Out G k) (t3InB G k) (t3OutB G k) :=
  let g := t3GP tab lt C pl
  let cs₂ := (projectFirst cSB _).comp g
  let g₂ := (projectSecond cSB _).comp g
  let kk := (projectFirst NB _).comp g₂
  let g₃ := (projectSecond NB _).comp g₂
  let interior := (projectFirst VsB _).comp g₃
  let g₄ := (projectSecond VsB _).comp g₃
  let io := (projectFirst nsB _).comp g₄
  let g₅ := (projectSecond nsB _).comp g₄
  let born := (projectFirst bornB _).comp g₅
  let gev := (projectFirst _ _).comp ((projectSecond bornB _).comp g₅)
  let gled := (projectSecond _ _).comp ((projectSecond bornB _).comp g₅)
  let s₂ := afterBornProgram t3SP ((projectFirst MB dTB).comp cs₂) (appP ((tag3ClearEvProg C).comp t3ClrInProgram) gev) born
  let ys := (sweepNameProgram t3BP (natProgram 5) (natProgram 3)).fanout ((sweepNameProgram t3BP (natProgram 5) (natProgram 4)).fanout
    ((sweepNameProgram t3BP kk (natProgram 3)).fanout (sweepNameProgram t3BP kk (natProgram 4))))
  let cctx : Program (T3In G k) ChordCtx (t3InB G k) chCB := (projectSecond _ _).comp ((projectSecond _ _).comp t3CP)
  let s₃ := (chordStateProgram C).comp (s₂.fanout (((projectSecond MB dTB).comp cs₂).fanout (cctx.fanout (ys.fanout
    (io.fanout interior)))))
  s₃.fanout (ledMulProgram (ledMulProgram t3LedProgram gled) (ledInvProgram (constant _ _ lt.q)))

end Move

/-! ## The program of the move is the move -/

section Run

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The program of the move of tag 3 computes it** (for Lemma 14.13): on a state whose
table holds its drawing data, when the fusions of the gather take their disks, with tables and ledgers of the folded
extraction, the run is the move of tag 3 on the white bigon `d` and a ledger whose value is the value of the ledger of
the state times the scale of the move and `q⁻¹`. -/
theorem tag3P_run (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (M : LiveMap) (d : ℕ) (s : MacroState) (led : ScalarLedger G k) (t₀ : DataTab)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hD : (clearData₀ s hostIn legs [] root stem fringe fun _ => 0).SameCore
      (toClear (s.1.extendWords [.empty]) t₀))
    (hF : X.GatherFuses M (T.tag3ClearedD M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
      s.1.1.length) d s.freshBase (sweepName s.freshBase 5 4)
      (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length)
      (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length) []
      (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
        s.1.1.length) (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length))) :
    let r := (tag3Program tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t₀, t3Ctx M d))
    r.1 = T.tag3State X M hostIn legs root stem fringe d s ∧
      val r.2 = val led * T.tag3Scale X M hostIn legs root stem fringe d s * (T.q : K)⁻¹ := by
  dsimp only
  -- the clearing on the table
  have hcl := tag3ClearProg_sameCore T M (s.1.extendWords [.empty]) t₀ d s.freshBase s.1.1.length
    (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d)))
  have hc := (T.tag3ClearD_sameCore M hD d s.freshBase s.1.1.length (M.vertexAfter (M.face (M.bigonQ d)))
    (M.vertexAfter (M.face (M.bigonP d)))).trans hcl
  have hw : (t3WP (ofTable T)).run ((s, led), (t₀, t3Ctx M d)) =
      T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length := by
    rw [t3WP_run]
    exact (T.tag3ClearW_eq M hD d _ _ _ _).symm
  have hev : (tag3ClearEvProg (ofTable T)).run (t3ClrInProgram.run ((s, led), (t₀, t3Ctx M d))) =
      T.tag3ClearEvents M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase s.1.1.length
        (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))) := by
    rw [t3ClrInProgram_run, tag3ClearEvProg_run]
    exact (T.tag3ClearEvents_eq M hD d _ _ _ _).symm
  -- the gather on the cleared state
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := gatherP_spec tab lt X val htab hlt M
    (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d _ _ s.freshBase s.1.1.length [] hc hF
  have hg : (t3GP tab lt (ofTable T) (CompileProg.physList T)).run ((s, led), (t₀, t3Ctx M d)) =
      (gatherP tab lt (ofTable T) (CompileProg.physList T)).run
        ((((tag3ClearProg (ofTable T)).run ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase s.1.1.length
          (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))))).1,
          ((tag3ClearProg (ofTable T)).run ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase s.1.1.length
          (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))))).2),
        (dartCtx M (M.bigonQ d), ((s.freshBase, s.1.1.length),
          T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
            s.1.1.length))) := by
    simp only [t3GP, Program.comp_run, Program.fanout_run, t3ClrInProgram_run, t3QP_run, t3BP_run, t3E₀P_run, hw,
      t3SP_run]
  set R := (gatherP tab lt (ofTable T) (CompileProg.physList T)).run
    ((((tag3ClearProg (ofTable T)).run ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase s.1.1.length
      (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))))).1,
      ((tag3ClearProg (ofTable T)).run ((s.1.extendWords [.empty], t₀), clearCtx M d s.freshBase s.1.1.length
      (M.vertexAfter (M.face (M.bigonQ d))) (M.vertexAfter (M.face (M.bigonP d))))).2),
    (dartCtx M (M.bigonQ d), ((s.freshBase, s.1.1.length),
      T.tag3ClearedW M (clearData₀ s hostIn legs [] root stem fringe fun _ => 0) d s.freshBase
        s.1.1.length))) with hR
  clear_value R
  -- the run of the program
  unfold tag3Program
  simp only [Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, hg, afterBornProgram_run, appP_run,
    hev, t3SP_run, t3LedProgram_run, ledMulProgram_run, ledInvProgram_run, constant_run, t3CP_run, sweepNameProgram_run, natProgram_run, t3BP_run]
  refine ⟨?_, ?_⟩
  · rw [show (t3Ctx M d).2.2 = chordCtx M d from rfl, chordStateProgram_run]
    unfold ReplayTable.tag3State ReplayTable.tag3StateFrom ReplayTable.tag3GatherState
    rw [← g₂, ← g₃, ← g₄, ← g₅, g₁.m]
    rw [ReplayTable.tag3GatherEvents, List.append_assoc (T.tag3ClearEvents _ _ _ _ _ _ _), ← g₆]
    rw [g₁.hostIn, g₁.root, g₁.legs, g₁.fringe]
    rfl
  · rw [map_mul, map_mul, map_inv, g₇, ← hlt.q]
    rfl

end Run

end SymPlGH.Record.Direct.CoreProg
