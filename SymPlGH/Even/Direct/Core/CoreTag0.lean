module

public import SymPlGH.Even.Direct.Core.CoreNesting

/-!
# The programs of the degree-two move when a neighbour has degree two

Lemmas 14.8, 14.23 and 14.34: the move of
tag 0 in the cases B and C contracts two stems (`ReplayTable.tag0StateB`, `ReplayTable.tag0StateC`). At a state and
a row of the schedule the data of the writer are those read off the row and the drawing (`readMap`, `hostInOf`,
`rootOf`, `stemOf`), so the move is a function of the state and the row (`tag0BCore`, `tag0CCore`). It is computed by
a program (`tag0BP`, `tag0CP`): the darts of the move from the row and the corners, the two stems by the walk, the
two merges of the stem regions over the extended word program (`leafWriteProgram`, the writer `degreeTwoWriteLeaf`), in
the case C the exchange of the names of the two corners (`swapRenameProgram`), and the state of the subdrawing with its
nesting record (`withSubdrawingProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Source (NumericCheckerboardScheduleState numericCheckerboardScheduleStateBits)
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run notP notP_run
  addP addP_run appP appP_run singleProgram singleProgram_run consP consP_run optCaseE optCaseE_run)

/-! ## The moves as functions of the state and the row -/

section Spec

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 in the case B at a state and a row** (for Lemma 14.13): the writer on the data read off the row
and the drawing. -/
def tag0BCore (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (T.tag0StateB (readMap (ofTable T) s.1.1.2.2 step) (hostInOf (ofTable T) s.1.1.2.2 step)
    (rootOf (ofTable T) s.1.1.2.2 step) (stemOf (ofTable T) s.1.1.2.2 step) (stepDart step) s.1, s.2)

/-- **The move of tag 0 in the case C at a state and a row** (for Lemma 14.13). -/
def tag0CCore (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (T.tag0StateC (readMap (ofTable T) s.1.1.2.2 step) (hostInOf (ofTable T) s.1.1.2.2 step)
    (rootOf (ofTable T) s.1.1.2.2 step) (stemOf (ofTable T) s.1.1.2.2 step) (stepDart step) s.1, s.2)

end Spec

/-! ## The writer of a contracted leaf -/

/-- The data of a stem for the writer: its root, its links, the incoming and the outgoing host ribbons. -/
abbrev StemData := ℕ × (List StripLink × (ℕ × ℕ))

/-- The encoding of the data of a stem. -/
abbrev StemB : BitEncoding StemData := prodBitEncoding NB (prodBitEncoding linksB (prodBitEncoding NB NB))

/-- The input of the writer of a contracted leaf: the drawing, the shore and the data of the two stems. -/
abbrev leafIB : BitEncoding (Macro × (Bool × (StemData × StemData))) :=
  prodBitEncoding MB (prodBitEncoding BB (prodBitEncoding StemB StemB))

/-- The merge of the region of one stem. -/
def stemMergeProgram (C : CoreLabels) {I : Type} {eI : BitEncoding I} (m : Program I Macro eI MB) (s : Program I Bool eI BB)
    (st : Program I StemData eI StemB) : Program I Macro eI MB :=
  let r := (projectFirst NB _).comp st
  let L := (projectFirst linksB _).comp ((projectSecond NB _).comp st)
  let a := (projectFirst NB NB).comp ((projectSecond linksB _).comp ((projectSecond NB _).comp st))
  let b := (projectSecond NB NB).comp ((projectSecond linksB _).comp ((projectSecond NB _).comp st))
  mergeRegionProgram.comp (m.fanout (((regionProgram C).comp (s.fanout (r.fanout (a.fanout (b.fanout L))))).fanout
    ((linkLegsProgram.comp (r.fanout L)).fanout (stemPairsProgram.comp (a.fanout (b.fanout L))))))

/-- Running the stem merge program returns the state with the region of the stem merged. -/
@[simp] theorem stemMergeProgram_run (C : CoreLabels) {I : Type} {eI : BitEncoding I} (m : Program I Macro eI MB)
    (s : Program I Bool eI BB) (st : Program I StemData eI StemB) (i : I) :
    (stemMergeProgram C m s st).run i = (m.run i).mergeRegion
      (regionOf C (s.run i) (st.run i).1 (st.run i).2.2.1 (st.run i).2.2.2 (st.run i).2.1)
      (linkLegs (st.run i).1 (st.run i).2.1) (stemPairs (st.run i).2.2.1 (st.run i).2.2.2 (st.run i).2.1) := by
  simp [stemMergeProgram]

/-- **The writer of a contracted leaf** (`ReplayTable.degreeTwoWriteLeaf`): the stem of the first data is merged at
the other shore, then the stem of the second data at the shore. -/
def leafWriteProgram (C : CoreLabels) : Program (Macro × (Bool × (StemData × StemData))) Macro leafIB MB :=
  let m : Program (Macro × (Bool × (StemData × StemData))) Macro leafIB MB := projectFirst MB _
  let s : Program (Macro × (Bool × (StemData × StemData))) Bool leafIB BB :=
    (projectFirst BB _).comp (projectSecond MB _)
  let z : Program (Macro × (Bool × (StemData × StemData))) StemData leafIB StemB :=
    (projectFirst StemB StemB).comp ((projectSecond BB _).comp (projectSecond MB _))
  let y : Program (Macro × (Bool × (StemData × StemData))) StemData leafIB StemB :=
    (projectSecond StemB StemB).comp ((projectSecond BB _).comp (projectSecond MB _))
  stemMergeProgram C (stemMergeProgram C m (notP s) z) s y

/-- Running the program `leafWriteProgram (ofTable T)` on `(m,(s,((rz,(Lz,(az,bz))),(ry,(Ly,(ay,hy))))))`
returns `T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy`. -/
theorem leafWriteProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (s : Bool)
    (rz : ℕ) (Lz : List StripLink) (az bz ry : ℕ) (Ly : List StripLink) (ay hy : ℕ) :
    (leafWriteProgram (ofTable T)).run (m,(s,((rz,(Lz,(az,bz))),(ry,(Ly,(ay,hy)))))) =
      T.degreeTwoWriteLeaf m s rz Lz az bz ry Ly ay hy := by
  simp [leafWriteProgram, ReplayTable.degreeTwoWriteLeaf, regionOf_ofTable]

/-! ## The state of a subdrawing -/

/-- The encoding of a strand start. -/
abbrev StartB : BitEncoding StrandStart := prodBitEncoding NB NB

/-- **The state of a subdrawing** (`MacroState.withSubdrawing`): the new drawing, the record, the starts and the probes
kept, and its nesting record. -/
def withSubdrawingProgram : Program (MacroState × Macro) MacroState (prodBitEncoding macroStateBits MB) macroStateBits :=
  let st : Program (MacroState × Macro) MacroState (prodBitEncoding macroStateBits MB) macroStateBits :=
    projectFirst macroStateBits MB
  let d : Program (MacroState × Macro) Macro (prodBitEncoding macroStateBits MB) MB := projectSecond macroStateBits MB
  let rest := (projectSecond MB _).comp st
  let wiring := (projectFirst _ _).comp rest
  let starts : Program (MacroState × Macro) (List StrandStart) (prodBitEncoding macroStateBits MB)
      (listBitEncoding StartB) := (projectFirst _ _).comp ((projectSecond _ _).comp rest)
  let probes := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp rest))
  d.fanout (wiring.fanout (starts.fanout (probes.fanout (nestingOfProgram.comp d))))

/-- Running the program `withSubdrawingProgram` on `(s,d)` returns `s.withSubdrawing d`. -/
@[simp] theorem withSubdrawingProgram_run (s : MacroState) (d : Macro) : withSubdrawingProgram.run (s,d) = s.withSubdrawing d := by
  simp only [withSubdrawingProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, nestingOfProgram_run,
    MacroState.withSubdrawing]

/-! ## The darts and the stems of the move -/

section Darts

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The input of a core program: a state and a row of the schedule. -/
abbrev coreIB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (DirectState MacroState G k × FieldedCheckerboardStep) :=
  prodBitEncoding (directStateBits macroStateBits G k) fieldedCheckerboardStepBits

/-- The input type of a core program. -/
abbrev CoreI (G : Type) [CommGroup G] (k : ℕ) := DirectState MacroState G k × FieldedCheckerboardStep

/-- The state of the input. -/
def cState : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  projectFirst _ _

/-- The row of the input. -/
def cStep : Program (CoreI G k) FieldedCheckerboardStep (coreIB G k) fieldedCheckerboardStepBits := projectSecond _ _

/-- The replay state of the input. -/
def cMS : Program (CoreI G k) MacroState (coreIB G k) macroStateBits := (projectFirst _ _).comp cState

/-- The drawing of the input. -/
def cMacro : Program (CoreI G k) Macro (coreIB G k) MB := (projectFirst _ _).comp cMS

/-- The nodes of the drawing of the input. -/
def cNodes : Program (CoreI G k) (List MacroVertex) (coreIB G k) VsB :=
  (projectSecond ribB VsB).comp ((projectSecond WPB _).comp cMacro)

/-- The schedule state of the row. -/
def cRow : Program (CoreI G k) NumericCheckerboardScheduleState (coreIB G k) numericCheckerboardScheduleStateBits :=
  (projectFirst _ _).comp ((projectFirst _ _).comp cStep)

/-- The original names of the darts at the row. -/
def cNames : Program (CoreI G k) (List ℕ) (coreIB G k) (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp cRow)

/-- The rotation table at the row. -/
def cRot : Program (CoreI G k) (List ℕ) (coreIB G k) (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp cRow)))

/-- The pairing table at the row. -/
def cPair : Program (CoreI G k) (List ℕ) (coreIB G k) (listBitEncoding NB) :=
  (projectSecond _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp cRow)))

/-- The dart of the move selected at the row. -/
def cDart : Program (CoreI G k) ℕ (coreIB G k) NB :=
  optCaseE ((projectFirst _ _).comp ((projectSecond _ _).comp cStep))
    ((projectFirst NB NB).comp ((projectSecond _ _).comp (projectFirst _ (coreIB G k)))) (constant _ NB 0)

/-- Running the program `cMS` on `(s,step)` returns `s.1`. -/
@[simp] theorem cMS_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cMS (G := G) (k := k)).run (s,step) = s.1 := rfl

/-- Running the program `cMacro` on `(s,step)` returns `s.1.1`. -/
@[simp] theorem cMacro_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cMacro (G := G) (k := k)).run (s,step) = s.1.1 := rfl

/-- Running the program `cNodes` on `(s,step)` returns `s.1.1.2.2`. -/
@[simp] theorem cNodes_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cNodes (G := G) (k := k)).run (s,step) = s.1.1.2.2 := rfl

/-- Running the program `cNames` on `(s,step)` returns `stepName step`. -/
@[simp] theorem cNames_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cNames (G := G) (k := k)).run (s,step) = stepName step := rfl

/-- Running the program `cRot` on `(s,step)` returns `stepRot step`. -/
@[simp] theorem cRot_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cRot (G := G) (k := k)).run (s,step) = stepRot step := rfl

/-- Running the program `cPair` on `(s,step)` returns `stepPair step`. -/
@[simp] theorem cPair_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cPair (G := G) (k := k)).run (s,step) = stepPair step := rfl

/-- Running the program `cDart (G := G) (k := k)` on `(s,step)` returns `stepDart step`. -/
@[simp] theorem cDart_run (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cDart (G := G) (k := k)).run (s,step) = stepDart step := by
  obtain ⟨a, mv, b⟩ := step
  simp only [cDart, optCaseE_run, Program.comp_run, projectFirst_run, projectSecond_run, cStep]
  cases mv <;> rfl

/-- The original name of a dart at the row. -/
def cNameOf (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) ℕ (coreIB G k) NB := getDP x cNames 0

/-- A reader of the drawing at the original name of a dart. -/
def cRead {X : Type} {eX : BitEncoding X} (rd : Program (List MacroVertex × ℕ) X (prodBitEncoding VsB NB) eX)
    (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) X (coreIB G k) eX :=
  rd.comp (cNodes.fanout (cNameOf x))

/-- Running the program `cRead rd x` on `(s,step)` returns `rd.run (s.1.1.2.2, (stepName step).getD
(x.run (s,step)) 0)`. -/
@[simp] theorem cRead_run {X : Type} {eX : BitEncoding X} (rd : Program (List MacroVertex × ℕ) X (prodBitEncoding VsB NB) eX)
    (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cRead rd x).run (s,step) = rd.run (s.1.1.2.2, (stepName step).getD (x.run (s,step)) 0) := by
  simp [cRead, cNameOf, getDP_run]

/-- The data of the stem of a dart for the writer. -/
def cStem (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) : Program (CoreI G k) StemData (coreIB G k) StemB :=
  let n := cNameOf x
  (cRead (readRootProgram C) x).fanout ((cRead (readStemProgram C) x).fanout ((cRead (readHostInProgram C) x).fanout
    (addP (addP (addP n n) n) (constant _ NB 1))))

/-- Running the program `cStem C x` on `(s,step)` returns `let o`. -/
theorem cStem_run (C : CoreLabels) (x : Program (CoreI G k) ℕ (coreIB G k) NB) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (cStem C x).run (s,step) =
      let o := (stepName step).getD (x.run (s,step)) 0
      (readRoot C s.1.1.2.2 o, (readStem C s.1.1.2.2 o, (readHostIn C s.1.1.2.2 o, hostName o))) := by
  simp only [cStem, Program.fanout_run, cRead_run, readRootProgram_run, readStemProgram_run, readHostInProgram_run, addP_run,
    constant_run, cNameOf, getDP_run, cNames_run, hostName]
  congr 3
  omega

/-- The black dart of a degree-two vertex at the dart of the row (`LiveMap.degreeTwoBlack`). -/
def cDz (C : CoreLabels) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  ifProgram (cRead (readBlackProgram C) cDart) cDart (getDP cDart cRot 0)

/-- Running the program `cDz C` on `(s,step)` returns `(readMap C s.1.1.2.2 step).degreeTwoBlack
(stepDart step)`. -/
theorem cDz_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cDz C).run (s,step) = (readMap C s.1.1.2.2 step).degreeTwoBlack (stepDart step) := by
  simp [cDz, LiveMap.degreeTwoBlack, readMap, getDP_run]

/-- The dart of the corner of `x` before `z` (`pair (rot dz)`). -/
def cDx (C : CoreLabels) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  getDP (getDP (cDz C) cRot 0) cPair 0

/-- Running the program `cDx C` on `(s,step)` returns `let M`. -/
theorem cDx_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cDx C).run (s,step) = let M := readMap C s.1.1.2.2 step; M.pair (M.rot (M.degreeTwoBlack (stepDart step))) := by
  simp [cDx, getDP_run, cDz_run, readMap]

/-- The dart of the corner of `x'` after `z` (`face dz = rot (pair dz)`). -/
def cDx' (C : CoreLabels) : Program (CoreI G k) ℕ (coreIB G k) NB :=
  getDP (getDP (cDz C) cPair 0) cRot 0

/-- Running the program `cDx' C` on `(s,step)` returns `let M := readMap C s.1.1.2.2 step; M.face
(M.degreeTwoBlack (stepDart step))`. -/
theorem cDx'_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (cDx' C).run (s,step) = let M := readMap C s.1.1.2.2 step; M.face (M.degreeTwoBlack (stepDart step)) := by
  simp [cDx', getDP_run, cDz_run, readMap, LiveMap.face]

/-! ## The two cases -/

/-- The replay state and the ledger of the output from a new replay state. -/
def cOut (st : Program (CoreI G k) MacroState (coreIB G k) macroStateBits) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  st.fanout ((projectSecond _ _).comp cState)

/-- **The program of the move of tag 0 in the case B.** -/
def tag0BP (C : CoreLabels) : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k)
    (directStateBits macroStateBits G k) :=
  let sx := cRead (readShoreProgram C) (cDx C)
  let drawing := (leafWriteProgram C).comp ((extendEmptyProgram.comp cMacro).fanout (sx.fanout ((cStem C (cDz C)).fanout
    (cStem C (cDx C)))))
  cOut (withSubdrawingProgram.comp (cMS.fanout drawing))

/-- Running the program `tag0BP (ofTable T)` on `(s,step)` returns `tag0BCore T s step`. -/
theorem tag0BP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : (tag0BP (ofTable T)).run (s,step) = tag0BCore T s step := by
  simp only [tag0BP, cOut, Program.fanout_run, Program.comp_run, withSubdrawingProgram_run, cMS_run, cMacro_run,
    extendEmptyProgram_run, cStem_run, cRead_run, readShoreProgram_run, cDz_run, cDx_run]
  rw [leafWriteProgram_run]
  rfl

/-- **The program of the move of tag 0 in the case C.** -/
def tag0CP (C : CoreLabels) : Program (CoreI G k) (DirectState MacroState G k) (coreIB G k)
    (directStateBits macroStateBits G k) :=
  let sz := cRead (readShoreProgram C) (cDz C)
  let nx := cNameOf (cDx C)
  let nx' := cNameOf (cDx' C)
  let legN := fun (n : Program (CoreI G k) ℕ (coreIB G k) NB) => addP (addP n n) n
  let hostN := fun (n : Program (CoreI G k) ℕ (coreIB G k) NB) => addP (legN n) (constant _ NB 1)
  let leaf := (leafWriteProgram C).comp ((extendEmptyProgram.comp cMacro).fanout (sz.fanout ((cStem C (cDx' C)).fanout
    (cStem C (cDz C)))))
  let drawing := swapRenameProgram.comp (leaf.fanout ((legN nx).fanout ((legN nx').fanout ((hostN nx).fanout (hostN nx')))))
  cOut (withSubdrawingProgram.comp (cMS.fanout drawing))

/-- Running the program `tag0CP (ofTable T)` on `(s,step)` returns `tag0CCore T s step`. -/
theorem tag0CP_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : (tag0CP (ofTable T)).run (s,step) = tag0CCore T s step := by
  have h3 : ∀ n : ℕ, n + n + n = 3 * n := fun n => by omega
  simp only [tag0CP, cOut, Program.fanout_run, Program.comp_run, withSubdrawingProgram_run, cMS_run, cMacro_run,
    extendEmptyProgram_run, cStem_run, cRead_run, readShoreProgram_run, cDz_run, cDx_run, cDx'_run, swapRenameProgram_run, addP_run,
    constant_run, cNameOf, getDP_run, cNames_run, h3]
  rw [leafWriteProgram_run]
  rfl

end Darts

end SymPlGH.Record.Direct.CoreProg
