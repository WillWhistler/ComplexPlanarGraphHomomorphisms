module

public import SymPlGH.Even.Direct.Core.CoreChordNodes
public import SymPlGH.Even.Direct.Core.CoreWordLens
public import SymPlGH.Even.Direct.Tag3.Tag3ProgClear

/-!
# The move of tag 3 on a white bigon read as one chord, as a program

Theorem 14.10 and Lemma 14.23: the move on a chord
(`ReplayTable.tag3WriteChord`) renames the leg of the corner of every dart of the segment with its fifth new name
(`chordRename`), appends the empty word (`chordPrepared`) and replaces the old region by the unfolded new one
(`ReplayTable.tag3WriteChordSeg`), with the names of the chord read off the drawing data (`chordNamesOf`); its record
appends a continuation of the whole word of `e₃` onto every new `Y` ribbon (`chordNewYs`).

The darts the move reads come from the live map: the deleted and surviving corners and the darts of the segment with
their shores and names (`ChordCtx`, `chordCtx`); their fringe leaves come from the table of drawing data. On a state, a
drawing with such a table, the move and its events are one program (`chordWriteProgram`, `chordWriteProgram_run`), whose run is
the move with the drawing data of the table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run
  subP subP_run getDP getDP_run)

/-! ## The context of the move -/

/-- **The context of the move on a chord**: the darts of the deleted `P`, the deleted `Q`, the surviving `P` and the
surviving `Q`, and the darts of the segment with their shores and names. -/
abbrev ChordCtx := (DartCtx × (DartCtx × (DartCtx × DartCtx))) × List (ℕ × (Bool × ℕ))

/-- The encoding of the context of the move on a chord. -/
abbrev chCB : BitEncoding ChordCtx :=
  prodBitEncoding (prodBitEncoding dartCB (prodBitEncoding dartCB (prodBitEncoding dartCB dartCB)))
    (listBitEncoding (prodBitEncoding NB (prodBitEncoding BB NB)))

/-- The context of the move on the chord of the white bigon at `d`. -/
def chordCtx (M : LiveMap) (d : ℕ) : ChordCtx :=
  ((dartCtx M (M.bigonP d), dartCtx M (M.bigonQ d), dartCtx M (M.face (M.bigonP d)),
    dartCtx M (M.face (M.bigonQ d))), (M.chordDarts d).map fun o => (o, M.shore o, M.name o))

/-- **The input of the move on a chord**: the drawing, the table of drawing data, the context, the four `Y` ribbons
`e₁`, `u`, `w`, `e₃`, the internal ribbons and the interior, and the base. -/
abbrev ChWIn := Macro × (DataTab × (ChordCtx × ((ℕ × (ℕ × (ℕ × ℕ))) × (List ℕ × (List MacroVertex × ℕ)))))

/-- The encoding of the input of the move on a chord. -/
abbrev chWInB : BitEncoding ChWIn :=
  prodBitEncoding MB (prodBitEncoding dTB (prodBitEncoding chCB (prodBitEncoding
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) (prodBitEncoding nsB (prodBitEncoding VsB NB)))))

section Fields

variable {I : Type} {eI : BitEncoding I} (x : Program I ChWIn eI chWInB)

/-- The drawing. -/
def cwM : Program I Macro eI MB := (projectFirst MB _).comp x
/-- The table. -/
def cwT : Program I DataTab eI dTB := (projectFirst dTB _).comp ((projectSecond MB _).comp x)
/-- The context. -/
def cwC : Program I ChordCtx eI chCB :=
  (projectFirst chCB _).comp ((projectSecond dTB _).comp ((projectSecond MB _).comp x))
/-- The rest of the input. -/
def cwR : Program I ((ℕ × (ℕ × (ℕ × ℕ))) × (List ℕ × (List MacroVertex × ℕ))) eI
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) (prodBitEncoding nsB
      (prodBitEncoding VsB NB))) :=
  (projectSecond chCB _).comp ((projectSecond dTB _).comp ((projectSecond MB _).comp x))
/-- The four `Y` ribbons. -/
def cwY : Program I (ℕ × (ℕ × (ℕ × ℕ))) eI (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  (projectFirst _ _).comp (cwR x)
/-- `e₁`. -/
def cwE₁ : Program I ℕ eI NB := (projectFirst NB _).comp (cwY x)
/-- `u`. -/
def cwU : Program I ℕ eI NB := (projectFirst NB _).comp ((projectSecond NB _).comp (cwY x))
/-- `w`. -/
def cwW : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (cwY x)))
/-- `e₃`. -/
def cwE₃ : Program I ℕ eI NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp (cwY x)))
/-- The internal ribbons. -/
def cwIO : Program I (List ℕ) eI nsB := (projectFirst nsB _).comp ((projectSecond _ _).comp (cwR x))
/-- The interior. -/
def cwO : Program I (List MacroVertex) eI VsB :=
  (projectFirst VsB NB).comp ((projectSecond nsB _).comp ((projectSecond _ _).comp (cwR x)))
/-- The base. -/
def cwB : Program I ℕ eI NB :=
  (projectSecond VsB NB).comp ((projectSecond nsB _).comp ((projectSecond _ _).comp (cwR x)))

/-- Running the program `cwM x` on `i` returns `(x.run i).1`. -/
@[simp] theorem cwM_run (i : I) : (cwM x).run i = (x.run i).1 := rfl
/-- Running the program `cwT x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem cwT_run (i : I) : (cwT x).run i = (x.run i).2.1 := rfl
/-- Running the program `cwC x` on `i` returns `(x.run i).2.2.1`. -/
@[simp] theorem cwC_run (i : I) : (cwC x).run i = (x.run i).2.2.1 := rfl
/-- Running the program `cwE₁ x` on `i` returns `(x.run i).2.2.2.1.1`. -/
@[simp] theorem cwE₁_run (i : I) : (cwE₁ x).run i = (x.run i).2.2.2.1.1 := rfl
/-- Running the program `cwU x` on `i` returns `(x.run i).2.2.2.1.2.1`. -/
@[simp] theorem cwU_run (i : I) : (cwU x).run i = (x.run i).2.2.2.1.2.1 := rfl
/-- Running the program `cwW x` on `i` returns `(x.run i).2.2.2.1.2.2.1`. -/
@[simp] theorem cwW_run (i : I) : (cwW x).run i = (x.run i).2.2.2.1.2.2.1 := rfl
/-- Running the program `cwE₃ x` on `i` returns `(x.run i).2.2.2.1.2.2.2`. -/
@[simp] theorem cwE₃_run (i : I) : (cwE₃ x).run i = (x.run i).2.2.2.1.2.2.2 := rfl
/-- Running the program `cwIO x` on `i` returns `(x.run i).2.2.2.2.1`. -/
@[simp] theorem cwIO_run (i : I) : (cwIO x).run i = (x.run i).2.2.2.2.1 := rfl
/-- Running the program `cwO x` on `i` returns `(x.run i).2.2.2.2.2.1`. -/
@[simp] theorem cwO_run (i : I) : (cwO x).run i = (x.run i).2.2.2.2.2.1 := rfl
/-- Running the program `cwB x` on `i` returns `(x.run i).2.2.2.2.2.2`. -/
@[simp] theorem cwB_run (i : I) : (cwB x).run i = (x.run i).2.2.2.2.2.2 := rfl

variable (c : Program I DartCtx eI dartCB)

/-- The dart of a dart context. -/
def dcI : Program I ℕ eI NB := (projectFirst NB _).comp c
/-- The shore of a dart context. -/
def dcS : Program I Bool eI BB :=
  (projectFirst BB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c)))
/-- The name of a dart context. -/
def dcN : Program I ℕ eI NB := (projectFirst NB NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp c))))
/-- The vertex of a dart context. -/
def dcV : Program I ℕ eI NB := (projectSecond NB NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
  ((projectSecond NB _).comp ((projectSecond NB _).comp c))))

/-- Running the program `dcI c` on `i` returns `(c.run i).1`. -/
@[simp] theorem dcI_run (i : I) : (dcI c).run i = (c.run i).1 := rfl
/-- Running the program `dcS c` on `i` returns `(c.run i).2.2.2.1`. -/
@[simp] theorem dcS_run (i : I) : (dcS c).run i = (c.run i).2.2.2.1 := rfl
/-- Running the program `dcN c` on `i` returns `(c.run i).2.2.2.2.1`. -/
@[simp] theorem dcN_run (i : I) : (dcN c).run i = (c.run i).2.2.2.2.1 := rfl
/-- Running the program `dcV c` on `i` returns `(c.run i).2.2.2.2.2`. -/
@[simp] theorem dcV_run (i : I) : (dcV c).run i = (c.run i).2.2.2.2.2 := rfl

end Fields

/-! ## The move on a chord -/

section Write

variable {I : Type} {eI : BitEncoding I} (x : Program I ChWIn eI chWInB)

/-- The deleted `P`. -/
def cwProgram : Program I DartCtx eI dartCB := (projectFirst dartCB _).comp ((projectFirst _ _).comp (cwC x))
/-- The deleted `Q`. -/
def cwQ : Program I DartCtx eI dartCB :=
  (projectFirst dartCB _).comp ((projectSecond dartCB _).comp ((projectFirst _ _).comp (cwC x)))
/-- The surviving `P`. -/
def cwFP : Program I DartCtx eI dartCB := (projectFirst dartCB dartCB).comp ((projectSecond dartCB _).comp
  ((projectSecond dartCB _).comp ((projectFirst _ _).comp (cwC x))))
/-- The surviving `Q`. -/
def cwFQ : Program I DartCtx eI dartCB := (projectSecond dartCB dartCB).comp ((projectSecond dartCB _).comp
  ((projectSecond dartCB _).comp ((projectFirst _ _).comp (cwC x))))

/-- **The darts of the segment** with their shores, names and fringe leaves read off the table. -/
def cwDartsProgram : Program I (List SegDart) eI sDsB :=
  let e : Program ((ℕ × (Bool × ℕ)) × I) (ℕ × (Bool × ℕ)) (prodBitEncoding (prodBitEncoding NB (prodBitEncoding BB NB))
    eI) (prodBitEncoding NB (prodBitEncoding BB NB)) := entProgram _
  mapWithProgram ((projectSecond _ _).comp (cwC x))
    (((projectFirst NB _).comp e).fanout (((projectFirst BB NB).comp ((projectSecond NB _).comp e)).fanout
      (((projectSecond BB NB).comp ((projectSecond NB _).comp e)).fanout
        (ddFringeProgram (tabAtProgram (inProgram (cwT x)) ((projectFirst NB _).comp e))))))

/-- The corners of the segment (`chordSeg`). -/
def cwSegProgram : Program I (List SegTerm) eI segsB := segTermsOfProgram (cwB x) (natProgram 0) (cwDartsProgram x)

/-- The renaming of the move (`chordRename`). -/
def cwRenProgram : RenProgram I eI := pairSwapProgram (segPairsOfProgram (cwB x) (natProgram 0) (cwDartsProgram x))

/-- The names of the chord (`chordNamesOf`), read off the context, the table and the input. -/
def cwNamesProgram : NamesP I eI where
  rx := ddRootProgram (tabAtProgram (cwT x) (dcI (cwProgram x)))
  ry := ddRootProgram (tabAtProgram (cwT x) (dcI (cwQ x)))
  lx₁ := legNameProgram (dcN (cwProgram x))
  ly₂ := legNameProgram (dcN (cwQ x))
  lx₂ := chordFreshProgram (cwB x) (natProgram 0) 4
  ly₁ := legNameProgram (dcN (cwFP x))
  a := ddHostInProgram (tabAtProgram (cwT x) (dcI (cwProgram x)))
  h₁ := hostNameProgram (dcN (cwProgram x))
  b := hostNameProgram (dcN (cwFP x))
  c := ddHostInProgram (tabAtProgram (cwT x) (dcI (cwQ x)))
  h₂ := hostNameProgram (dcN (cwQ x))
  d := hostNameProgram (dcN (cwFQ x))
  e₁ := cwE₁ x
  u := cwU x
  w := cwW x
  e₃ := cwE₃ x
  a' := cwB x
  c' := addP (cwB x) (natProgram 3)

/-- The legs of a vertex renamed by the move. -/
def cwLegsProgram (v : Program I ℕ eI NB) : Program I (List ℕ) eI nsB :=
  mapWithProgram (ddLegsProgram (tabAtProgram (cwT x) v)) (renAtProgram (liftRenP (cwRenProgram x)) (entProgram NB))

/-- **The drawing prepared for the move** (`chordPrepared`): renamed, with the empty word appended. -/
def cwPreparedProgram : Program I Macro eI MB :=
  let m := cwM x
  let σ := cwRenProgram x
  (appP (wordsP m) (constant _ WPB [WordNode.empty])).fanout
    ((mapWithProgram (ribsProgram m) ((renAtProgram (liftRenP σ) ((projectFirst NB NB).comp (entProgram _))).fanout
      ((projectSecond NB NB).comp (entProgram _)))).fanout
      (mapWithProgram (nodesP m) (((projectFirst _ _).comp (entProgram VB)).fanout
        (mapWithProgram ((projectSecond _ _).comp (entProgram VB)) (renPortProgram (liftRenP σ))))))

/-- **The move of tag 3 on a white bigon read as one chord, on the drawing** (`ReplayTable.tag3WriteChord`). -/
def chordWriteProgram (C : CoreLabels) : Program ChWIn Macro chWInB MB :=
  let x := Program.identity chWInB
  let seg := cwSegProgram x
  tag3WriteChordSegProgram C (cwLegsProgram x (dcV (cwProgram x))) (cwLegsProgram x (dcV (cwQ x))) (cwIO x) (cwO x) (cwNamesProgram x)
    (lengthProgram (wordsP (cwM x))) (addressProgram (cwM x) (cwE₃ x)) (getDP (natProgram 0) seg ⟨false, 0, 0, 0, 0, 0, 0⟩)
    (dropP (natProgram 1) seg)
    (cwPreparedProgram x)

end Write

/-! ## The move is the move -/

section Run

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The darts of the segment read off the context are those of the live map. -/
theorem cwDartsProgram_run {I : Type} {eI : BitEncoding I} (x : Program I ChWIn eI chWInB) (M : LiveMap) (d : ℕ) (i : I)
    (hy : (x.run i).2.2.1 = chordCtx M d) :
    (cwDartsProgram x).run i = (M.chordDarts d).map (segDartOf M (toClear (x.run i).1 (x.run i).2.1).fringe) := by
  simp only [cwDartsProgram, mapWithProgram_run, Program.comp_run, cwC_run, hy, chordCtx]
  simp [List.map_map, segDartOf, Function.comp_def]

/-- The corners of the segment read off the context are those of the live map (`chordSeg`). -/
theorem cwSegProgram_run {I : Type} {eI : BitEncoding I} (x : Program I ChWIn eI chWInB) (M : LiveMap) (d : ℕ) (i : I)
    (hy : (x.run i).2.2.1 = chordCtx M d) :
    (cwSegProgram x).run i = chordSeg M (toClear (x.run i).1 (x.run i).2.1).fringe (x.run i).2.2.2.2.2.2 d := by
  simp only [cwSegProgram, segTermsOfProgram_run, natProgram_run, cwB_run, cwDartsProgram_run x M d i hy]
  rw [chordSeg, chordTerms_eq]

/-- **The program of the move on a chord computes the move**, with the drawing data of the table. -/
theorem chordWriteProgram_run (M : LiveMap) (d : ℕ) (m : Macro) (t : DataTab) (e₁ u w e₃ : ℕ) (IO : List ℕ)
    (Oold : List MacroVertex) (base : ℕ) :
    (chordWriteProgram (ofTable T)).run (m, (t, (chordCtx M d, ((e₁, u, w, e₃), (IO, (Oold, base)))))) =
      T.tag3WriteChord M (toClear m t).hostIn (toClear m t).root (toClear m t).legs (toClear m t).fringe d e₁ u w e₃ IO
        Oold base m := by
  have hd := cwDartsProgram_run (Program.identity chWInB) M d
    (m, (t, (chordCtx M d, ((e₁, u, w, e₃), (IO, (Oold, base)))))) rfl
  have hseg := cwSegProgram_run (Program.identity chWInB) M d
    (m, (t, (chordCtx M d, ((e₁, u, w, e₃), (IO, (Oold, base)))))) rfl
  simp only [Program.identity_run] at hseg
  have hσ : ∀ e, (cwRenProgram (Program.identity chWInB)).run (e, (m, (t, (chordCtx M d, ((e₁, u, w, e₃), (IO, (Oold,
      base))))))) = chordRename M (toClear m t).fringe base d e := by
    intro e
    simp only [Program.identity_run] at hd
    simp only [cwRenProgram, pairSwapProgram_run, segPairsOfProgram_run, natProgram_run, cwB_run, Program.identity_run, hd]
    rw [chordRename, LiveMap.chordDarts, chordLegPairs_eq]
  have hsegs := chordSeg_eq M (toClear m t).fringe base d
  unfold chordWriteProgram ReplayTable.tag3WriteChord
  rw [tag3WriteChordSegProgram_run]
  congr 1
  case e_legsX =>
    simp only [cwLegsProgram, mapWithProgram_run, renAtProgram_run, liftRenP_run, entProgram_run, hσ]
    simp only [ddLegsProgram_run, tabAtProgram_run, cwT_run, dcV_run, cwProgram, Program.comp_run, projectFirst_run, cwC_run,
      Program.identity_run, chordCtx, dartCtx, toClear_legs]
  case e_legsY =>
    simp only [cwLegsProgram, mapWithProgram_run, renAtProgram_run, liftRenP_run, entProgram_run, hσ]
    simp only [ddLegsProgram_run, tabAtProgram_run, cwT_run, dcV_run, cwQ, Program.comp_run, projectFirst_run,
      projectSecond_run, cwC_run, Program.identity_run, chordCtx, dartCtx, toClear_legs]
  case e_n =>
    simp only [NamesP.run, cwNamesProgram, ddRootProgram_run, ddHostInProgram_run, tabAtProgram_run, cwT_run, dcI_run, dcN_run, cwProgram, cwQ,
      cwFP, cwFQ, Program.comp_run, projectFirst_run, projectSecond_run, cwC_run, Program.identity_run, legNameProgram_run,
      hostNameProgram_run, chordFreshProgram_run, natProgram_run, cwB_run, cwE₁_run, cwU_run, cwW_run, cwE₃_run, addP_run, chordCtx,
      dartCtx, chordNamesOf, toClear_root, toClear_hostIn]
  case e_aW =>
    simp only [addressProgram_run, cwM_run, cwE₃_run, Program.identity_run]
  case e_rest =>
    simp only [dropP_run, natProgram_run]
    rw [hseg, hsegs]
    rfl
  case e_m =>
    simp only [cwPreparedProgram, Program.fanout_run, appP_run, wordsP_run, constant_run, mapWithProgram_run, ribsProgram_run,
      nodesP_run, Program.comp_run, renAtProgram_run, liftRenP_run, hσ, entProgram_run, projectFirst_run, projectSecond_run,
      renPortProgram_run, cwM_run, Program.identity_run]
    rfl

end Run

end SymPlGH.Record.Direct.CoreProg
