module

public import SymPlGH.Even.Direct.CodedPiecePrograms
public import SymPlGH.Even.Direct.EndBandsProgram
public import SymPlGH.Even.Direct.FnReduceProgram

/-!
# Band systems from coded pieces as programs

See Lemma 14.34. The gaps of coded pieces in
a range, sent by a shift with a code (`gapPiecesOnProgram`, `withGapsOnProgram`), and the band system of coded pieces
(`ofCodedProgram`: the bands with both lines sorted by start, `System.ofIntervals`) are structured programs, each with its run
the operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)
open SymPlGH.Record.Direct.CoreProg (enumProgram enumProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run)
open SymPlGH.Record.Direct.JoinProg (PieceB ivB gapsFromProgram gapsFromProgram_run map_fst_mapIdx_pair
  sortKeyProgram sortKeyProgram_run)

section Systems

variable {B : Type} (eB : BitEncoding B)

/-! ## Gaps -/

/-- The shift of a coordinate: up or down by `N`. -/
def shiftBy (N : ℕ) (up : Bool) (y : ℕ) : ℕ := if up then y + N else y - N

/-- The domain of a coded piece, as a program. -/
def cdomProgram : Program (CPiece B) (ℕ × ℕ) (CPB eB) (prodBitEncoding NB NB) :=
  (cpD (Program.identity (CPB eB))).fanout (cpL (Program.identity (CPB eB)))

/-- Running the program `cdomProgram eB` on `q` returns `cdom q`. -/
@[simp] theorem cdomProgram_run (q : CPiece B) : (cdomProgram eB).run q = cdom q := rfl

/-- The encoding of the input of the gaps: the range, the shift, the pieces and the code. -/
abbrev gapInB : BitEncoding ((ℕ × ℕ) × ((ℕ × Bool) × (List (CPiece B) × B))) :=
  prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding (prodBitEncoding NB BB)
    (prodBitEncoding (cPsB eB) eB))

/-- A gap as a coded piece, input `(g, input)`. -/
def gapPieceProgram : Program ((ℕ × ℕ) × ((ℕ × ℕ) × ((ℕ × Bool) × (List (CPiece B) × B)))) (CPiece B)
    (prodBitEncoding (prodBitEncoding NB NB) (gapInB eB)) (CPB eB) :=
  let J := prodBitEncoding (prodBitEncoding NB NB) (gapInB eB)
  let g1 : Program _ ℕ J NB := (projectFirst NB NB).comp (projectFirst _ _)
  let g2 : Program _ ℕ J NB := (projectSecond NB NB).comp (projectFirst _ _)
  let sh : Program _ (ℕ × Bool) J (prodBitEncoding NB BB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let N : Program _ ℕ J NB := (projectFirst NB BB).comp sh
  let up : Program _ Bool J BB := (projectSecond NB BB).comp sh
  let c : Program _ B J eB :=
    (projectSecond _ eB).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
  mkCP g1 (ifProgram up (add.comp (g1.fanout N)) (subtract.comp (g1.fanout N))) g2 (constant J BB false) c

/-- Running the program `gapPieceProgram eB` on `(g, x)` returns `((g.1, shiftBy x.2.1.1 x.2.1.2 g.1, g.2,
false), x.2.2.2)`. -/
theorem gapPieceProgram_run (g : ℕ × ℕ) (x : (ℕ × ℕ) × ((ℕ × Bool) × (List (CPiece B) × B))) :
    (gapPieceProgram eB).run (g, x) = ((g.1, shiftBy x.2.1.1 x.2.1.2 g.1, g.2, false), x.2.2.2) := by
  simp only [gapPieceProgram, mkCP_run, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, add_run, subtract_run, constant_run, shiftBy]

/-- **The gaps of coded pieces in a range as coded pieces** (`gapPiecesOn`), input `((lo, hi), ((N, up), (pieces,
code)))`, the gaps sent by the shift. -/
def gapPiecesOnProgram : Program ((ℕ × ℕ) × ((ℕ × Bool) × (List (CPiece B) × B))) (List (CPiece B)) (gapInB eB) (cPsB eB) :=
  let I := gapInB eB
  let lo : Program _ ℕ I NB := (projectFirst NB NB).comp (projectFirst _ _)
  let hi : Program _ ℕ I NB := (projectSecond NB NB).comp (projectFirst _ _)
  let ps : Program _ (List (CPiece B)) I (cPsB eB) :=
    (projectFirst _ eB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let doms : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) := (mapFramedList (cdomProgram eB)).comp ps
  let sorted : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) :=
    (sortKeyProgram ((projectFirst NB NB).comp (projectFirst ivB unitBitEncoding))).comp
      (doms.fanout (constant I unitBitEncoding ()))
  let gaps : Program _ (List (ℕ × ℕ)) I (listBitEncoding ivB) := gapsFromProgram.comp (hi.fanout (lo.fanout sorted))
  mapWithProgram gaps (gapPieceProgram eB)

/-- Running the program `gapPiecesOnProgram eB` on `((lo, hi), ((N, up), (ps, c)))` returns `gapPiecesOn
lo hi (shiftBy N up) c ps`. -/
theorem gapPiecesOnProgram_run (lo hi N : ℕ) (up : Bool) (ps : List (CPiece B)) (c : B) :
    (gapPiecesOnProgram eB).run ((lo, hi), ((N, up), (ps, c))) = gapPiecesOn lo hi (shiftBy N up) c ps := by
  simp only [gapPiecesOnProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, mapFramedList_run, sortKeyProgram_run, gapsFromProgram_run, gapPieceProgram_run, gapPiecesOn]
  rfl

/-- **Coded pieces of a range completed by the gaps** (`withGapsOn`). -/
def withGapsOnProgram : Program ((ℕ × ℕ) × ((ℕ × Bool) × (List (CPiece B) × B))) (List (CPiece B)) (gapInB eB) (cPsB eB) :=
  appCP ((projectFirst _ eB).comp ((projectSecond _ _).comp (projectSecond _ _))) (gapPiecesOnProgram eB)

/-- Running the program `withGapsOnProgram eB` on `((lo, hi), ((N, up), (ps, c)))` returns `withGapsOn lo
hi (shiftBy N up) c ps`. -/
theorem withGapsOnProgram_run (lo hi N : ℕ) (up : Bool) (ps : List (CPiece B)) (c : B) :
    (withGapsOnProgram eB).run ((lo, hi), ((N, up), (ps, c))) = withGapsOn lo hi (shiftBy N up) c ps := by
  simp only [withGapsOnProgram, appCP_run, Program.comp_run, projectFirst_run, projectSecond_run, gapPiecesOnProgram_run,
    withGapsOn]

/-! ## Systems -/

/-- The encoding of a band given by its intervals and a code. -/
abbrev iBandBE : BitEncoding (IBand B) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB
  (prodBitEncoding BB eB)))

/-- The band of a coded piece, as a program. -/
def cpBandProgram : Program (CPiece B) (IBand B) (CPB eB) (iBandBE eB) :=
  let q := Program.identity (CPB eB)
  (cpD q).fanout ((cpI q).fanout ((cpL q).fanout ((cpR q).fanout (cpC q))))

/-- Running the program `cpBandProgram eB` on `q` returns `cpBand q`. -/
@[simp] theorem cpBandProgram_run (q : CPiece B) : (cpBandProgram eB).run q = cpBand q := rfl

/-- **The band system of interval bands as a program** (`System.ofIntervals`). -/
def ofIntervalsP : Program (List (IBand B)) (System B) (listBitEncoding (iBandBE eB)) (sysBE eB) :=
  let I := listBitEncoding (iBandBE eB)
  let L : Program _ (List (IBand B)) I I := Program.identity I
  let bands : Program _ (List (Band B)) I (listBitEncoding (bandBE eB)) :=
    mapWithProgram L ((projectSecond _ _).comp ((projectSecond NB _).comp (entProgram (iBandBE eB))))
  let idx : Program _ (List ℕ) I LNB := mapWithProgram (enumProgram L) ((projectFirst NB (iBandBE eB)).comp (entProgram _))
  let srcK : Program (ℕ × List (IBand B)) ℕ (prodBitEncoding NB I) NB :=
    getDP (projectFirst _ _) (mapWithProgram (projectSecond _ _) ((projectFirst NB _).comp (entProgram (iBandBE eB)))) 0
  let imgK : Program (ℕ × List (IBand B)) ℕ (prodBitEncoding NB I) NB :=
    getDP (projectFirst _ _)
      (mapWithProgram (projectSecond _ _) ((projectFirst NB _).comp ((projectSecond NB _).comp (entProgram (iBandBE eB))))) 0
  bands.fanout (((sortKeyProgram srcK).comp (idx.fanout L)).fanout ((sortKeyProgram imgK).comp (idx.fanout L)))

/-- Running the program `ofIntervalsP eB` on `L` returns `System.ofIntervals L`. -/
theorem ofIntervalsP_run (L : List (IBand B)) : (ofIntervalsP eB).run L = System.ofIntervals L := by
  simp only [ofIntervalsP, Program.fanout_run, Program.comp_run, mapWithProgram_run, entProgram_run, Program.identity_run,
    enumProgram_run, sortKeyProgram_run, getDP_run, projectFirst_run, projectSecond_run]
  unfold System.ofIntervals sortedBy
  simp only [Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · rw [map_fst_mapIdx_pair]
    congr 1
    funext i
    simp [srcKey, List.getD_eq_getElem?_getD, List.getElem?_map]
  · rw [map_fst_mapIdx_pair]
    congr 1
    funext i
    simp [imgKey, List.getD_eq_getElem?_getD, List.getElem?_map]

/-- **The band system of coded pieces as a program** (`ofCoded`). -/
def ofCodedProgram : Program (List (CPiece B)) (System B) (cPsB eB) (sysBE eB) :=
  (ofIntervalsP eB).comp (mapFramedList (cpBandProgram eB))

/-- Running the program `ofCodedProgram eB` on `ps` returns `ofCoded ps`. -/
theorem ofCodedProgram_run (ps : List (CPiece B)) : (ofCodedProgram eB).run ps = ofCoded ps := by
  simp only [ofCodedProgram, Program.comp_run, mapFramedList_run, ofIntervalsP_run, ofCoded]
  rfl

end Systems

end SymPlGH.Record.Direct.CompileProg
