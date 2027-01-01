module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms5

/-!
# The pieces across a ribbon as a program

Lemma 14.23 (the interval calculation from numbers). The pieces across the ribbon of a port are computed
from the table of the vertices (`ribbonP`, `ribbonProgram_run`): the runs of the port and, at the vertex of the other end of
the ribbon, the runs of its partners read backwards at the states of kind `false`; the read intervals; the pairing,
normalized, with the read intervals removed and cut at the first numbers of the blocks of the owners; and at every piece
the code from the end bits of its first end and of the image and the prefix ratio of the port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB MSB tableB ifProgram ifProgram_run optCase optCase_run CPB cPsB mkCP
  mkCP_run cutAllIvProgram cutAllIvProgram_run refineAllProgram refineAllProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run sumNP sumNP_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run leP leP_run notP notP_run)
open SymPlGH.Record.Direct.JoinProg (runB PieceB runSt runSt_run runLen runLen_run normalizeProgram
  normalizeProgram_run pairRunsProgram pairRunsProgram_run)

section Bits

variable {I : Type} {eI : BitEncoding I}

/-- **The end bit at a coordinate from the data of a vertex as a program** (`bitT`). -/
def bitTP (t : Program I (Bool × ℕ × ℕ) eI (prodBitEncoding BB (prodBitEncoding NB NB))) (y : Program I ℕ eI NB) :
    Program I Bool eI BB :=
  ifProgram (fstK t) (leP (fstK (sndK t)) (subP y (sndK (sndK t)))) (constant eI BB true)

/-- Running the program `bitTP t y` on `i` returns `bitT (t.run i) (y.run i)`. -/
@[simp] theorem bitTP_run (t : Program I (Bool × ℕ × ℕ) eI (prodBitEncoding BB (prodBitEncoding NB NB)))
    (y : Program I ℕ eI NB) (i : I) : (bitTP t y).run i = bitT (t.run i) (y.run i) := by
  simp only [bitTP, ifProgram_run, leP_run, subP_run, fstK_run, sndK_run, constant_run, bitT]

end Bits

/-- Running the run slicing program returns the slice of the runs. -/
@[simp] theorem sliceRunsProgram_run' (iv : ℕ × ℕ) (rs : List Run) : sliceRunsProgram.run (iv, rs) = sliceRuns iv.1 iv.2 rs := by
  obtain ⟨s, l⟩ := iv
  exact sliceRunsProgram_run s l rs

/-- The input of the pieces across the ribbon of a port: the port with its index, the vertex with its number, and the
data with the table of the vertices. -/
abbrev RIn := (ℕ × (ℕ × Bool)) × ((ℕ × MacroVertex) × SC)
/-- The encoding of the input of the pieces across a ribbon. -/
abbrev rInB : BitEncoding RIn := prodBitEncoding (prodBitEncoding NB PB) (prodBitEncoding (prodBitEncoding NB
  macroVertexBits) SCB)

/-- **The pieces across the ribbon of a port as a program**. -/
def ribbonP : Program RIn (List (CPiece CutCode)) rInB (cPsB cutCodeBits) :=
  let e : Program RIn RIn rInB rInB := Program.identity _
  let k : Program RIn ℕ rInB NB := fstK (fstK e)
  let q : Program RIn (ℕ × Bool) rInB PB := sndK (fstK e)
  let v : Program RIn ℕ rInB NB := fstK (fstK (sndK e))
  let recs : Program RIn (List VRec) rInB (listBitEncoding vRecB) := fstK (sndK (sndK e))
  let sizes : Program RIn (List ℕ) rInB (listBitEncoding NB) := fstK (fstK (sndK (sndK (sndK e))))
  let x : Program RIn CSIn rInB cSInB := sndK (sndK (sndK (sndK e)))
  let N : Program RIn ℕ rInB NB := sumNP sizes
  let recV : Program RIn VRec rInB vRecB := getDP v recs dVRec
  let pr : Program RIn (List Run) rInB runsB := getDP k (fstK (sndK recV)) []
  let qbar : Program RIn (ℕ × Bool) rInB PB := (fstK q).fanout (notP (sndK q))
  let pv : Program RIn (Option (ℕ × ℕ)) rInB (optionBitEncoding (prodBitEncoding NB NB)) := portVertexProgram (xVerts x) qbar
  let eU := prodBitEncoding (prodBitEncoding NB NB) rInB
  let uk : Program (_ × RIn) (ℕ × ℕ) eU (prodBitEncoding NB NB) := entProgram _
  let partner : Program RIn (List Run) rInB runsB :=
    optCase pv (0, 0) (shiftRunsProgram (inProgram N) (revRunsProgram (getDP (sndK uk) (fstK (sndK (getDP (fstK uk) (inProgram recs) dVRec)))
      []))) (constant _ runsB [])
  let u : Program RIn ℕ rInB NB := optCase pv (0, 0) (fstK uk) (natProgram 0)
  let rds : Program RIn (List (ℕ × ℕ)) rInB PLB := getDP k (getDP v (xRd x) []) []
  let readIvs : Program RIn (List (ℕ × ℕ)) rInB PLB :=
    flatMapWithProgram rds (mapWithProgram (sliceRunsProgram.comp ((entProgram (prodBitEncoding NB NB)).fanout (inProgram (eI := rInB) pr)))
      ((runSt (entProgram runB)).fanout (runLen (entProgram runB))))
  let pcs : Program RIn (List (CPiece Unit)) rInB (cPsB unitBitEncoding) :=
    mapWithProgram (normalizeProgram.comp (pairRunsProgram.comp (pr.fanout partner)))
      ((entProgram PieceB).fanout (constant _ unitBitEncoding ()))
  let bbl : Program RIn (List ℕ) rInB (listBitEncoding NB) :=
    flatMapWithProgram recs (sndK (sndK (sndK (sndK (entProgram vRecB)))))
  let ref : Program RIn (List (CPiece Unit)) rInB (cPsB unitBitEncoding) :=
    (refineAllProgram unitBitEncoding).comp (((cutAllIvProgram unitBitEncoding).comp (pcs.fanout readIvs)).fanout bbl)
  let eP := prodBitEncoding (CPB unitBitEncoding) rInB
  let pc : Program (CPiece Unit × RIn) Piece eP PieceB := (projectFirst PieceB unitBitEncoding).comp (entProgram _)
  let keys := xKeys (inProgram (eI := rInB) x)
  mapWithProgram ref (pc.fanout (actCodeProgram (beqBP (bitTP (fstK (inProgram recV)) (JoinProg.pFst pc))
      (bitTP (fstK (getDP (inProgram u) (inProgram recs) dVRec)) (subP (firstImgProgram pc) (inProgram N))))
    (mulAccProgram (invAccProgram (capPrefixCP keys (inProgram qbar))) (capPrefixCP keys (inProgram q)))))

/-- **The run of the program of the pieces across a ribbon**: the pieces across the ribbon of the port from numbers. -/
theorem ribbonProgram_run {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    (TP : TablePieces listOne tsrc) (x : CSIn) {v k : ℕ} (hv : v < x.1.1.2.2.length)
    (hk : k < (vertexAt x.1 v).2.length) (cl : List ℕ × List ℕ) :
    ribbonP.run ((k, portOf x.1 v k), ((v, vertexAt x.1 v),
        ((List.range x.1.1.2.2.length).map (vrecC rail x.1 TP x.2.1 x.2.2.1), ((sizesC rail x.1, cl), x)))) =
      ribbonC rail x.1 x.2.2.2.1 (rdOf x.2.2.2.2.2.2.2) v k := by
  set recs := (List.range x.1.1.2.2.length).map (vrecC rail x.1 TP x.2.1 x.2.2.1) with hrecs
  have hN : (sizesC rail x.1).sum = totalC rail x.1 := rfl
  have hrecV : recs.getD v dVRec = vrecC rail x.1 TP x.2.1 x.2.2.1 v := vrecs_getD hv
  have hpr : (recs.getD v dVRec).2.1.getD k [] = portRunsC rail x.1 v k := by rw [hrecV, vrecC_runs v k hk]
  have hpv : (portVertexProgram (xVerts (sndK (sndK (sndK (sndK (Program.identity rInB))))))
      ((fstK (sndK (fstK (Program.identity rInB)))).fanout (notP (sndK (sndK (fstK (Program.identity rInB))))))).run
      ((k, portOf x.1 v k), ((v, vertexAt x.1 v), (recs, ((sizesC rail x.1, cl), x)))) =
      portVertex x.1 ((portOf x.1 v k).1, !(portOf x.1 v k).2) := by
    rw [portVertexProgram_run _ _ x.1 _ rfl]
    rfl
  -- the vertex at the other end
  have hbb : recs.flatMap (fun a => a.2.2.2.2) = blockBoundsC rail x.1 := by
    rw [hrecs]
    exact vrecs_blockBounds
  unfold ribbonP ribbonC ribbonPortPiecesC readIvsC partnerRunsC rdOf
  simp only [mapWithProgram_run, Program.comp_run, Program.fanout_run, Program.identity_run, fstK_run, sndK_run,
    getDP_run, sumNP_run, hpv, optCase_run, refineAllProgram_run, cutAllIvProgram_run, normalizeProgram_run,
    pairRunsProgram_run, flatMapWithProgram_run, entProgram_run, inProgram_run, constant_run, runSt_run, runLen_run,
    shiftRunsProgram_run, revRunsProgram_run, hN, hpr, hbb, sliceRunsProgram_run', xRd_run]
  cases hq : portVertex x.1 ((portOf x.1 v k).1, !(portOf x.1 v k).2) with
  | none =>
      refine List.map_congr_left fun q _ => ?_
      simp only [projectFirst_run, actCodeProgram_run, beqBP_run, bitTP_run, fstK_run, inProgram_run, getDP_run, optCase_run,
        hpv, hq, Program.comp_run, Program.fanout_run, Program.identity_run, sndK_run, entProgram_run, natProgram_run, subP_run,
        sumNP_run, firstImgProgram_run, mulAccProgram_run, invAccProgram_run, capPrefixCP_run, xKeys_run, notP_run, JoinProg.pFst_run,
        hN, hrecV, Option.getD_none]
      rw [vrecs_getD (show 0 < x.1.1.2.2.length by omega), vrecC_bit, vrecC_bit]
      rfl
  | some uk =>
      obtain ⟨u, k'⟩ := uk
      obtain ⟨h1, h2, -⟩ := portVertex_spec hq
      dsimp only
      rw [vrecs_getD h1, vrecC_runs u k' h2]
      refine List.map_congr_left fun q _ => ?_
      simp only [projectFirst_run, actCodeProgram_run, beqBP_run, bitTP_run, fstK_run, inProgram_run, getDP_run, optCase_run,
        hpv, hq, Program.comp_run, Program.fanout_run, Program.identity_run, sndK_run, entProgram_run, subP_run,
        sumNP_run, firstImgProgram_run, mulAccProgram_run, invAccProgram_run, capPrefixCP_run, xKeys_run, notP_run, JoinProg.pFst_run,
        hN, hrecV, Option.getD_some]
      rw [vrecs_getD h1, vrecC_bit, vrecC_bit]
      rfl

end SymPlGH.Record.Direct.CutGraph
