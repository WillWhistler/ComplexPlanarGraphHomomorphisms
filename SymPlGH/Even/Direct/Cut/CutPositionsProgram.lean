module

public import SymPlGH.Even.Direct.Cut.CutReadsP4
public import SymPlGH.Even.Direct.FnValueFold
public import SymPlGH.Even.Direct.Cut.CutBuildProgram

/-!
# The positions with sharing as one program

See Section 12. From the data of the band system
of the cut graph, the table of word nodes, the keys of the inputs and the tracked carried positions (`ReadsIn`), one
program computes the reads of the cut graph (`cutReadsProgram`, `cutReadsProgram_run`): the band system, operation 2 by run steps
on it with its value word read back as a word program (`wProgOfDecoProgram`), the segments at the keys and at the inputs and
the carried members read at coordinates. Followed by the build of the shared positions it is the program of the
positions with sharing (`positionsP`): its output holds the compact form of the instrumented elimination
(`positionsP_shared`), and its encoded size, which counts every shared instruction once, is polynomial in the encoded
data (`positionsP_size`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB ifProgram ifProgram_run WInfo winfo windowsOf WIB wIsB windowsProgram
  windowsProgram_run valueWordFProgram valueWordFProgram_run vStB fPB sysBE)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run)
open SymPlGH.Record.Direct.JoinProg (PieceB)

/-! ## A word program from its decorated program -/

section WProg

/-- The code of a decorated node (the same bits). -/
def decoCodeP : Program DecoNode (ℕ × ℕ × ℕ × ℕ × Bool) decoNodeBits decoCodeBits :=
  Program.ofEncodedWord decoCodeBits (encodeAsBits decoNodeBits) decoNodeCode fun _ => rfl

/-- Running the program `decoCodeP` on `d` returns `decoNodeCode d`. -/
@[simp] theorem decoCodeP_run (d : DecoNode) : decoCodeP.run d = decoNodeCode d := rfl

/-- The code of a decorated node with its letter normalized to the identifier. -/
def normCodeProgram : Program DecoNode (ℕ × ℕ × ℕ × ℕ × Bool) decoNodeBits decoCodeBits :=
  ifProgram (isNatProgram (fstK decoCodeP) 1)
    ((natProgram 1).fanout ((natProgram 0).fanout ((fstK (sndK (sndK decoCodeP))).fanout ((natProgram 0).fanout
      (constant _ BB false))))) decoCodeP

/-- Running the program `normCodeProgram` on `d` returns `decoNodeCode (WNode.ofDeco d).toDeco`. -/
theorem normCodeProgram_run (d : DecoNode) : normCodeProgram.run d = decoNodeCode (WNode.ofDeco d).toDeco := by
  rcases d with _ | ⟨⟨a, o⟩, ⟨c, k⟩⟩ | ⟨l, r⟩ | i | ⟨h, i⟩ <;>
    simp [normCodeProgram, ifProgram_run, isNatProgram_run, fstK_run, sndK_run, natProgram_run, Program.fanout_run, constant_run,
      decoNodeCode, WNode.ofDeco, WNode.toDeco]

/-- **A decorated node read as a word node**, its letter normalized to the identifier (`WNode.ofDeco`). -/
def wNodeOfDecoProgram : Program DecoNode WNode decoNodeBits wNodeBits :=
  Program.ofEncodedWord wNodeBits ((encodeAsBits decoCodeBits).comp normCodeProgram) WNode.ofDeco fun d => by
    rw [Program.comp_run, encodeAsBits_run, normCodeProgram_run, wNodeBits_encode]
    rfl

/-- Running the program `wNodeOfDecoProgram` on `d` returns `WNode.ofDeco d`. -/
@[simp] theorem wNodeOfDecoProgram_run (d : DecoNode) : wNodeOfDecoProgram.run d = WNode.ofDeco d := rfl

/-- **A decorated program read as a word program.** -/
def wProgOfDecoProgram : Program DecoProgram WProg decoProgramBits wProgBits := mapFramedList wNodeOfDecoProgram

/-- Running the program `wProgOfDecoProgram` on `dp` returns `dp.map WNode.ofDeco`. -/
theorem wProgOfDecoProgram_run (dp : DecoProgram) : wProgOfDecoProgram.run dp = dp.map WNode.ofDeco := by
  simp only [wProgOfDecoProgram, mapFramedList_run]
  rfl

/-- **The word program of a decorated word program read back.** -/
theorem wProgOfDecoProgram_toDeco (wp : WProg) : wProgOfDecoProgram.run (WProg.toDeco wp) = wp := by
  rw [wProgOfDecoProgram_run, WProg.toDeco, List.map_map]
  conv_rhs => rw [← List.map_id wp]
  exact List.map_congr_left fun w _ => WNode.ofDeco_toDeco w

end WProg

/-! ## The reads of the cut graph -/

/-- **The data of the reads**: the data of the band system, the table of word nodes, the table of the input words of
the coupons, the keys of the inputs and the tracked carried positions. -/
abbrev ReadsIn := CSIn × (List (ℕ × ℕ) × (List (ℕ × ℕ) × (List ℕ × List (MemberRead × (ℕ × ℕ × Bool) × ℕ))))
/-- The encoding of the data of the reads. -/
abbrev readsInB : BitEncoding ReadsIn :=
  prodBitEncoding cSInB (prodBitEncoding PLB (prodBitEncoding PLB
    (prodBitEncoding (listBitEncoding NB) (listBitEncoding carriedBits))))

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The reads of a tuple of their fields (the same bits). -/
def ofTupleProgram : Program (CutReadsTuple R) (CutReads R) (cutReadsTupleBits R) (cutReadsBits R) :=
  Program.ofEncodedWord (cutReadsBits R) (encodeAsBits (cutReadsTupleBits R)) CutReads.ofTuple fun _ => rfl

/-- Running the program `ofTupleProgram` on `t` returns `CutReads.ofTuple t`. -/
@[simp] theorem ofTupleProgram_run (t : CutReadsTuple R) : (ofTupleProgram (R := R)).run t = CutReads.ofTuple t := rfl

variable (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)
  (piecesP : Program (ℕ × (ℕ × ℕ)) (List Piece) (prodBitEncoding NB (prodBitEncoding NB NB)) (listBitEncoding PieceB))
  (listOneP ntOneP : Program ℕ Bool NB BB) (kdP : Program ℕ ℕ NB NB) (tl : ℕ)
  (xt : List ((ℕ × (Word × Word)) × List (ReadSeg R))) (bw K : ℕ)

/-- The context of the reads computed from the data. -/
def rcxProgram : Program ReadsIn RCx readsInB rCxB :=
  let d : Program ReadsIn ReadsIn readsInB readsInB := Program.identity _
  let x : Program ReadsIn CSIn readsInB cSInB := fstK d
  ((vrecsProgram railP piecesP listOneP).comp ((sizesProgram railP).comp x)).fanout
    ((fstK (sndK d)).fanout ((fstK (sndK (sndK d))).fanout ((windowsProgram bw).comp (xWs x))))

/-- The value word of operation 2 on the band system computed from the data. -/
def valueP : Program ReadsIn (ValStD CutCode) readsInB (vStB cutCodeBits) :=
  (valueWordFProgram cutCodeBits).comp ((cutSysProgram railP piecesP listOneP).comp (fstK (Program.identity readsInB)))

/-- **The reads of the cut graph as a program**, from the data of the reads (`cutReadsOf`). -/
def cutReadsProgram : Program ReadsIn (CutReads R) readsInB (cutReadsBits R) :=
  let d : Program ReadsIn ReadsIn readsInB readsInB := Program.identity _
  let z := rcxProgram railP piecesP listOneP bw
  let vw := valueP railP piecesP listOneP
  let sb : Program ReadsIn SB readsInB sBB := (sizesProgram railP).comp (fstK d)
  ofTupleProgram.comp ((sndK (sndK vw)).fanout ((wProgOfDecoProgram.comp (fstK vw)).fanout ((fstK (sndK vw)).fanout
    ((keysProgram railP ntOneP kdP tl xt bw K z).fanout ((inputsProgram railP ntOneP tl (fstK (sndK (sndK (sndK d)))) z).fanout
      (carriedP railP sb (sndK (sndK (sndK (sndK d))))))))))

/-- Running the cut reads program returns the cut reads assembled from their parts. -/
theorem cutReadsProgram_run_eq (d : ReadsIn) :
    (cutReadsProgram railP piecesP listOneP ntOneP kdP tl xt bw K).run d =
      CutReads.ofTuple (((valueP railP piecesP listOneP).run d).2.2,
        wProgOfDecoProgram.run ((valueP railP piecesP listOneP).run d).1, ((valueP railP piecesP listOneP).run d).2.1,
        (keysProgram railP ntOneP kdP tl xt bw K (rcxProgram railP piecesP listOneP bw)).run d,
        (inputsProgram railP ntOneP tl (fstK (sndK (sndK (sndK (Program.identity readsInB)))))
          (rcxProgram railP piecesP listOneP bw)).run d,
        (carriedP railP ((sizesProgram railP).comp (fstK (Program.identity readsInB)))
          (sndK (sndK (sndK (sndK (Program.identity readsInB)))))).run d) := by
  simp only [cutReadsProgram, Program.comp_run, Program.fanout_run, ofTupleProgram_run, fstK_run, sndK_run]

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (hrail : ∀ a, railP.run (dualLetter a) = railP.run a) (hP : ∀ l n m, piecesP.run (l, (n, m)) = TP.pieces l n m)
  (hL : ∀ l, listOneP.run l = listOne l)

include hrail hP hL in
/-- Running the read context program returns the vertex records, sizes and windows of the state. -/
theorem rcxProgram_run (d : ReadsIn) :
    (rcxProgram railP piecesP listOneP bw).run d =
      (((List.range d.1.1.1.2.2.length).map (vrecC railP.run d.1.1 TP d.1.2.1 d.1.2.2.1),
        ((sizesC railP.run d.1.1, (cntsS railP.run d.1.1, lensS d.1.1)), d.1)),
        (d.2.1, (d.2.2.1, windowsOf bw d.1.1.1.1))) := by
  simp only [rcxProgram, Program.fanout_run, Program.comp_run, fstK_run, sndK_run, Program.identity_run, sizesProgram_run,
    vrecsProgram_run railP piecesP listOneP TP hrail hP hL, windowsProgram_run, xWs_run]

include hrail hP hL in
/-- **The program of the reads computes the reads of the cut graph**, from a starts list and read lists, when the data
agree with the state: those of the band system, the band system well formed, the labels of list `1` and the kinds of
the core labels read by `ntOneP` and `kdP`, the agreement of the data of the segments with every owner recipe (with the
finite table of the segments of the tables at the bounded words of its coupons), the keys of the inputs, the tracked
carried positions with their ends ends of the state, all of them off the rails. -/
theorem cutReadsProgram_run {K' : Type} [Field K'] [StarRing K'] {X : CompressedExpansion R.signature}
    {NT : NodeTables R.signature} {T : ReplayTable K'} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a}
    {coreOf : ℕ → Option CoreKind} (x : CSIn) (wct iwt : List (ℕ × ℕ)) (ins : List ℕ)
    (cl : List (MemberRead × (ℕ × ℕ × Bool) × ℕ))
    (hF : PortFacts listOne tsrc x.1) (hRl : RailFacts listOne tsrc railP.run x.1) (hpr : PortsOff railP.run x.1)
    (hrd : ReadsList NT Dd x.1 (rdOf x.2.2.2.2.2.2.2))
    (hss : StartsList NT Dd railP.run listOne tsrc x.1 x.2.2.2.2.2.1)
    (hsls : x.2.2.2.2.2.2.1 = x.2.2.2.2.2.1.map fun s => ((endLetter Dd x.1 s).1, (endLetter Dd x.1 s).2.1))
    (hleaf : ∀ v < x.1.1.2.2.length, ∀ r, (vertexAt x.1 v).1 = .inr r → ∀ e ∈ leavesOf r, leafL x.2.1 e =
      (nVC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e, rtC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e))
    (hvoff : x.2.2.1 = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.2)
    (hkeys : x.2.2.2.1 = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.1)
    (hcs : x.2.2.2.2.1 = circleCuts listOne tsrc railP.run x.1)
    (hWF : (cutSystemOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP x.2.2.2.2.2.1
      (rdOf x.2.2.2.2.2.2.2)).WF)
    (hNT : ∀ l, ntOneP.run l = NT.listOne l) (hkd : ∀ l, kdP.run l = coreKindCode (coreOf l))
    (hfacts : ∀ v r, (vertexAt x.1 v).1 = .inr r → KeySegFacts X NT Dd hpos tl coreOf x.1 xt bw K wct iwt r)
    (hins : ins = (inputsOf X NT T Dd hpos tl coreOf railP.run x.1).map Prod.fst)
    (hcl : cl = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1)
    (hoff : ∀ c ∈ (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1,
      carriedOffAt railP.run (Dd.prog x.1) c.2 = true)
    (hcends : ∀ c ∈ (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1,
      ∀ e ∈ c.1.ends, e ∈ endsOf railP.run x.1) :
    (cutReadsProgram railP piecesP listOneP ntOneP kdP tl xt bw K).run (x, (wct, (iwt, (ins, cl)))) =
      cutReadsOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP x.2.2.2.2.2.1 (rdOf x.2.2.2.2.2.2.2) := by
  have hseg : ∀ v < x.1.1.2.2.length, ∀ r, (vertexAt x.1 v).1 = .inr r →
      ∀ a ∈ r.addresses, (Dd.segsAt x.1 (Dd.raOf x.1 a)).length = (x.1.1.1.word a).length :=
    fun v _ r hr a ha => (hfacts v r hr).seg a ha
  have hsys := cutSysProgram_run_cutSystemOf railP piecesP listOneP TP hrail hP hL x hF hRl hpr hseg hrd hss hsls hleaf
    hvoff hkeys hcs
  have hz := rcxProgram_run railP piecesP listOneP bw TP hrail hP hL (x, (wct, (iwt, (ins, cl))))
  have hvw : (valueP railP piecesP listOneP).run (x, (wct, (iwt, (ins, cl)))) =
      (WProg.toDeco (valueWordF (cutSystemOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP
        x.2.2.2.2.2.1 (rdOf x.2.2.2.2.2.2.2))).1,
        (valueWordF (cutSystemOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP
          x.2.2.2.2.2.1 (rdOf x.2.2.2.2.2.2.2))).2.1,
        (valueWordF (cutSystemOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP
          x.2.2.2.2.2.1 (rdOf x.2.2.2.2.2.2.2))).2.2) := by
    simp only [valueP, Program.comp_run, fstK_run, Program.identity_run, hsys]
    exact valueWordFProgram_run cutCodeBits hWF
  have hkeysP := keysProgram_run railP ntOneP kdP tl xt bw K (rcxProgram railP piecesP listOneP bw) (x, (wct, (iwt, (ins, cl)))) x
    (cntsS railP.run x.1, lensS x.1) wct iwt hz
  have hinsP := inputsProgram_run (R := R) railP ntOneP tl bw (rcxProgram railP piecesP listOneP bw) (x, (wct, (iwt, (ins, cl)))) x
    (cntsS railP.run x.1, lensS x.1) wct iwt
    (fstK (sndK (sndK (sndK (Program.identity readsInB))))) _ hz
  have hcarP := carriedProgram_run railP ((sizesProgram railP).comp (fstK (Program.identity readsInB)))
    (sndK (sndK (sndK (sndK (Program.identity readsInB))))) (x, (wct, (iwt, (ins, cl)))) x (by
      simp only [Program.comp_run, fstK_run, Program.identity_run, sizesProgram_run])
  rw [cutReadsProgram_run_eq, hvw, hkeysP, hinsP, hcarP, wProgOfDecoProgram_toDeco]
  have hnd := hF.addrs
  simp only [CutReads.ofTuple, cutReadsOf, CutReads.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · -- the keys
    rw [hkeys]
    refine List.map_congr_left fun t _ => ?_
    rw [originSegs_eqC hrail hnd hpr hNT hkd hfacts t.2]
  · -- the inputs
    simp only [fstK_run, sndK_run, Program.identity_run]
    rw [hins, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    have hfun : inputSegOfC railP.run x.1 ntOneP.run tl wct iwt =
        inputSegOf NT Dd tl railP.run x.1 := funext fun o =>
      (inputSegOf_eqC hrail hpr hNT hfacts o).symm
    simp only [Function.comp_apply, hfun, ← hkeys]
  · -- the carried positions
    simp only [sndK_run, Program.identity_run]
    rw [hcl, List.filter_eq_self.mpr fun c hc => hoff c hc]
    refine List.map_congr_left fun c hc => ?_
    rw [memberAtOf_eqC hrail hpr c.1 (hcends c hc)]

/-! ## The positions with sharing -/

/-- **The positions with sharing as one program**: the reads of the cut graph, then the build of the shared
positions. -/
def positionsP : Program ReadsIn (SharedPositions R) readsInB (sharedPositionsBits R) :=
  (cutBuildProgram R).comp (cutReadsProgram railP piecesP listOneP ntOneP kdP tl xt bw K)

include hrail hP hL in
/-- **The program of the positions with sharing computes the shared positions of the reads of the cut graph.** -/
theorem positionsP_run {K' : Type} [Field K'] [StarRing K'] {X : CompressedExpansion R.signature}
    {NT : NodeTables R.signature} {T : ReplayTable K'} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a}
    {coreOf : ℕ → Option CoreKind} (x : CSIn) (wct iwt : List (ℕ × ℕ)) (ins : List ℕ)
    (cl : List (MemberRead × (ℕ × ℕ × Bool) × ℕ))
    (hF : PortFacts listOne tsrc x.1) (hRl : RailFacts listOne tsrc railP.run x.1) (hpr : PortsOff railP.run x.1)
    (hrd : ReadsList NT Dd x.1 (rdOf x.2.2.2.2.2.2.2))
    (hss : StartsList NT Dd railP.run listOne tsrc x.1 x.2.2.2.2.2.1)
    (hsls : x.2.2.2.2.2.2.1 = x.2.2.2.2.2.1.map fun s => ((endLetter Dd x.1 s).1, (endLetter Dd x.1 s).2.1))
    (hleaf : ∀ v < x.1.1.2.2.length, ∀ r, (vertexAt x.1 v).1 = .inr r → ∀ e ∈ leavesOf r, leafL x.2.1 e =
      (nVC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e, rtC NT (Dd.words x.1) (Dd.raOf x.1) (Dd.cutsAt x.1) e))
    (hvoff : x.2.2.1 = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.2)
    (hkeys : x.2.2.2.1 = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.1)
    (hcs : x.2.2.2.2.1 = circleCuts listOne tsrc railP.run x.1)
    (hWF : (cutSystemOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP x.2.2.2.2.2.1
      (rdOf x.2.2.2.2.2.2.2)).WF)
    (hNT : ∀ l, ntOneP.run l = NT.listOne l) (hkd : ∀ l, kdP.run l = coreKindCode (coreOf l))
    (hfacts : ∀ v r, (vertexAt x.1 v).1 = .inr r → KeySegFacts X NT Dd hpos tl coreOf x.1 xt bw K wct iwt r)
    (hins : ins = (inputsOf X NT T Dd hpos tl coreOf railP.run x.1).map Prod.fst)
    (hcl : cl = (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1)
    (hoff : ∀ c ∈ (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1,
      carriedOffAt railP.run (Dd.prog x.1) c.2 = true)
    (hcends : ∀ c ∈ (finalKt X NT T Dd hpos tl coreOf railP.run x.1).2.2.2.1,
      ∀ e ∈ c.1.ends, e ∈ endsOf railP.run x.1) :
    (positionsP railP piecesP listOneP ntOneP kdP tl xt bw K).run (x, (wct, (iwt, (ins, cl)))) =
      (cutReadsOf X NT T Dd hpos tl coreOf railP.run listOne tsrc x.1 TP x.2.2.2.2.2.1
        (rdOf x.2.2.2.2.2.2.2)).build := by
  rw [positionsP, Program.comp_run, cutBuildProgram_run, cutReadsProgram_run railP piecesP listOneP ntOneP kdP tl xt bw K TP
    hrail hP hL x wct iwt ins cl hF hRl hpr hrd hss hsls hleaf hvoff hkeys hcs hWF hNT hkd hfacts hins hcl hoff
    hcends]

end Reads

end SymPlGH.Record.Direct.CutGraph
