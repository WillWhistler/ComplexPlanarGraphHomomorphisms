module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberProgram
public import SymPlGH.Evaluation.Odd.Record.ConvertProgramAt

/-!
# The entry of a member of the canonical family as a program, at a member

Lemma 15.24 (the routing of a cut member on the neutral words,
the change of coordinates to the record of the target word, the readout at its root).

The entry of a member is computed from its exponent list and the context of the target word: the word of pieces, its
class codes, the value of the root of the physical comb of the word and the vector tables of the physical combs with
one label each. The program computes the placement data of the member (`MemberProg.pdP`) and the records of the
neutral combs of the words along its routing, by a fold program of the neutral comb (`MemberProgAt.histsP`). It
computes the coordinates of the exponent product from its copies (`CChain.copiesP`) and carries them along the
exchanges (`CChain.transfersP`, on the events `MemberProg.memberEvs`). Their change of coordinates from the record of
the last routed word to the record of the physical root (`CChain.convertP`) is read at the physical root
(`CapRead.memberReadProgram`). The coordinates are zero when the class counts disagree (`MemberProgAt.memberP`,
`MemberProgAt.memberP_run`, with the function `MemberProgAt.memberF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace MemberProgAt

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg KeyProg CombProg CheckProgram

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding natBitEncoding
local notation "PL" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws) {d : ℕ}
  (foldN : Program (List (ℕ × ℕ)) (List (CVal L)) (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))
    (listBitEncoding (CVB L)))

local notation "KB" => Presentation.bitEncoding (recPres L)
local notation "KL" => listBitEncoding (Presentation.bitEncoding (recPres L))
local notation "KLL" => listBitEncoding (listBitEncoding (Presentation.bitEncoding (recPres L)))
local notation "HL" => listBitEncoding (CChain.recEntryBits (recPres L))
local notation "VT" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L)))))

/-! ## The value of the root of a neutral comb -/

/-- **The value of the root of the neutral comb of a word** from its pairs. -/
def rootNF (prs : List (ℕ × ℕ)) : CVal L := (foldN.run prs).getD 0 cdflt

/-- The value of the root of the neutral comb as a program. -/
def rootNP : Program (List (ℕ × ℕ)) (CVal L) PL (CVB L) :=
  (getAt (CVB L) cdflt).comp ((constant PL NB 0).fanout foldN)

/-- Running the root program at a member computes the root function of the fold. -/
theorem rootNP_run (prs : List (ℕ × ℕ)) : (rootNP foldN).run prs = rootNF foldN prs := by
  simp only [rootNP, rootNF, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]

/-! ## The entry of a member -/

variable {K' : Type} (T : CheckTables K') (sw : List ℕ) (copyTab : List (List ℕ × List L.K))
  (ueTab : List (List L.K)) (etTab : List (List L.K))

/-- **The entry of a member** from its exponent list and the context of the target word. -/
def memberF (ks : List ℕ) (ctx : MemberProg.Ctx L) : CapRead.ReadIn L.K :=
  let pd := T.placeData sw ks ctx.2.1
  let hists := pd.2.2.map fun w => (rootNF foldN w).2.2.2
  let cps := (T.seq ks).map fun i => copyTab.getD i ([], [])
  let z₀ := CChain.copiesCoords d (hists.getD 0 []) (fun i => (cps.getD i ([], [])).1.length)
    (fun i => (cps.getD i ([], [])).2) 0 [1] cps.length
  let ζN := (MemberProg.memberEvs V ueTab etTab hists pd.2.1 pd.2.2).foldl (CChain.trStep d) z₀
  let ζ := CChain.convertCoords d (hists.getD pd.2.1.length []) ctx.2.2.1.2.2.2 ctx.2.2.1.2.2.2.length ζN
  (((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run
      (ctx.2.2.1, if pd.1 then ζ else List.replicate (CChain.lastFlags ctx.2.2.1.2.2.2).length 0)).1, ctx.2.2.2)

/-- The records of the neutral combs of the words along the routing. -/
def histsP : Program (List ℕ × MemberProg.Ctx L) (List (List (CChain.Entry L.K))) (MemberProg.inBits L)
    (listBitEncoding HL) :=
  (mapFramedList ((MemberProg.recordP (L := L)).comp (rootNP foldN))).comp
    ((projectSecond NL (listBitEncoding PL)).comp ((projectSecond BB _).comp (MemberProg.pdP T sw)))

/-- Running the histories program at a member, on exponents of the right length bounded by the
context, gives the histories of the placement data. -/
theorem histsP_run (ks : List ℕ) (ctx : MemberProg.Ctx L) (hks : ks.length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (histsP foldN T sw).run (ks, ctx) = (T.placeData sw ks ctx.2.1).2.2.map fun w => (rootNF foldN w).2.2.2 := by
  simp only [histsP, Program.comp_run, projectSecond_run, MemberProg.pdP_run T sw ks ctx hks hk hgl,
    mapFramedList_run]
  refine List.map_congr_left fun w _ => ?_
  rw [Program.comp_run, MemberProg.recordP_run, rootNP_run]

/-- The event of the exchange `t` as a program. -/
def evP : Program (ℕ × (List ℕ × MemberProg.Ctx L)) (CChain.TrEv L.K) (prodBitEncoding NB (MemberProg.inBits L))
    (CChain.trEvBits (recPres L)) :=
  let I := prodBitEncoding NB (MemberProg.inBits L)
  let t : Program _ ℕ I NB := projectFirst NB (MemberProg.inBits L)
  let x : Program _ (List ℕ × MemberProg.Ctx L) I (MemberProg.inBits L) := projectSecond NB (MemberProg.inBits L)
  let pd := (MemberProg.pdP T sw).comp x
  let js : Program _ (List ℕ) I NL := (projectFirst NL (listBitEncoding PL)).comp ((projectSecond BB _).comp pd)
  let ws : Program _ (List (List (ℕ × ℕ))) I (listBitEncoding PL) :=
    (projectSecond NL (listBitEncoding PL)).comp ((projectSecond BB _).comp pd)
  let hs := (histsP foldN T sw).comp x
  let t1 : Program _ ℕ I NB := kAdd t (kConst 1)
  let jt : Program _ ℕ I NB := (getAt NB 0).comp (t.fanout js)
  let wt : Program _ (List (ℕ × ℕ)) I PL := (getAt PL []).comp (t.fanout ws)
  let wt1 : Program _ (List (ℕ × ℕ)) I PL := (getAt PL []).comp (t1.fanout ws)
  let a₁ : Program _ ℕ I NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp (jt.fanout wt))
  let a₂ : Program _ ℕ I NB := (projectFirst NB NB).comp ((getAt PB (0, 0)).comp ((kAdd jt (kConst 1)).fanout wt))
  let ues : Program _ (List (List L.K)) I KLL :=
    (mapFramedList ((getAt KL []).comp ((projectFirst NB NB).fanout (constant PB KLL ueTab)))).comp wt1
  let et : Program _ (List L.K) I KL :=
    (getAt KL []).comp ((kAdd (kMul a₁ (kConst V.pieces)) a₂).fanout (constant I KLL etTab))
  (((getAt HL []).comp (t.fanout hs)).fanout ((getAt HL []).comp (t1.fanout hs))).fanout (ues.fanout (et.fanout jt))

/-- The events of the exchanges as a program. -/
def evsP : Program (List ℕ × MemberProg.Ctx L) (List (CChain.TrEv L.K)) (MemberProg.inBits L)
    (listBitEncoding (CChain.trEvBits (recPres L))) :=
  mapOver ((rangeLen NB).comp ((projectFirst NL (listBitEncoding PL)).comp ((projectSecond BB _).comp
    (MemberProg.pdP T sw)))) (evP V foldN T sw ueTab etTab)

/-- Running the evaluations program at a member, on exponents of the right length bounded by the
context, gives the member evaluations. -/
theorem evsP_run (ks : List ℕ) (ctx : MemberProg.Ctx L) (hks : ks.length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (evsP V foldN T sw ueTab etTab).run (ks, ctx) =
      MemberProg.memberEvs V ueTab etTab ((T.placeData sw ks ctx.2.1).2.2.map fun w => (rootNF foldN w).2.2.2)
        (T.placeData sw ks ctx.2.1).2.1 (T.placeData sw ks ctx.2.1).2.2 := by
  simp only [evsP, evP, MemberProg.memberEvs, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, rangeLen_run, MemberProg.pdP_run T sw ks ctx hks hk hgl,
    histsP_run foldN T sw ks ctx hks hk hgl, kAdd_run, kMul_run, constant_run, selectFramedListGetD_run,
    mapFramedList_run, List.getD_eq_getElem?_getD]
  rfl

/-- **The entry of a member as a program.** -/
def memberP : Program (List ℕ × MemberProg.Ctx L) (CapRead.ReadIn L.K) (MemberProg.inBits L)
    (CapRead.readInBits (recPres L)) :=
  let X := MemberProg.inBits L
  let hs := histsP foldN T sw
  let z₀ := (CChain.copiesP (recPres L) d).comp
    (((getAt HL []).comp ((constant X NB 0).fanout hs)).fanout (MemberProg.cpsProgram copyTab))
  let ζN := (CChain.transfersP (recPres L) d).comp (z₀.fanout (evsP V foldN T sw ueTab etTab))
  let vU : Program _ (CVal L) X (CVB L) := (projectFirst (CVB L) VT).comp ((projectSecond NL _).comp
    ((projectSecond NL _).comp (projectSecond NL (MemberProg.ctxBits L))))
  let vtabs : Program _ (VTab L.K) X VT := (projectSecond (CVB L) VT).comp ((projectSecond NL _).comp
    ((projectSecond NL _).comp (projectSecond NL (MemberProg.ctxBits L))))
  let js : Program _ (List ℕ) X NL :=
    (projectFirst NL (listBitEncoding PL)).comp ((projectSecond BB _).comp (MemberProg.pdP T sw))
  let hlast : Program _ (List (CChain.Entry L.K)) X HL :=
    (getAt HL []).comp (((lengthFramedList NB).comp js).fanout hs)
  let ζ : Program _ (List L.K) X KL := (CChain.convertP (recPres L) d).comp
    ((hlast.fanout ((MemberProg.recordP (L := L)).comp vU)).fanout ζN)
  let zeros : Program _ (List L.K) X KL :=
    mapOver ((CChain.lastFlagsProgram (recPres L)).comp ((MemberProg.recordP (L := L)).comp vU))
      (constant (prodBitEncoding NB X) KB 0)
  let ok : Program _ Bool X BB := (projectFirst BB _).comp (MemberProg.pdP T sw)
  let ζ' : Program _ (List L.K) X KL := (selectByBool KL).comp (ok.fanout (ζ.fanout zeros))
  ((projectFirst (prodBitEncoding (listBitEncoding VT) NB) VT).comp
    ((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).comp (vU.fanout ζ'))).fanout vtabs

/-- **The program prints the entry of a member** for exponent lists of the length of the generator tables with
exponents at most the length of the word, generator tables with class codes for every letter, and `0 < d`. -/
theorem memberP_run (hd : 0 < d) (ks : List ℕ) (ctx : MemberProg.Ctx L) (hks : ks.length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (memberP V foldN T sw copyTab ueTab etTab (d := d)).run (ks, ctx) =
      memberF V foldN T sw copyTab ueTab etTab (d := d) ks ctx := by
  simp only [memberP, memberF, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, histsP_run foldN T sw ks ctx hks hk hgl,
    MemberProg.cpsProgram_run T copyTab ks ctx hks hk, evsP_run V foldN T sw ueTab etTab ks ctx hks hk hgl,
    CChain.transfersProgram_run _ _ hd, CChain.convertProgram_run (recPres L) d, MemberProg.pdP_run T sw ks ctx hks hk hgl,
    mapOver_run, MemberProg.recordP_run, CChain.lastFlagsProgram_run, selectByBool_run, lengthFramedList_run,
    List.getD_eq_getElem?_getD]
  rw [List.map_const', CChain.copiesProgram_run]
  simp only [List.getD_eq_getElem?_getD]

end MemberProgAt

end SymPlGH.Evaluation.Odd.Record
