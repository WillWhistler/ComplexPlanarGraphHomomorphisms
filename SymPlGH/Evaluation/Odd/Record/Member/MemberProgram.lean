module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberOut
public import SymPlGH.Evaluation.Odd.Record.RoutePlaceProgram
public import SymPlGH.Evaluation.Odd.Record.TransfersProgram
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgram

/-!
# The entry of a member of the canonical family as a program

See Section 15.

The entry of a member is computed from its exponent list and the context of the target word: the word of pieces, its
class codes, the value of the root of the comb of the word and the vector tables of the combs with one label each. The
program computes the placement data of the member (`PlaceProg.placeProgram`) and the records of the combs of the words along
its routing (`rootP`, `recordP`). It then computes the coordinates of its exponent product from its copies
(`CChain.copiesP`), carries them along the exchanges (`CChain.transfersP`, on the events `memberEvs`), and reads them at
the value of the target word (`CapRead.memberReadProgram`). The coordinates are zero when the class counts disagree
(`memberP`, `memberP_run`, with the function `memberF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace MemberProg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinProg KeyProg CombProg CheckProgram

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding natBitEncoding
local notation "PL" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws) {d : ℕ}
  (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (i₀ : Fam.ι) (K : ℕ)

local notation "KB" => Presentation.bitEncoding (recPres L)
local notation "KL" => listBitEncoding (Presentation.bitEncoding (recPres L))
local notation "KLL" => listBitEncoding (listBitEncoding (Presentation.bitEncoding (recPres L)))
local notation "HL" => listBitEncoding (CChain.recEntryBits (recPres L))
local notation "VT" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L)))))

/-! ## The value of the root of a comb -/

/-- **The value of the root of the comb of a word** from its pairs and its labels. -/
def rootF (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) : CVal L :=
  ((V.combFoldProgram xs Fam eι i₀ (d := d) K).run (prs, labs)).getD 0 cdflt

/-- The value of the root of the comb as a program. -/
def rootP : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (CVal L) IB (CVB L) :=
  (getAt (CVB L) cdflt).comp ((constant IB NB 0).fanout (V.combFoldProgram xs Fam eι i₀ (d := d) K))

/-- Running the root program computes the root function on the given pairs and labels. -/
theorem rootP_run (prs : List (ℕ × ℕ)) (labs : List (List (ℕ × ℕ))) :
    (rootP V xs Fam eι i₀ (d := d) K).run (prs, labs) = rootF V xs Fam eι i₀ (d := d) K prs labs := by
  simp only [rootP, rootF, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    List.getD_eq_getElem?_getD]

/-- The record of a value of the comb. -/
def recordP : Program (CVal L) (List (CChain.Entry L.K)) (CVB L) HL :=
  (projectSecond NL HL).comp ((projectSecond (prodBitEncoding NB (prodBitEncoding NB NB)) (prodBitEncoding NL HL)).comp
    (projectSecond (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))))

/-- Running `recordP` on a coded value returns its record component. -/
theorem recordP_run (v : CVal L) : (recordP (L := L)).run v = v.2.2.2 := by
  simp [recordP]

/-! ## The entry of a member -/

variable {K' : Type} (T : CheckTables K') (sw : List ℕ) (copyTab : List (List ℕ × List L.K))
  (ueTab : List (List L.K)) (etTab : List (List L.K))

/-- The context of the members at a word: the word of pieces, its class codes, the value of the root of its comb and
the vector tables of its combs with one label each. -/
abbrev Ctx (L : ExactFieldPresentation) := List ℕ × (List ℕ × (CVal L × VTab L.K))

/-- The encoding of the context. -/
abbrev ctxBits (L : ExactFieldPresentation) : BitEncoding (Ctx L) :=
  prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding (CVB L)
    (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (recPres L).bitEncoding))))))

/-- The encoding of an exponent list with the context. -/
abbrev inBits (L : ExactFieldPresentation) : BitEncoding (List ℕ × Ctx L) := prodBitEncoding NL (ctxBits L)

/-- **The events of the exchanges of a member**: for every exchange, the records of the words before and after it,
the unit expansions of the letters of the word after it, the exchange table of the exchanged pair of letters, and the
position. -/
def memberEvs (V : VerShared R laws) (ueTab etTab : List (List L.K)) (hists : List (List (CChain.Entry L.K)))
    (js : List ℕ) (words : List (List (ℕ × ℕ))) : List (CChain.TrEv L.K) :=
  (List.range js.length).map fun t =>
    ((hists.getD t [], hists.getD (t + 1) []), ((words.getD (t + 1) []).map fun p => ueTab.getD p.1 [],
      (etTab.getD (((words.getD t []).getD (js.getD t 0) (0, 0)).1 * V.pieces +
        ((words.getD t []).getD (js.getD t 0 + 1) (0, 0)).1) [], js.getD t 0)))

/-- **The entry of a member** from its exponent list and the context of the target word. -/
def memberF (ks : List ℕ) (ctx : Ctx L) : CapRead.ReadIn L.K :=
  let pd := T.placeData sw ks ctx.2.1
  let hists := pd.2.2.map fun w => (rootF V xs Fam eι i₀ (d := d) K w []).2.2.2
  let cps := (T.seq ks).map fun i => copyTab.getD i ([], [])
  let z₀ := CChain.copiesCoords d (hists.getD 0 []) (fun i => (cps.getD i ([], [])).1.length)
    (fun i => (cps.getD i ([], [])).2) 0 [1] cps.length
  let ζ := (memberEvs V.toShared ueTab etTab hists pd.2.1 pd.2.2).foldl (CChain.trStep d) z₀
  (((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run
      (ctx.2.2.1, if pd.1 then ζ else List.replicate (CChain.lastFlags ctx.2.2.1.2.2.2).length 0)).1, ctx.2.2.2)

/-- The placement data of a member as a program on the exponent list and the context. -/
def pdP : Program (List ℕ × Ctx L) (Bool × (List ℕ × List (List (ℕ × ℕ)))) (inBits L)
    (prodBitEncoding BB (prodBitEncoding NL (listBitEncoding PL))) :=
  (PlaceProg.placeProgram T sw).comp ((projectFirst NL (ctxBits L)).fanout
    (((projectFirst NL _).comp (projectSecond NL (ctxBits L))).fanout
      ((projectFirst NL _).comp ((projectSecond NL _).comp (projectSecond NL (ctxBits L))))))

/-- The records of the combs of the words along the routing. -/
def histsP : Program (List ℕ × Ctx L) (List (List (CChain.Entry L.K))) (inBits L) (listBitEncoding HL) :=
  (mapFramedList ((recordP (L := L)).comp ((rootP V xs Fam eι i₀ (d := d) K).comp
      ((Program.identity PL).fanout (constant PL labelsBits []))))).comp
    ((projectSecond NL (listBitEncoding PL)).comp ((projectSecond BB _).comp (pdP T sw)))

/-- The copies of the generators of an exponent list, read from a table of the generators. -/
def cpsProgram : Program (List ℕ × Ctx L) (List (List ℕ × List L.K)) (inBits L)
    (listBitEncoding (CChain.copyBits (recPres L))) :=
  (mapFramedList ((getAt (CChain.copyBits (recPres L)) ([], [])).comp
      ((Program.identity NB).fanout (constant NB (listBitEncoding (CChain.copyBits (recPres L))) copyTab)))).comp
    (seqProgram.comp ((projectFirst NL (ctxBits L)).fanout ((projectFirst NL _).comp (projectSecond NL (ctxBits L)))))

/-- The event of the exchange `t` as a program. -/
def evP : Program (ℕ × (List ℕ × Ctx L)) (CChain.TrEv L.K) (prodBitEncoding NB (inBits L))
    (CChain.trEvBits (recPres L)) :=
  let I := prodBitEncoding NB (inBits L)
  let t : Program _ ℕ I NB := projectFirst NB (inBits L)
  let x : Program _ (List ℕ × Ctx L) I (inBits L) := projectSecond NB (inBits L)
  let pd := (pdP T sw).comp x
  let js : Program _ (List ℕ) I NL := (projectFirst NL (listBitEncoding PL)).comp ((projectSecond BB _).comp pd)
  let ws : Program _ (List (List (ℕ × ℕ))) I (listBitEncoding PL) :=
    (projectSecond NL (listBitEncoding PL)).comp ((projectSecond BB _).comp pd)
  let hs := (histsP V xs Fam eι i₀ (d := d) K T sw).comp x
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
def evsP : Program (List ℕ × Ctx L) (List (CChain.TrEv L.K)) (inBits L) (listBitEncoding (CChain.trEvBits (recPres L))) :=
  mapOver ((rangeLen NB).comp ((projectFirst NL (listBitEncoding PL)).comp ((projectSecond BB _).comp (pdP T sw))))
    (evP V xs Fam eι i₀ (d := d) K T sw ueTab etTab)

/-- **The entry of a member as a program.** -/
def memberP : Program (List ℕ × Ctx L) (CapRead.ReadIn L.K) (inBits L) (CapRead.readInBits (recPres L)) :=
  let X := inBits L
  let hs := histsP V xs Fam eι i₀ (d := d) K T sw
  let z₀ := (CChain.copiesP (recPres L) d).comp (((getAt HL []).comp ((constant X NB 0).fanout hs)).fanout (cpsProgram copyTab))
  let ζ := (CChain.transfersP (recPres L) d).comp (z₀.fanout (evsP V xs Fam eι i₀ (d := d) K T sw ueTab etTab))
  let vU : Program _ (CVal L) X (CVB L) := (projectFirst (CVB L) VT).comp ((projectSecond NL _).comp
    ((projectSecond NL _).comp (projectSecond NL (ctxBits L))))
  let vtabs : Program _ (VTab L.K) X VT := (projectSecond (CVB L) VT).comp ((projectSecond NL _).comp
    ((projectSecond NL _).comp (projectSecond NL (ctxBits L))))
  let zeros : Program _ (List L.K) X KL :=
    mapOver ((CChain.lastFlagsProgram (recPres L)).comp ((recordP (L := L)).comp vU)) (constant (prodBitEncoding NB X) KB 0)
  let ok : Program _ Bool X BB := (projectFirst BB _).comp (pdP T sw)
  let ζ' : Program _ (List L.K) X KL := (selectByBool KL).comp (ok.fanout (ζ.fanout zeros))
  ((projectFirst (prodBitEncoding (listBitEncoding VT) NB) VT).comp
    ((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).comp (vU.fanout ζ'))).fanout vtabs

/-! ## The runs -/

/-- Running `pdP` on exponents of the right length bounded by the context gives the placement data.
-/
theorem pdP_run (ks : List ℕ) (ctx : Ctx L) (hks : ks.length = T.gWord.length) (hk : ∀ k ∈ ks, k ≤ ctx.1.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (pdP (L := L) T sw).run (ks, ctx) = T.placeData sw ks ctx.2.1 := by
  simp only [pdP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]
  exact PlaceProg.placeProgram_run T sw ks ctx.1 ctx.2.1 hks hk hgl

/-- Running the histories program on exponents of the right length bounded by the context gives the
histories of the placement data. -/
theorem histsP_run (ks : List ℕ) (ctx : Ctx L) (hks : ks.length = T.gWord.length) (hk : ∀ k ∈ ks, k ≤ ctx.1.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (histsP V xs Fam eι i₀ (d := d) K T sw).run (ks, ctx) =
      (T.placeData sw ks ctx.2.1).2.2.map fun w => (rootF V xs Fam eι i₀ (d := d) K w []).2.2.2 := by
  simp only [histsP, Program.comp_run, projectSecond_run, pdP_run T sw ks ctx hks hk hgl, mapFramedList_run]
  rfl

/-- Running `cpsProgram` gives the copy table entries along the exponent sequence. -/
theorem cpsProgram_run (ks : List ℕ) (ctx : Ctx L) (hks : ks.length = T.gWord.length) (hk : ∀ k ∈ ks, k ≤ ctx.1.length) :
    (cpsProgram copyTab).run (ks, ctx) = (T.seq ks).map fun i => copyTab.getD i ([], []) := by
  simp only [cpsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    seqProgram_run _ _ hk, mapFramedList_run, CheckTables.seq, hks, List.getD_eq_getElem?_getD]
  rfl

/-- Running the evaluations program on exponents of the right length bounded by the context gives
the member evaluations. -/
theorem evsP_run (ks : List ℕ) (ctx : Ctx L) (hks : ks.length = T.gWord.length) (hk : ∀ k ∈ ks, k ≤ ctx.1.length)
    (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (evsP V xs Fam eι i₀ (d := d) K T sw ueTab etTab).run (ks, ctx) =
      memberEvs V.toShared ueTab etTab ((T.placeData sw ks ctx.2.1).2.2.map fun w =>
        (rootF V xs Fam eι i₀ (d := d) K w []).2.2.2) (T.placeData sw ks ctx.2.1).2.1
        (T.placeData sw ks ctx.2.1).2.2 := by
  simp only [evsP, evP, memberEvs, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, rangeLen_run, pdP_run T sw ks ctx hks hk hgl, histsP_run V xs Fam eι i₀ K T sw ks ctx hks hk hgl,
    kAdd_run, kMul_run, constant_run, selectFramedListGetD_run, mapFramedList_run, List.getD_eq_getElem?_getD]
  rfl

/-- **The program prints the entry of a member** for exponent lists of the length of the generator tables with
exponents at most the length of the word, generator tables with class codes for every letter, and `0 < d`. -/
theorem memberP_run (hd : 0 < d) (ks : List ℕ) (ctx : Ctx L) (hks : ks.length = T.gWord.length)
    (hk : ∀ k ∈ ks, k ≤ ctx.1.length) (hgl : ∀ i, (T.gWord.getD i []).length ≤ (T.gCol.getD i []).length) :
    (memberP V xs Fam eι i₀ (d := d) K T sw copyTab ueTab etTab).run (ks, ctx) =
      memberF V xs Fam eι i₀ (d := d) K T sw copyTab ueTab etTab ks ctx := by
  simp only [memberP, memberF, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run,
    histsP_run V xs Fam eι i₀ K T sw ks ctx hks hk hgl, cpsProgram_run T copyTab ks ctx hks hk,
    evsP_run V xs Fam eι i₀ K T sw ueTab etTab ks ctx hks hk hgl, CChain.transfersProgram_run _ _ hd,
    pdP_run T sw ks ctx hks hk hgl, mapOver_run, recordP_run, CChain.lastFlagsProgram_run, selectByBool_run,
    List.getD_eq_getElem?_getD]
  rw [List.map_const', CChain.copiesProgram_run]
  simp only [List.getD_eq_getElem?_getD]

end MemberProg

end SymPlGH.Evaluation.Odd.Record
