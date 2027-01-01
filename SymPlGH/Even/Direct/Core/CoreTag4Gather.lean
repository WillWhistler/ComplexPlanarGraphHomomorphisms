module

public import SymPlGH.Even.Direct.Core.CoreTag4Ops

/-!
# The gather of the interior of a white petal on the tables

Lemmas 14.11 and 14.23. The gathered drawing of the
petal and the owner of the gathered interior (`ReplayTable.FoldedExtraction.gatherWrite`, `gatherOwner`) read the
fusion of the interior through the outer ribbon of the loop and the vacuum of its factor on the bank of the shore. On
the tables of the folded extraction they are functions of the drawing, the interior and the names
(`gatherWriteL`, `gatherOwnerL`); when the fusion takes its disk and the factor on the bank of the shore is a vacuum,
they are the gathered drawing and owner, and the vacuum lies in the vacua of the bank (`gatherL_spec`). Both are
programs (`gatherWriteLP`, `gatherOwnerLP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run addP addP_run)

section Gather

variable (tab : FuseTables) {G : Type} [CommGroup G] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The gathered drawing of the petal on the tables** (`ReplayTable.FoldedExtraction.gatherWrite`). -/
def gatherWriteL (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ) : Macro :=
  let c := fuseCtx tab m O IO [(u, false)]
  let node := fusedNodeL tab lt c O IO [(u, false)]
  let m₁ := fuseWriteL tab lt m O IO [(u, false)]
  let owner := fusedOwnerL tab lt c O IO [(u, false)]
  let e₀ := (c.addrs tab.vacLetters).e₀
  let y := (c.addrs tab.vacLetters).letter (tab.letterOf ω) true
  match s with
  | true => unglueWriteFirst m₁ owner (vexprL tab c node.2.2.2.1) node.2.1 (tab.cupOf ω) ω e₀ y r
  | false => unglueWriteLast m₁ owner (vexprL tab c node.2.2.1) node.2.1 (tab.cupOf ω) ω e₀ y r

/-- **The owner of the gathered interior on the tables** (`ReplayTable.FoldedExtraction.gatherOwner`). -/
def gatherOwnerL (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ) : MacroVertex :=
  let c := fuseCtx tab m O IO [(u, false)]
  let node := fusedNodeL tab lt c O IO [(u, false)]
  let m₁ := fuseWriteL tab lt m O IO [(u, false)]
  let e₀ := (c.addrs tab.vacLetters).e₀
  let y := (c.addrs tab.vacLetters).letter (tab.letterOf ω) true
  match s with
  | true => (.inr (unglueFirst (tab.cupOf ω) e₀ (m₁.1.length + 1) (vexprL tab c node.2.2.2.1) node.2.1 m₁.1.length),
      [(r, true), (u, false)])
  | false => (.inr (unglueLast (tab.cupOf ω) e₀ (m₁.1.length + 1) (vexprL tab c node.2.2.1) node.2.1 y m₁.1.length),
      [(u, false), (r, true)])

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The gather of the petal on the tables is the gather** (for Lemma 14.13): when the fusion of the
interior through the outer ribbon `u` takes its disk and the fused node has the factor `ω` on the bank `s`, with tables
and ledgers of the folded extraction, the gathered drawing and owner on the tables are the gathered drawing and owner,
and `ω` is a vacuum of the bank `s`. -/
theorem gatherL_spec (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ)
    (H : X.FuseTakes m O IO [(u, false)]) (hω : (X.fusedNode m O IO [(u, false)]).2.bankFactor s = some ω) :
    gatherWriteL tab lt m O IO u s ω r = X.gatherWrite m O IO u s ω r ∧
      gatherOwnerL tab lt m O IO u s ω r = X.gatherOwner m O IO u s ω r ∧ ω ∈ T.vacua s := by
  obtain ⟨Z, hn⟩ := H.nodes
  obtain ⟨e, ok⟩ := fusedNodeL_eq (val := val) htab hlt m O IO [(u, false)] H.wf hn H.kinds H.port_in H.in_names
    H.oldBased
  have L := fuse_loop_env htab hlt m O IO [(u, false)] H.wf hn H.in_names H.oldBased
  have hW := fuseWriteL_eq (val := val) htab hlt m O IO [(u, false)] H.wf hn H.kinds H.port_in H.in_names H.oldBased
  have hO := fusedOwnerL_eq (val := val) htab hlt m O IO [(u, false)] H.wf hn H.kinds H.port_in H.in_names H.oldBased
  have e2 : toNF val (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2 =
      (X.fusedNode m O IO [(u, false)]).2 := congrArg Prod.snd e
  have hfa : (X.fusedNode m O IO [(u, false)]).2.fa =
      (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.2.1 := by
    rw [← e2]; rfl
  have hfb : (X.fusedNode m O IO [(u, false)]).2.fb =
      (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.1 := by
    rw [← e2]; rfl
  have hmap : (X.fusedNode m O IO [(u, false)]).2.map =
      (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.1 := by
    rw [← e2]; rfl
  have okfb : T.FactorOK true (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.1 :=
    hfb ▸ ok.2.1
  have okfa : T.FactorOK false (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.2.1 :=
    hfa ▸ ok.2.2
  have hωv : ω ∈ T.vacua s := by
    cases s
    · exact ok.2.2 ω hω
    · exact ok.2.1 ω hω
  have hy : ((fuseCtx tab m O IO [(u, false)]).addrs tab.vacLetters).letter (tab.letterOf ω) true =
      (X.fuseF m O IO [(u, false)]).letter (X.vacLetter ω) true := by
    rw [L.env.addrs, htab.letterOf_eq hωv]
  have he₀ : ((fuseCtx tab m O IO [(u, false)]).addrs tab.vacLetters).e₀ = (X.fuseF m O IO [(u, false)]).e₀ := by
    rw [L.env.addrs]
  have hκ : tab.cupOf ω = X.currentCup ω := htab.cupOf_eq hωv
  cases s
  · have hvb : vexprL tab (fuseCtx tab m O IO [(u, false)])
        (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.1 =
        X.vexprE (X.fuseF m O IO [(u, false)]) (X.fusedNode m O IO [(u, false)]).2.fb := by
      rw [hfb]
      exact L.env.vexprL_eq okfb
    refine ⟨?_, ?_, hωv⟩
    · simp only [gatherWriteL, ReplayTable.FoldedExtraction.gatherWrite]
      rw [hvb, hy, he₀, hκ, hW, hO, ← hmap]
    · simp only [gatherOwnerL, ReplayTable.FoldedExtraction.gatherOwner]
      rw [hvb, hy, he₀, hκ, hW, ← hmap]
  · have hva : vexprL tab (fuseCtx tab m O IO [(u, false)])
        (fusedNodeL tab lt (fuseCtx tab m O IO [(u, false)]) O IO [(u, false)]).2.2.2.1 =
        X.vexprE (X.fuseF m O IO [(u, false)]) (X.fusedNode m O IO [(u, false)]).2.fa := by
      rw [hfa]
      exact L.env.vexprL_eq okfa
    refine ⟨?_, ?_, hωv⟩
    · simp only [gatherWriteL, ReplayTable.FoldedExtraction.gatherWrite]
      rw [hva, hy, he₀, hκ, hW, hO, ← hmap]
    · simp only [gatherOwnerL, ReplayTable.FoldedExtraction.gatherOwner]
      rw [hva, he₀, hκ, hW, ← hmap]

end Gather

section Progs

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)
variable {I : Type} {eI : BitEncoding I}

/-- The input of the fusion of a disk read through one outer ribbon `u`. -/
def loopFuseInProgram (m : Program I Macro eI MB) (O : Program I (List MacroVertex) eI VsB)
    (IO : Program I (List ℕ) eI nsB) (u : Program I ℕ eI NB) : Program I FuseIn eI fuseInB :=
  m.fanout (O.fanout (IO.fanout (singleProgram (portP u false))))

/-- Running the program `loopFuseInProgram m O IO u` on `i` returns `(m.run i, O.run i, IO.run i, [(u.run
i, false)])`. -/
@[simp] theorem loopFuseInProgram_run (m : Program I Macro eI MB) (O : Program I (List MacroVertex) eI VsB)
    (IO : Program I (List ℕ) eI nsB) (u : Program I ℕ eI NB) (i : I) :
    (loopFuseInProgram m O IO u).run i = (m.run i, O.run i, IO.run i, [(u.run i, false)]) := rfl

/-- **The gathered drawing of the petal** (`gatherWriteL`), as a program. -/
def gatherWriteLP (x : Program I FuseIn eI fuseInB) (s : Program I Bool eI BB) (ω r : Program I ℕ eI NB) :
    Program I Macro eI MB :=
  let c := (fuseCtxProgram tab).comp x
  let node := (fusedNodeLP tab lt).comp (c.fanout x)
  let out := (fuseP tab lt).comp x
  let m₁ : Program I Macro eI MB := (projectFirst _ _).comp out
  let owner : Program I MacroVertex eI VB := (projectFirst _ _).comp ((projectSecond _ _).comp out)
  let pay : Program I (PayL G k) eI (payLB G k) := (projectSecond _ _).comp node
  let wy := letterAddrProgram c tab.vacLetters (vacLetterProgram tab ω) (constant _ BB true)
  ifProgram s (unglueWriteFirstProgram m₁ owner (vexprLP tab c (payFaProgram pay)) (payMapProgram pay) (cupOfProgram tab ω) ω (ctxLenProgram c) wy r)
    (unglueWriteLastProgram m₁ owner (vexprLP tab c (payFbProgram pay)) (payMapProgram pay) (cupOfProgram tab ω) ω (ctxLenProgram c) wy r)

/-- **The owner of the gathered interior** (`gatherOwnerL`), as a program. -/
def gatherOwnerLP (x : Program I FuseIn eI fuseInB) (u : Program I ℕ eI NB) (s : Program I Bool eI BB)
    (ω r : Program I ℕ eI NB) : Program I MacroVertex eI VB :=
  let c := (fuseCtxProgram tab).comp x
  let node := (fusedNodeLP tab lt).comp (c.fanout x)
  let out := (fuseP tab lt).comp x
  let m₁ : Program I Macro eI MB := (projectFirst _ _).comp out
  let pay : Program I (PayL G k) eI (payLB G k) := (projectSecond _ _).comp node
  let wy := letterAddrProgram c tab.vacLetters (vacLetterProgram tab ω) (constant _ BB true)
  let len := lengthProgram (wordsP m₁)
  ifProgram s (((sumInr NB exprBits).comp (unglueFirstProgram (cupOfProgram tab ω) (ctxLenProgram c) (addP len (natProgram 1))
      (vexprLP tab c (payFaProgram pay)) (payMapProgram pay) len)).fanout (consP (portP r true) (singleProgram (portP u false))))
    (((sumInr NB exprBits).comp (unglueLastProgram (cupOfProgram tab ω) (ctxLenProgram c) (addP len (natProgram 1))
      (vexprLP tab c (payFbProgram pay)) (payMapProgram pay) wy len)).fanout (consP (portP u false) (singleProgram (portP r true))))

/-- Running the gather writer program on the given state returns the gathered write. -/
theorem gatherWriteLP_run (x : Program I FuseIn eI fuseInB) (s : Program I Bool eI BB) (ω r : Program I ℕ eI NB)
    (i : I) {m : Macro} {O : List MacroVertex} {IO : List ℕ} {u : ℕ} (hx : x.run i = (m, O, IO, [(u, false)])) :
    (gatherWriteLP tab lt x s ω r).run i = gatherWriteL tab lt m O IO u (s.run i) (ω.run i) (r.run i) := by
  unfold gatherWriteLP gatherWriteL
  cases hs : s.run i <;>
  simp only [ifProgram_run, hs, Bool.false_eq_true, ↓reduceIte, Program.comp_run, Program.fanout_run, hx, fuseCtxProgram_run,
    fusedNodeLP_run, fuseProgram_run_eq, projectFirst_run, projectSecond_run, unglueWriteFirstProgram_run, unglueWriteLastProgram_run,
    vexprLP_run, payFaProgram_run, payFbProgram_run, payMapProgram_run, cupOfProgram_run, ctxLenProgram_run, letterAddrProgram_run, vacLetterProgram_run,
    constant_run] <;>
  rfl

/-- Running the gather owner program on the given state returns the gathered owner. -/
theorem gatherOwnerLP_run (x : Program I FuseIn eI fuseInB) (u' : Program I ℕ eI NB) (s : Program I Bool eI BB)
    (ω r : Program I ℕ eI NB) (i : I) {m : Macro} {O : List MacroVertex} {IO : List ℕ} {u : ℕ}
    (hx : x.run i = (m, O, IO, [(u, false)])) (hu : u'.run i = u) :
    (gatherOwnerLP tab lt x u' s ω r).run i = gatherOwnerL tab lt m O IO u (s.run i) (ω.run i) (r.run i) := by
  unfold gatherOwnerLP gatherOwnerL
  cases hs : s.run i <;>
  simp only [ifProgram_run, hs, Bool.false_eq_true, ↓reduceIte, Program.comp_run, Program.fanout_run, hx, hu, fuseCtxProgram_run,
    fusedNodeLP_run, fuseProgram_run_eq, projectFirst_run, projectSecond_run, unglueFirstProgram_run, unglueLastProgram_run,
    vexprLP_run, payFaProgram_run, payFbProgram_run, payMapProgram_run, cupOfProgram_run, ctxLenProgram_run, letterAddrProgram_run, vacLetterProgram_run,
    constant_run, sumInr_run, consP_run, singleProgram_run, portP_run, lengthProgram_run, wordsP_run, addP_run, natProgram_run] <;>
  rfl

end Progs

end SymPlGH.Record.Direct.CoreProg
