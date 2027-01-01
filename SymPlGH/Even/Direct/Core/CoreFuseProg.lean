module

public import SymPlGH.Even.Direct.Core.CoreFuseStartProg
public import SymPlGH.Even.Direct.Core.CoreFuseCtxProg

/-!
# The fusion of a disk as a program

Lemmas 14.20, 14.23 and 14.37 (Section 14): for fixed tables of the folded
extraction (`FuseTables`) and ledgers of its scales (`ScaleLedgers`), the fusion of a disk of a drawing is one program
(`fuseP`): it reads the context of the fusion and the words it writes off the drawing and the disk, starts the nodes,
runs the greedy elimination, juxtaposes the nodes left, rotates the fused node to the first boundary port, and writes
the owner of the fused node in place of the disk after the words of the fusion. On a disk the fusion takes, with tables
and ledgers of the extraction, its run is the writer of the fusion, the fused owner, the two factors of the fused node
and a ledger of its scale (`fuseP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB RB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run)

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- The output of the fusion: the new drawing, the fused owner, the two factors and the ledger of the scale. -/
abbrev FuseOut (G : Type) [CommGroup G] (k : ℕ) := Macro × (MacroVertex × (Option ℕ × (Option ℕ × ScalarLedger G k)))

/-- The encoding of the output of the fusion. -/
abbrev fuseOutB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (FuseOut G k) :=
  prodBitEncoding MB (prodBitEncoding VB (prodBitEncoding optNB (prodBitEncoding optNB (scalarLedgerBits G k))))

/-- The input of the fusion with its context. -/
abbrev CtxIn := FCtx × FuseIn

/-- The encoding of the input of the fusion with its context. -/
abbrev ctxInB : BitEncoding CtxIn := prodBitEncoding fCtxBits fuseInB

/-- **The owner recipe of a payload** (`ownerRecipeL`). -/
def ownerRecipeLP {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)
    (q : Program I (PayL G k) eI (payLB G k)) : Program I Expr eI exprBits :=
  exprCompProgram (exprTensorProgram (vexprLP tab c (payFbProgram q)) (vexprLP tab c (payFaProgram q))) (payMapProgram q)

/-- Running the program `ownerRecipeLP tab c q` on `i` returns `ownerRecipeL tab (c.run i) (q.run
i)`. -/
@[simp] theorem ownerRecipeLP_run {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)
    (q : Program I (PayL G k) eI (payLB G k)) (i : I) :
    (ownerRecipeLP tab c q).run i = ownerRecipeL tab (c.run i) (q.run i) := by
  simp [ownerRecipeLP, ownerRecipeL]

/-- **The fused node of a disk** (`fusedNodeL`), from the context and the disk. -/
def fusedNodeLP : Program CtxIn (NodeL G k) ctxInB (nodeLB G k) :=
  let c : Program CtxIn FCtx ctxInB fCtxBits := projectFirst _ _
  let x : Program CtxIn FuseIn ctxInB fuseInB := projectSecond _ _
  let start : Program CtxIn (List (NodeL G k)) ctxInB (nodesLB G k) :=
    (fuseStartLP tab).comp (c.fanout (fDiskProgram.comp x))
  let elim : Program CtxIn (List (NodeL G k)) ctxInB (nodesLB G k) :=
    (eliminateLP tab lt).comp (start.fanout (c.fanout (fIOP.comp x)))
  let closed : Program CtxIn (NodeL G k) ctxInB (nodeLB G k) := (closeLP tab lt).comp (c.fanout elim)
  let row : Program CtxIn (List (ℕ × Bool)) ctxInB RB := (projectFirst _ _).comp closed
  (rotKLP tab lt).comp (c.fanout ((takeP ((firstIndexFramedList PortB).comp
    ((getDP (natProgram 0) (fBdProgram.comp x) (0, false)).fanout row)) row).fanout closed))

/-- Running the program `fusedNodeLP tab lt` on `(c, (m, (O, (IO, Bd))))` returns `fusedNodeL tab lt
c O IO Bd`. -/
theorem fusedNodeLP_run (c : FCtx) (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (fusedNodeLP tab lt).run (c, (m, (O, (IO, Bd)))) = fusedNodeL tab lt c O IO Bd := by
  simp only [fusedNodeLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fDiskProgram_run,
    fIOP_run, fBdProgram_run, fuseStartLP_run, eliminateLP_run, closeLP_run, rotKLP_run, takeP_run, getDP_run,
    natProgram_run, firstIndexFramedList_run]
  have hb : Bd.getD 0 (0, false) = Bd.headD (0, false) := by cases Bd <;> rfl
  rw [hb]
  unfold fusedNodeL fusedClosedL
  rw [List.length_take, min_eq_left List.idxOf_le_length]

/-- The output of the fusion from the fused node, the context and the input. -/
def fuseOutProgram : Program (NodeL G k × CtxIn) (FuseOut G k) (prodBitEncoding (nodeLB G k) ctxInB) (fuseOutB G k) :=
  let node : Program (NodeL G k × CtxIn) (NodeL G k) (prodBitEncoding (nodeLB G k) ctxInB) (nodeLB G k) :=
    projectFirst _ _
  let c : Program (NodeL G k × CtxIn) FCtx (prodBitEncoding (nodeLB G k) ctxInB) fCtxBits :=
    (projectFirst _ _).comp (projectSecond _ _)
  let x : Program (NodeL G k × CtxIn) FuseIn (prodBitEncoding (nodeLB G k) ctxInB) fuseInB :=
    (projectSecond _ _).comp (projectSecond _ _)
  let pay : Program (NodeL G k × CtxIn) (PayL G k) (prodBitEncoding (nodeLB G k) ctxInB) (payLB G k) :=
    (projectSecond _ _).comp node
  let owner : Program (NodeL G k × CtxIn) MacroVertex (prodBitEncoding (nodeLB G k) ctxInB) VB :=
    ((sumInr NB exprBits).comp (ownerRecipeLP tab c pay)).fanout ((projectFirst _ _).comp node)
  let m : Program (NodeL G k × CtxIn) Macro (prodBitEncoding (nodeLB G k) ctxInB) MB := fMacroProgram.comp x
  let ext : Program (NodeL G k × CtxIn) Macro (prodBitEncoding (nodeLB G k) ctxInB) MB :=
    (appP (wordsP m) ((fuseMoreProgram tab).comp x)).fanout ((projectSecond _ _).comp m)
  (replaceProgram ext (fDiskProgram.comp x) (singleProgram owner) (fIOP.comp x) (constant _ ribB [])).fanout
    (owner.fanout ((payFbProgram pay).fanout ((payFaProgram pay).fanout (payLedProgram pay))))

/-- **The fusion of a disk** of a drawing, for fixed tables and ledgers. -/
def fuseP : Program FuseIn (FuseOut G k) fuseInB (fuseOutB G k) :=
  (fuseOutProgram tab).comp (((fusedNodeLP tab lt).fanout (Program.identity _)).comp
    ((fuseCtxProgram tab).fanout (Program.identity _)))

/-- Running the fusion program returns the written state, the fused owner and the fused node. -/
theorem fuseProgram_run_eq (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    (fuseP tab lt).run (m, (O, (IO, Bd))) =
      (fuseWriteL tab lt m O IO Bd, fusedOwnerL tab lt (fuseCtx tab m O IO Bd) O IO Bd,
        (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.1,
        (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1,
        (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.2) := by
  simp only [fuseP, fuseOutProgram, Program.comp_run, Program.fanout_run, Program.identity_run, fuseCtxProgram_run,
    fusedNodeLP_run, projectFirst_run, projectSecond_run, replaceProgram_run, appP_run, wordsP_run, fMacroProgram_run,
    fuseMoreProgram_run, fDiskProgram_run, fIOP_run, singleProgram_run, constant_run, sumInr_run, ownerRecipeLP_run, payFbProgram_run,
    payFaProgram_run, payLedProgram_run]
  rfl

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}

/-- **The fusion program computes the fusion** (Lemmas 14.20, 14.23 and 14.37): on a disk the fusion takes, with
tables and ledgers of the folded extraction, its run is the writer of the fusion, the fused owner, the two factors of
the fused node, and a ledger whose value is the scale of the fused node. -/
theorem fuseP_run (val : ScalarLedger G k →* K) (htab : tab.Correct T X) (hlt : lt.Correct X val) (m : Macro)
    (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex}
    (hn : m.2.2.Perm (O ++ Z)) (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    let r := (fuseP tab lt).run (m, (O, (IO, Bd)))
    r.1 = X.fuseWrite m O IO Bd ∧ r.2.1 = X.fusedOwner m O IO Bd ∧ r.2.2.1 = (X.fusedNode m O IO Bd).2.fb ∧
      r.2.2.2.1 = (X.fusedNode m O IO Bd).2.fa ∧ val r.2.2.2.2 = (X.fusedNode m O IO Bd).2.scale := by
  intro r
  have hr : r = (fuseWriteL tab lt m O IO Bd, fusedOwnerL tab lt (fuseCtx tab m O IO Bd) O IO Bd,
      (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.1,
      (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.1,
      (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2.2.2.2) := fuseProgram_run_eq tab lt m O IO Bd
  obtain ⟨e, -⟩ := fusedNodeL_eq (val := val) htab hlt m O IO Bd wf hn kinds port_in in_names oldBased
  have e2 : toNF val (fusedNodeL tab lt (fuseCtx tab m O IO Bd) O IO Bd).2 = (X.fusedNode m O IO Bd).2 :=
    congrArg Prod.snd e
  rw [hr]
  refine ⟨fuseWriteL_eq htab hlt m O IO Bd wf hn kinds port_in in_names oldBased,
    fusedOwnerL_eq htab hlt m O IO Bd wf hn kinds port_in in_names oldBased, ?_, ?_, ?_⟩
  · rw [← e2]
    rfl
  · rw [← e2]
    rfl
  · rw [← e2]
    rfl

end SymPlGH.Record.Direct.CoreProg
