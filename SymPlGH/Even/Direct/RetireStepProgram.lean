module

public import SymPlGH.Even.Direct.RetireReadProgram
public import SymPlGH.Even.Direct.RetireAll
public import SymPlGH.Even.Direct.Core.CoreOwnerProgram
public import SymPlGH.Even.Direct.Core.CoreRetireOps
public import SymPlGH.Even.Direct.Core.CoreTag0
public import SymPlGH.Even.Direct.Core.CoreExpr

/-!
# One retirement step, as a program

Lemmas 14.22, 14.23 and 14.34: a retirement step reads the first detached COPY node of the drawing; with no leg it
deletes it, otherwise it reads the tree at it, chooses the vacuum by the finite tables of Lemma 14.22, and writes the
state with the tree replaced by its owner: the words of the enlarged recipe (`islandProgramEP`), the enlarged owner on
the island labels of the table (`ownerP`) fed by the vacuum, the region of the tree replaced (`replaceRegionProgram`), the
strand starts, the island probe and the nesting record
(`retireStateProgram_run`). The labels of the table enter as finite tables: the island
labels of each shore, the closures of the charts, the letters of the vacua and their raw charts (`RetireTabs`,
`retireTabsOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run tableAddr tableAddrProgram tableAddrProgram_run tableB RB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run notP notP_run addP addP_run consP
  consP_run singleProgram singleProgram_run appP appP_run optCaseE optCaseE_run)

/-- **The tables of a retirement step**: the decoders, the vacua of each shore with their letters and raw charts, the
island labels of each shore and the closure label of every chart of each shore. -/
structure RetireTabs where
  read : ReadTabs
  vac : Bool → List ℕ
  vacLetter : List (ℕ × ℕ)
  chartRaw : Bool → List (ℕ × ℕ)
  slT : Bool → ℕ
  dlT : Bool → ℕ
  cuT : Bool → ℕ
  dpT : Bool → ℕ
  clTab : Bool → List (ℕ × ℕ)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The tables of a retirement step at a replay table, a folded extraction and the completions of the islands. -/
def retireTabsOf (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) : RetireTabs where
  read := readTabsOf T
  vac := T.vacua
  vacLetter := (T.vacua false ++ T.vacua true).map fun ω => (ω, X.vacLetter ω)
  chartRaw s := (T.vacua s).map fun ω => (ω, (I s).chartRaw ω)
  slT s := T.islandStrip (T.L.strand s)
  dlT s := T.islandLeaf (T.L.strand s)
  cuT s := T.islandUnit (T.L.strand s)
  dpT s := T.islandDup (T.L.strand s)
  clTab s := (T.charts s).map fun ch => (ch, T.islandClose (T.L.strand s) ch)

/-- The closure label of a chart of a shore, read off its table. -/
def clLookProgram (R : RetireTabs) : Program (Bool × ℕ) ℕ (prodBitEncoding BB NB) NB :=
  ifProgram (projectFirst BB NB) (tableAddrProgram.comp ((projectSecond BB NB).fanout (constant _ tableB (R.clTab true))))
    (tableAddrProgram.comp ((projectSecond BB NB).fanout (constant _ tableB (R.clTab false))))

/-- Running the program `clLookProgram R` on `(s,ch)` returns `tableAddr (R.clTab s) ch`. -/
theorem clLookProgram_run (R : RetireTabs) (s : Bool) (ch : ℕ) : (clLookProgram R).run (s,ch) = tableAddr (R.clTab s) ch := by
  cases s <;> simp [clLookProgram, tableAddrProgram_run]

/-- The labels of the island shapes of a tree at the table agree with the tables of the program. -/
theorem islandLabel_progLab (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) {s : Bool} {ch : ℕ}
    (hch : ch ∈ T.charts s) :
    (∀ Y, T.islandLabel (.sl (T.L.strand s) Y) = (retireTabsOf T X I).slT s) ∧
      (∀ Z, T.islandLabel (.dl (T.L.strand s) Z) = (retireTabsOf T X I).dlT s) ∧
      T.islandLabel (.cu (T.L.strand s)) = (retireTabsOf T X I).cuT s ∧
      T.islandLabel (.dp (T.L.strand s)) = (retireTabsOf T X I).dpT s ∧
      ∀ N, T.islandLabel (.cl (T.L.strand s) N ch) = (clLookProgram (retireTabsOf T X I)).run (s,ch) := by
  refine ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,fun N => ?_⟩
  rw [clLookProgram_run]
  unfold tableAddr retireTabsOf
  simp only [ReplayTable.islandLabel]
  rw [List.lookup_graph _ hch]
  rfl

/-! ## The state after the retirement of a tree -/

/-- The input of the retirement of a tree: the state, the tree, the current letter, the chart, the vacuum and the
strand leg ribbon. -/
abbrev RetIn := MacroState × (RootTree × (ℕ × (ℕ × (ℕ × ℕ))))

/-- The encoding of the input of the retirement of a tree. -/
abbrev retInB : BitEncoding RetIn :=
  prodBitEncoding macroStateBits (prodBitEncoding rootTreeBits (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB NB))))

/-- The state. -/
def rS : Program RetIn MacroState retInB macroStateBits := projectFirst _ _
/-- The drawing. -/
def rM : Program RetIn Macro retInB MB := (projectFirst MB _).comp rS
/-- The tree. -/
def rT : Program RetIn RootTree retInB rootTreeBits := (projectFirst rootTreeBits _).comp (projectSecond _ _)
/-- The current letter. -/
def rN : Program RetIn ℕ retInB NB := (projectFirst NB _).comp ((projectSecond rootTreeBits _).comp (projectSecond _ _))
/-- The chart. -/
def rCh : Program RetIn ℕ retInB NB :=
  (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond rootTreeBits _).comp (projectSecond _ _)))
/-- The vacuum. -/
def rW : Program RetIn ℕ retInB NB :=
  (projectFirst NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond rootTreeBits _).comp
    (projectSecond _ _))))
/-- The strand leg ribbon. -/
def rL : Program RetIn ℕ retInB NB :=
  (projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond rootTreeBits _).comp
    (projectSecond _ _))))

/-- Running the program `rS` on `x` returns `x.1`. -/
@[simp] theorem rS_run (x : RetIn) : rS.run x = x.1 := rfl
/-- Running the program `rM` on `x` returns `x.1.1`. -/
@[simp] theorem rM_run (x : RetIn) : rM.run x = x.1.1 := rfl
/-- Running the program `rT` on `x` returns `x.2.1`. -/
@[simp] theorem rT_run (x : RetIn) : rT.run x = x.2.1 := rfl
/-- Running the program `rN` on `x` returns `x.2.2.1`. -/
@[simp] theorem rN_run (x : RetIn) : rN.run x = x.2.2.1 := rfl
/-- Running the program `rCh` on `x` returns `x.2.2.2.1`. -/
@[simp] theorem rCh_run (x : RetIn) : rCh.run x = x.2.2.2.1 := rfl
/-- Running the program `rW` on `x` returns `x.2.2.2.2.1`. -/
@[simp] theorem rW_run (x : RetIn) : rW.run x = x.2.2.2.2.1 := rfl
/-- Running the program `rL` on `x` returns `x.2.2.2.2.2`. -/
@[simp] theorem rL_run (x : RetIn) : rL.run x = x.2.2.2.2.2 := rfl

/-- The input of the owner: the length of the word program, the current letter, the strand leg ribbon, the tree, the
ribbon table and the chart. -/
def rJ : Program RetIn JIn retInB jInB :=
  (((lengthFramedList wordNodeBits).comp ((projectFirst WPB _).comp rM)).fanout rN |>.fanout
    ((rL.fanout rT).fanout ((projectFirst ribB VsB).comp ((projectSecond WPB _).comp rM)))).fanout rCh

/-- Running the program `rJ` on `x` returns `(((x.1.1.1.length, x.2.2.1), ((x.2.2.2.2.2, x.2.1),
x.1.1.2.1)), x.2.2.2.1)`. -/
@[simp] theorem rJ_run (x : RetIn) :
    rJ.run x = (((x.1.1.1.length, x.2.2.1), ((x.2.2.2.2.2, x.2.1), x.1.1.2.1)), x.2.2.2.1) := by
  simp [rJ]

/-- **The recipe of the owner of a retired tree** at the island labels of the tables. -/
def rOwnerMapProgram (R : RetireTabs) : Program RetIn Expr retInB exprBits :=
  (ownerP R.slT R.dlT R.cuT R.dpT (clLookProgram R)).comp rJ

/-- **The owner node of a retired tree**: the recipe fed by the vacuum on the contour ports of the tree. -/
def rOwnerProgram (R : RetireTabs) : Program RetIn MacroVertex retInB VB :=
  let at0 : Program RetIn ℕ retInB NB := islandAtProgram rJ (constant _ NB 0)
  let vacP : Program RetIn Expr retInB exprBits :=
    exprCouponProgram rW at0 (addP ((lengthFramedList wordNodeBits).comp ((projectFirst WPB _).comp rM)) (constant _ NB 1))
  let vacua : Program RetIn Expr retInB exprBits :=
    ifProgram (tShore rT) (exprTensorProgram vacP (exprIdProgram at0)) (exprTensorProgram (exprIdProgram at0) vacP)
  ((sumInr natBitEncoding exprBits).comp (exprCompProgram vacua (rOwnerMapProgram R))).fanout (portsP rT)

/-- Under `hch`, running the program `rOwnerMapProgram (retireTabsOf T X I)` on `(s,(t,(N,(ch,(ω,ℓ)))))`
returns `t.ownerMap T T.islandLabel s.1 N ch ℓ`. -/
theorem rOwnerMapProgram_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) (t : RootTree)
    (N ω ℓ : ℕ) {ch : ℕ} (hch : ch ∈ T.charts t.shore) :
    (rOwnerMapProgram (retireTabsOf T X I)).run (s,(t,(N,(ch,(ω,ℓ))))) = t.ownerMap T T.islandLabel s.1 N ch ℓ := by
  obtain ⟨hsl,hdl,hcu,hdp,hcl⟩ := islandLabel_progLab T X I hch
  simp only [rOwnerMapProgram, Program.comp_run, rJ_run]
  rw [ownerP_run _ _ _ _ _ _ (s.1.1 ++ islandProgramE s.1.address s.1.1.length N ℓ t) T.islandLabel
    (T.L.strand t.shore) hsl hdl hcu hdp hcl]
  rfl

/-- Under `hch`, running the program `rOwnerProgram (retireTabsOf T X I)` on `(s,(t,(N,(ch,(ω,ℓ)))))`
returns `t.owner T T.islandLabel s.1 N ch ω ℓ`. -/
theorem rOwnerProgram_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) (t : RootTree)
    (N ω ℓ : ℕ) {ch : ℕ} (hch : ch ∈ T.charts t.shore) :
    (rOwnerProgram (retireTabsOf T X I)).run (s,(t,(N,(ch,(ω,ℓ))))) = t.owner T T.islandLabel s.1 N ch ω ℓ := by
  have hm := rOwnerMapProgram_run T X I s t N ω ℓ hch
  simp only [rOwnerProgram, Program.fanout_run, Program.comp_run, sumInr_run, exprCompProgram_run, portsProgram_run, rT_run, hm,
    islandAtProgram_run, rJ_run, ifProgram_run, tShore_run, exprTensorProgram_run, exprIdProgram_run, exprCouponProgram_run, rW_run, addP_run,
    lengthFramedList_run, constant_run, rM_run]
  unfold RootTree.owner islandVacua
  cases t.shore <;> rfl

/-- **The drawing after the retirement of a tree**: the words of the owner appended, the nodes of the tree replaced by
the owner, the ribbons inside it removed. -/
def rRetireProgram (C : CoreLabels) (R : RetireTabs) : Program RetIn Macro retInB MB :=
  let words : Program RetIn WordProgram retInB WPB := islandProgramEP.comp (jOwn rJ)
  let m' : Program RetIn Macro retInB MB :=
    (appP ((projectFirst WPB _).comp rM) words).fanout ((projectSecond WPB _).comp rM)
  replaceRegionProgram.comp (m'.fanout (((treeNodesProgram C).comp rT).fanout ((singleProgram (rOwnerProgram R)).fanout
    ((innerP.comp rT).fanout (constant _ ribB [])))))

/-- Under `hch`, running the program `rRetireProgram (ofTable T) (retireTabsOf T X I)` on
`(s,(t,(N,(ch,(ω,ℓ)))))` returns `t.retire T T.islandLabel s.1 N ch ω ℓ`. -/
theorem rRetireProgram_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) (t : RootTree)
    (N ω ℓ : ℕ) {ch : ℕ} (hch : ch ∈ T.charts t.shore) :
    (rRetireProgram (ofTable T) (retireTabsOf T X I)).run (s,(t,(N,(ch,(ω,ℓ))))) = t.retire T T.islandLabel s.1 N ch ω ℓ := by
  simp only [rRetireProgram, Program.comp_run, Program.fanout_run, replaceRegionProgram_run, appP_run, singleProgram_run,
    rOwnerProgram_run T X I s t N ω ℓ hch, treeNodesProgram_run, innerProgram_run, rT_run, rM_run, constant_run, jOwn_run, rJ_run,
    islandProgramEP_run, projectFirst_run, projectSecond_run]
  rfl

/-- **The state after the retirement of a tree**: the retired drawing, the wiring record, the strand starts, the island
probe of the owner appended and the nesting record of the retired drawing. -/
def retireStateProgram (C : CoreLabels) (R : RetireTabs) : Program RetIn MacroState retInB macroStateBits :=
  let d := rRetireProgram C R
  let rest := (projectSecond MB _).comp rS
  let wiring := (projectFirst _ _).comp rest
  let starts := (projectFirst _ _).comp ((projectSecond _ _).comp rest)
  let probes := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp rest))
  d.fanout (wiring.fanout (starts.fanout ((appP probes (singleProgram (rOwnerMapProgram R))).fanout (nestingOfProgram.comp d))))

/-- Under `hch`, running the program `retireStateProgram (ofTable T) (retireTabsOf T X I)` on
`(s,(t,(N,(ch,(ω,ℓ)))))` returns `T.retireState T.islandLabel s t N ch ω ℓ`. -/
theorem retireStateProgram_run (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) (t : RootTree)
    (N ω ℓ : ℕ) {ch : ℕ} (hch : ch ∈ T.charts t.shore) :
    (retireStateProgram (ofTable T) (retireTabsOf T X I)).run (s,(t,(N,(ch,(ω,ℓ))))) =
      T.retireState T.islandLabel s t N ch ω ℓ := by
  simp only [retireStateProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, rS_run,
    appP_run, singleProgram_run, nestingOfProgram_run, rRetireProgram_run T X I s t N ω ℓ hch, rOwnerMapProgram_run T X I s t N ω ℓ hch,
    ReplayTable.retireState]

/-- **The deletion of a bare detached COPY node.** -/
def deleteBareProgram (C : CoreLabels) : Program MacroState MacroState macroStateBits macroStateBits :=
  let m : Program MacroState Macro macroStateBits MB := projectFirst MB _
  let erased : Program MacroState (List MacroVertex) macroStateBits VsB :=
    eraseOneProgram.comp (((projectSecond ribB VsB).comp ((projectSecond WPB _).comp m)).fanout
      (nodeP C.copy (constant _ RB [])))
  let d : Program MacroState Macro macroStateBits MB :=
    ((projectFirst WPB _).comp m).fanout (((projectFirst ribB VsB).comp ((projectSecond WPB _).comp m)).fanout erased)
  withSubdrawingProgram.comp ((Program.identity macroStateBits).fanout d)

/-- Running the program `deleteBareProgram (ofTable T)` on `s` returns `T.deleteBareState s`. -/
theorem deleteBareProgram_run (s : MacroState) : (deleteBareProgram (ofTable T)).run s = T.deleteBareState s := by
  simp only [deleteBareProgram, Program.comp_run, Program.fanout_run, Program.identity_run, withSubdrawingProgram_run,
    eraseOneProgram_run, projectFirst_run, projectSecond_run, nodeP_run, constant_run, ReplayTable.deleteBareState]
  rw [← erase_beq_eq]
  rfl

end CoreProg

end SymPlGH.Record.Direct
