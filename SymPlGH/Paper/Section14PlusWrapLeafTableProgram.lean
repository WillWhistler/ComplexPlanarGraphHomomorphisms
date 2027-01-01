module

public import SymPlGH.Paper.Section14PlusWrapLeafTableRun
public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeSpec
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg
public import SymPlGH.Paper.Section14RecordPlusDecoProgramEvents

/-!
# The leaves of the nodes and of the detached trees of `D⁺`, read at a node (Lemma 14.36)

Over any input that gives a record, three programs read the data of the leaves that the keys of the wraps of a node
use:

* the leaf of the child at a path of the expansion of a node standing at the leaf zero (`offAtP`, a path of at most
  `D` steps given with the node; `offAtP_xAt`), and the number of the leaves of the expansion (`leafAtP`,
  `leafAtP_xAt`);
* the tokens of the map of a subtree of a detached tree with its counter (`treeTokP`, the assembly of its events), so
  the number of the leaves of the map of the further subtrees at an equality tensor (`forestLcP`,
  `forestLcP_forestMap`) and the counter the map of a subtree leaves (`treeCntP`, `treeCntP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (TB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run revProgram revProgram_run lengthProgram
  lengthProgram_run dropP dropP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run)

/-! ## A path given at run time -/

/-- The number of a step, as a program. -/
def stepCodeP : Program Step ℕ stepBits NB := injOutP NB stepCode stepCode_injective

@[simp] theorem stepCodeP_run (s : Step) : stepCodeP.run s = stepCode s := rfl

/-- **One step given at run time** on the reversed tokens with the first leaf. -/
def rStepAnyP : Program ((List CToken × ℕ) × Step) (List CToken × ℕ) (prodBitEncoding rBaseBits stepBits) rBaseBits :=
  let st := projectFirst rBaseBits stepBits
  let code := stepCodeP.comp (projectSecond rBaseBits stepBits)
  ifProgram (isNatProgram code 0) ((rStepP .compL).comp st) <|
  ifProgram (isNatProgram code 1) ((rStepP .compR).comp st) <|
  ifProgram (isNatProgram code 2) ((rStepP .tens_l).comp st) ((rStepP .tens_r).comp st)

theorem rStepAnyP_run (st : List CToken × ℕ) (s : Step) : rStepAnyP.run (st, s) = rStep s st := by
  cases s <;> simp [rStepAnyP, ifProgram_run, isNatProgram_run, stepCode, rStepP_run, Program.comp_run,
    stepCodeP_run, projectSecond_run, projectFirst_run]

/-- **The first `D` steps of a path given at run time** on the reversed tokens with the first leaf. -/
def rBaseAnyP : ℕ → Program ((List CToken × ℕ) × List Step) (List CToken × ℕ)
    (prodBitEncoding rBaseBits stepsBits) rBaseBits
  | 0 => projectFirst _ _
  | D + 1 =>
      let st := projectFirst rBaseBits stepsBits
      let p := projectSecond rBaseBits stepsBits
      let st' := ifProgram (isNatProgram (lengthProgram p) 0) st
        (rStepAnyP.comp (st.fanout (getDP (constant _ NB 0) p .compL)))
      (rBaseAnyP D).comp (st'.fanout (dropP (constant _ NB 1) p))

theorem rBaseAnyP_run : ∀ (D : ℕ) (st : List CToken × ℕ) (p : List Step), p.length ≤ D →
    (rBaseAnyP D).run (st, p) = rBase p st
  | 0, st, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | D + 1, st, [], _ => by
      simp only [rBaseAnyP, Program.comp_run, Program.fanout_run, ifProgram_run, isNatProgram_run,
        lengthProgram_run, projectFirst_run, projectSecond_run, dropP_run, constant_run, List.length_nil,
        decide_true, ite_true, List.drop_nil]
      exact rBaseAnyP_run D st [] (by simp)
  | D + 1, st, s :: p, h => by
      simp only [rBaseAnyP, Program.comp_run, Program.fanout_run, ifProgram_run, isNatProgram_run,
        lengthProgram_run, projectFirst_run, projectSecond_run, dropP_run, constant_run, List.length_cons,
        getDP_run, rStepAnyP_run]
      simp only [Nat.add_one_ne_zero, decide_false, Bool.false_eq_true, ite_false, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero]
      rw [rBaseAnyP_run D _ p (by simp at h; omega)]
      rfl

/-! ## The nodes the keys visit -/

/-- **A child in the table of the wraps of a node below the content of the plane is below it.** -/
theorem Record.marked_wrapChild {K : RecordKit} (r : Record) (hinv : RunInv K r) {i a : ℕ} {E : ENode}
    {p : List Step} (hi : i ∈ marks r.nodeRefs r.exprs.length r.rootNode) (hE : r.exprs[i]? = some E)
    (hch : WrapChild E a p) : a ∈ marks r.nodeRefs r.exprs.length r.rootNode := by
  obtain ⟨hin, he⟩ := List.getElem?_eq_some_iff.mp hE
  exact Record.marked_ref r hinv hi hin (he ▸ hch.mem_refs)

/-! ## The leaves of the nodes, read at a node -/

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) recordData) TB)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)

/-- **The leaf of the child at the path `p`** of the expansion of the node `i` standing at the leaf zero, for a path of
at most `D` steps. -/
def offAtP (b D : ℕ) : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB :=
  let X := prodBitEncoding eI (prodBitEncoding NB stepsBits)
  let toks := (rNodeToks CP KP legR b).comp (recP.comp (projectFirst eI (prodBitEncoding NB stepsBits)))
  let iX := (projectFirst NB stepsBits).comp (projectSecond eI (prodBitEncoding NB stepsBits))
  let pX := (projectSecond NB stepsBits).comp (projectSecond eI (prodBitEncoding NB stepsBits))
  let body : Program (Option (List CToken) × (I × (ℕ × List Step))) ℕ (prodBitEncoding OTB X) NB :=
    (projectSecond TB NB).comp ((rBaseAnyP D).comp
      (((revProgram ((optionGetD TB [idTok (0, false)]).comp (projectFirst OTB X))).fanout (constant _ NB 0)).fanout
        (pX.comp (projectSecond OTB X))))
  getDP iX (mapWithProgram toks body) 0

theorem offAtP_run (b D : ℕ) (x : I) (i : ℕ) (p : List Step) (hp : p.length ≤ D) :
    (offAtP CP KP legR recP b D).run (x, (i, p)) = (((rNodeToks CP KP legR b).run (recP.run x)).map (nodeOff p)).getD i 0 := by
  simp only [offAtP, getDP_run, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, revProgram_run, optionGetD_run, constant_run]
  congr 1
  apply List.map_congr_left
  intro o _
  rw [rBaseAnyP_run D _ p hp]
  rfl

/-- **The number of the leaves of the expansion of the node `i`.** -/
def leafAtP (b : ℕ) : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  getDP (projectSecond eI NB) (mapWithProgram ((rNodeToks CP KP legR b).comp (recP.comp (projectFirst eI NB)))
    nodeLeafP) 0

theorem leafAtP_run (b : ℕ) (x : I) (i : ℕ) :
    (leafAtP CP KP legR recP b).run (x, i) = (((rNodeToks CP KP legR b).run (recP.run x)).map nodeLeaf).getD i 0 := by
  simp only [leafAtP, getDP_run, mapWithProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    nodeLeafP_run]

/-- **The program reads the leaf of the child at a path** of at most `D` steps of the expansion of every node below
the content of the plane that has an expansion, standing at the leaf zero. -/
theorem offAtP_xAt (D : ℕ) (x : I) (hinv : RunInv K (recP.run x))
    (hbelow : ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x)) (Record.runStarts Cat K (recP.run x))
        i j o a).tokens)
    {i : ℕ} (hi : i ∈ marks (recP.run x).nodeRefs (recP.run x).exprs.length (recP.run x).rootNode)
    (hs : ((recP.run x).plusAt Cat (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
      (Record.runStarts Cat K (recP.run x))) K i).isSome)
    (p : List Step) (hp : p.length ≤ D) :
    (offAtP CP KP legR recP (K.arity + 1) D).run (x, (i, p)) = Record.childOff Cat K (recP.run x) i p 0 := by
  rw [offAtP_run CP KP legR recP _ D x i p hp, ← wrapOffTableP_run]
  exact wrapOffTableP_xAt CP KP legR p (recP.run x) hinv hbelow hleg hi hs

/-- **The program reads the number of the leaves of the expansion** of every node below the content of the plane that
has an expansion. -/
theorem leafAtP_xAt (x : I) (hinv : RunInv K (recP.run x))
    (hbelow : ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x)) (Record.runStarts Cat K (recP.run x))
        i j o a).tokens)
    {i : ℕ} (hi : i ∈ marks (recP.run x).nodeRefs (recP.run x).exprs.length (recP.run x).rootNode)
    (hs : ((recP.run x).plusAt Cat (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
      (Record.runStarts Cat K (recP.run x))) K i).isSome) :
    (leafAtP CP KP legR recP (K.arity + 1)).run (x, i) = leafCount (Record.xAt Cat K (recP.run x) i) := by
  rw [leafAtP_run, ← wrapLeafTableP_run]
  exact wrapLeafTableP_xAt CP KP legR (recP.run x) hinv hbelow hleg hi hs

/-! ## The maps of the subtrees of a detached tree -/

/-- The encoding of a node, a side, a subtree and a counter. -/
abbrev treeArgBits := prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding rtreeBits NB))

/-- **The tokens of the map of the subtree `t` of the side `s`** of a detached tree at the node `i` from the counter
`c`, with the counter it leaves: the assembly of its events. -/
def treeTokP : Program (I × (ℕ × (Bool × (RTree × ℕ)))) (Option (List CToken × ℕ)) (prodBitEncoding eI treeArgBits)
    (optionBitEncoding (prodBitEncoding TB NB)) :=
  let Y := prodBitEncoding eI treeArgBits
  let arg := projectSecond eI treeArgBits
  let wsY := programP (recP.comp (projectFirst eI treeArgBits))
  let iY := (projectFirst NB _).comp arg
  let sY := (projectFirst BB _).comp ((projectSecond NB _).comp arg)
  let tY := (projectFirst rtreeBits NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp arg))
  let cY := (projectSecond rtreeBits NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp arg))
  let legY := legR.comp ((projectFirst _ Y).fanout (recP.comp ((projectFirst eI treeArgBits).comp (projectSecond _ Y))))
  ifProgram sY (asmEvsP (treeEvsP tY) cY (evTokPs CP wsY iY legY true))
    (asmEvsP (treeEvsP tY) cY (evTokPs CP wsY iY legY false))

variable (leg : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The program writes the tokens of the map of a subtree** with the counter it leaves, when `legR` prints the pieces
at the legs. -/
theorem treeTokP_run (x : I) (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (leg (recP.run x) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (treeTokP CP legR recP).run (x, (i, (s, (t, c)))) =
      (Cat.treeMap (recP.run x).program (leg (recP.run x)) i s t c).map fun y => (y.1.tokens, y.2) := by
  rw [treeMap_eq_asm]
  unfold treeTokP
  rw [ifProgram_run]
  have key : ∀ s' : Bool, (asmEvsP (treeEvsP ((projectFirst rtreeBits NB).comp ((projectSecond BB _).comp
      ((projectSecond NB _).comp (projectSecond eI treeArgBits)))))
      ((projectSecond rtreeBits NB).comp ((projectSecond BB _).comp ((projectSecond NB _).comp
        (projectSecond eI treeArgBits))))
      (evTokPs CP (programP (recP.comp (projectFirst eI treeArgBits)))
        ((projectFirst NB _).comp (projectSecond eI treeArgBits))
        (legR.comp ((projectFirst _ (prodBitEncoding eI treeArgBits)).fanout
          (recP.comp ((projectFirst eI treeArgBits).comp (projectSecond _ (prodBitEncoding eI treeArgBits))))))
        s')).run (x, (i, (s, (t, c)))) =
      Cat.asmEvs (recP.run x).program (leg (recP.run x)) i s' c (treeEvs t) := by
    intro s'
    rw [asmEvsP_evTokPs_run CP (programP (recP.comp (projectFirst eI treeArgBits)))
      ((projectFirst NB _).comp (projectSecond eI treeArgBits)) _ s'
      (fun y => leg (recP.run y.1)) _ _ (x, (i, (s, (t, c))))]
    · simp
    · intro i' j o a
      simp [hleg]
    · simpa using hb
  cases s
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, Bool.false_eq_true, ite_false]
    exact key false
  · simp only [Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
    exact key true

/-- **The number of the leaves of the map of a subtree**; zero where it has none. -/
def forestLcP : Program (I × (ℕ × (Bool × (RTree × ℕ)))) ℕ (prodBitEncoding eI treeArgBits) NB :=
  leafToksP ((projectFirst TB NB).comp ((optionGetD _ ([], 0)).comp (treeTokP CP legR recP)))

/-- **The counter the map of a subtree leaves**; zero where it has none. -/
def treeCntP : Program (I × (ℕ × (Bool × (RTree × ℕ)))) ℕ (prodBitEncoding eI treeArgBits) NB :=
  (projectSecond TB NB).comp ((optionGetD _ ([], 0)).comp (treeTokP CP legR recP))

theorem forestLcP_run (x : I) (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (leg (recP.run x) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (forestLcP CP legR recP).run (x, (i, (s, (t, c)))) =
      ((Cat.treeMap (recP.run x).program (leg (recP.run x)) i s t c).map fun y => leafCount y.1).getD 0 := by
  simp only [forestLcP, leafToksP_run, Program.comp_run, optionGetD_run, projectFirst_run]
  rw [treeTokP_run CP legR recP leg x hleg hb]
  cases Cat.treeMap (recP.run x).program (leg (recP.run x)) i s t c with
  | none => rfl
  | some y => simp [leafCount_eq_leafToks]

theorem treeCntP_run (x : I) (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (leg (recP.run x) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (treeCntP CP legR recP).run (x, (i, (s, (t, c)))) =
      ((Cat.treeMap (recP.run x).program (leg (recP.run x)) i s t c).map Prod.snd).getD 0 := by
  simp only [treeCntP, Program.comp_run, optionGetD_run, projectSecond_run]
  rw [treeTokP_run CP legR recP leg x hleg hb]
  cases Cat.treeMap (recP.run x).program (leg (recP.run x)) i s t c <;> rfl

/-- **The number of the leaves of the map of the further subtrees** `rest` at an equality tensor, from the counter
`c`, read on the tree `.equality rest`. -/
theorem forestLcP_forestMap (x : I) (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (leg (recP.run x) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (rest : RForest) (c : ℕ) :
    (forestLcP CP legR recP).run (x, (i, (s, (.equality rest, c)))) =
      ((Cat.forestMap (recP.run x).program (leg (recP.run x)) i s rest c).map fun y => leafCount y.1).getD 0 := by
  rw [forestLcP_run CP legR recP leg x hleg hb]
  rfl

end SymPlGH.Paper.Section14Record
