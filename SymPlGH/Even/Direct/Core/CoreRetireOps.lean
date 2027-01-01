module

public import SymPlGH.Even.Direct.Core.CoreIslandWords

/-!
# The region of a root tree and the replacement of a region, as programs

See Section 14. The retirement of a root tree removes its nodes, the COPY node on its legs and the strips and
decoders of its grafts (`RootTree.nodes`), and the ribbons inside it, its legs and the legs of its chains
(`RootTree.inner`), and adds the owner (`Macro.replaceRegion`). These are maps over the grafts and their chains
(`treeNodesProgram_run`, `innerProgram_run`), and the replacement erases the nodes one occurrence each (`replaceRegionProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run consP consP_run)

/-- **The nodes of a grafted decoder**: the strips of its chain on the strip label of its shore, then its decoder on
its input and the last leg of the chain. -/
def graftNodesProgram (C : CoreLabels) : Program GraftedDecoder (List MacroVertex) graftBits VsB :=
  let g : Program GraftedDecoder GraftedDecoder graftBits graftBits := Program.identity graftBits
  let shore : Program GraftedDecoder Bool graftBits BB := (projectFirst BB _).comp (graftTupleProgram.comp g)
  let root : Program GraftedDecoder ℕ graftBits NB :=
    (projectFirst NB _).comp ((projectSecond BB _).comp (graftTupleProgram.comp g))
  let rl : Program GraftedDecoder (ℕ × List StripLink) graftBits (prodBitEncoding NB linksB) := root.fanout (gLinks g)
  let leg : Program GraftedDecoder ℕ graftBits NB :=
    SymPlGH.Evaluation.Odd.Record.EvenProg.getDP ((lengthFramedList LinkB).comp (gLinks g)) (linkLegsProgram.comp rl) 0
  let dec : Program GraftedDecoder MacroVertex graftBits VB :=
    ((sumInl natBitEncoding exprBits).comp (gDec g)).fanout
      (consP ((gInput g).fanout (constant _ BB false)) (singleProgram (leg.fanout (constant _ BB false))))
  appP (ifProgram shore ((linkNodesProgram C.stripT).comp rl) ((linkNodesProgram C.stripF).comp rl)) (singleProgram dec)

/-- Running the program `graftNodesProgram (ofTable T)` on `g` returns `g.nodes T`. -/
theorem graftNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (g : GraftedDecoder) :
    (graftNodesProgram (ofTable T)).run g = g.nodes T := by
  have hs : (ofTable T).strip g.shore = T.strip g.shore := ofTable_strip T g.shore
  simp only [graftNodesProgram, appP_run, ifProgram_run, singleProgram_run, consP_run, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, graftTupleProgram_run, Program.identity_run, linkNodesProgram_run, linkLegsProgram_run,
    gLinks_run, gDec_run, gInput_run, sumInl_run, constant_run, lengthFramedList_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.getDP_run, graftTuple, GraftedDecoder.nodes, decoderNode]
  rw [← linkEnd_eq, ← hs]
  cases g.shore <;> rfl

/-- **The nodes of a root tree**: the COPY node on its legs, then the nodes of its grafts. -/
def treeNodesProgram (C : CoreLabels) : Program RootTree (List MacroVertex) rootTreeBits VsB :=
  let t : Program RootTree RootTree rootTreeBits rootTreeBits := Program.identity rootTreeBits
  consP (nodeP C.copy ((mapFramedList ((Program.identity NB).fanout (constant _ BB false))).comp (tLegs t)))
    ((flattenFramedList VB).comp ((mapFramedList (graftNodesProgram C)).comp (tGrafts t)))

/-- Running the program `treeNodesProgram (ofTable T)` on `t` returns `t.nodes T`. -/
theorem treeNodesProgram_run {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (t : RootTree) :
    (treeNodesProgram (ofTable T)).run t = t.nodes T := by
  have h : (graftNodesProgram (ofTable T)).run = GraftedDecoder.nodes T := funext (graftNodesProgram_run T)
  simp only [treeNodesProgram, consP_run, nodeP_run, Program.comp_run, mapFramedList_run, flattenFramedList_run,
    tLegs_run, tGrafts_run, Program.identity_run, h, RootTree.nodes, copyNode, List.flatMap_def, Program.fanout_run,
    constant_run]
  rfl

/-- The legs of the chain of a graft after its root. -/
def legsTailProgram : Program GraftedDecoder (List ℕ) graftBits (listBitEncoding NB) :=
  (SymPlGH.Complexity.Structured.dropVariableFramedList NB).comp ((constant _ NB 1).fanout
    (linkLegsProgram.comp ((((projectFirst NB _).comp ((projectSecond BB _).comp
      (graftTupleProgram.comp (Program.identity graftBits))))).fanout (gLinks (Program.identity graftBits)))))

/-- Running the program `legsTailProgram` on `g` returns `(linkLegs g.root g.links).tail`. -/
@[simp] theorem legsTailProgram_run (g : GraftedDecoder) : legsTailProgram.run g = (linkLegs g.root g.links).tail := by
  simp [legsTailProgram, graftTuple, List.drop_one]

/-- **The ribbons inside a root tree**: its legs, then the legs of its chains after their roots. -/
def innerP : Program RootTree (List ℕ) rootTreeBits (listBitEncoding NB) :=
  let t : Program RootTree RootTree rootTreeBits rootTreeBits := Program.identity rootTreeBits
  appP (tLegs t) ((flattenFramedList NB).comp ((mapFramedList legsTailProgram).comp (tGrafts t)))

/-- Running the program `innerP` on `t` returns `t.inner`. -/
theorem innerProgram_run (t : RootTree) : innerP.run t = t.inner := by
  have h : legsTailProgram.run = fun g => (linkLegs g.root g.links).tail := funext legsTailProgram_run
  simp only [innerP, appP_run, Program.comp_run, mapFramedList_run, flattenFramedList_run, tLegs_run, tGrafts_run,
    Program.identity_run, RootTree.inner, RootTree.tails, List.flatMap_def, h]

/-- The input of the replacement of a region: the drawing, the nodes removed, the nodes added, the ribbons removed
and the ribbons added. -/
abbrev ReplIn := Macro × (List MacroVertex × (List MacroVertex × (List ℕ × List (ℕ × ℕ))))

/-- The encoding of the input of the replacement of a region. -/
abbrev replInB : BitEncoding ReplIn := prodBitEncoding MB (prodBitEncoding VsB (prodBitEncoding VsB
  (prodBitEncoding (listBitEncoding NB) ribB)))

/-- The test that a ribbon is kept: its name is not among the names removed. -/
def keptRibProgram : Program ((ℕ × ℕ) × List ℕ) Bool (prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding NB)) BB :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.notP (memP ((projectFirst NB NB).comp (projectFirst _ (listBitEncoding NB)))
    (projectSecond (prodBitEncoding NB NB) (listBitEncoding NB)))

/-- Running the program `keptRibProgram` on `(r, I)` returns `decide (r.1 ∉ I)`. -/
@[simp] theorem keptRibProgram_run (r : ℕ × ℕ) (I : List ℕ) : keptRibProgram.run (r, I) = decide (r.1 ∉ I) := by
  by_cases h1 : r.1 ∈ I <;> simp [keptRibProgram, SymPlGH.Evaluation.Odd.Record.EvenProg.notP_run, h1]

/-- **The replacement of a region of a drawing.** -/
def replaceRegionProgram : Program ReplIn Macro replInB MB :=
  let m : Program ReplIn Macro replInB MB := projectFirst MB _
  let R : Program ReplIn (List MacroVertex) replInB VsB := (projectFirst VsB _).comp (projectSecond MB _)
  let R' : Program ReplIn (List MacroVertex) replInB VsB :=
    (projectFirst VsB _).comp ((projectSecond VsB _).comp (projectSecond MB _))
  let I : Program ReplIn (List ℕ) replInB (listBitEncoding NB) :=
    (projectFirst (listBitEncoding NB) ribB).comp ((projectSecond VsB _).comp ((projectSecond VsB _).comp
      (projectSecond MB _)))
  let fresh : Program ReplIn (List (ℕ × ℕ)) replInB ribB :=
    (projectSecond (listBitEncoding NB) ribB).comp ((projectSecond VsB _).comp ((projectSecond VsB _).comp
      (projectSecond MB _)))
  let ribs : Program ReplIn (List (ℕ × ℕ)) replInB ribB :=
    (projectFirst ribB VsB).comp ((projectSecond WPB _).comp m)
  let nodes : Program ReplIn (List MacroVertex) replInB VsB :=
    (projectSecond ribB VsB).comp ((projectSecond WPB _).comp m)
  let kept : Program ReplIn (List (ℕ × ℕ)) replInB ribB :=
    (mapFramedList (projectFirst (prodBitEncoding NB NB) (listBitEncoding NB))).comp
      ((filterFramedList keptRibProgram).comp
        ((attachRetainedToFramedList (prodBitEncoding NB NB) (listBitEncoding NB)).comp (ribs.fanout I)))
  ((projectFirst WPB _).comp m).fanout ((appP kept fresh).fanout (appP (eraseAllProgram.comp (nodes.fanout R)) R'))

/-- Running the program `replaceRegionProgram` on `(m, (R, (R', (I, fresh))))` returns `m.replaceRegion R
R' I fresh`. -/
@[simp] theorem replaceRegionProgram_run (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    replaceRegionProgram.run (m, (R, (R', (I, fresh)))) = m.replaceRegion R R' I fresh := by
  have hpf : (projectFirst (prodBitEncoding NB NB) (listBitEncoding NB)).run = Prod.fst := funext fun _ => rfl
  simp only [replaceRegionProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, appP_run,
    eraseAllProgram_run, mapFramedList_run, filterFramedList_run, attachRetainedToFramedList_run, hpf]
  rw [filter_attach]
  simp only [keptRibProgram_run, Macro.replaceRegion]

end SymPlGH.Record.Direct.CoreProg
