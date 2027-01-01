module

public import SymPlGH.Even.Direct.OrbitKeysDelta
public import SymPlGH.Even.Direct.RibbonReplayProgram
public import SymPlGH.Even.Direct.Cut.CutReadsProgram
public import SymPlGH.Even.Direct.CircleCutsProgram
public import SymPlGH.Even.Direct.CompactDecoProgram
public import SymPlGH.Even.Direct.TerminalRange
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Even.Direct.StrandKeyRoute

/-!
# The straight-line program of the keys of a state as a program

Lemma 14.34.

The straight-line program of the keys of a state is written owner by owner, each owner at its offsets: the nodes after
the four sources and the nodes of the owners before it, the copies of the owners before it, and the port places of the
nodes before it (`keyWordD`). A program computes it from a unary bound and the state (`keyWordBP`), given a program of
the nodes of an owner at given offsets (`oP`), with no pass over the nodes that carries a state from node to node:

* the counts of every node, by a map over the nodes: the new nodes and the copies of an owner from the program of the
  owner at the offsets `0`, and the port places of every node from the lengths of the words of the ribbon program read
  at the addresses of its ports (`length_portSegsZero_lens`);
* the offsets of the node `j` from the sums of the counts of the nodes before it, and the nodes of the owner at its
  offsets, by a map over the nodes with their positions;
* the concatenation of the nodes, of the copies and of the roots, the four sources first.

The bound of the identifiers of the orbits is the bound doubled, as for the cuts of the circles
(`circleCutsProgram_run`): when the owners are typed for their circles and the circles cut with no rail are at most
as many as the bound, the run is the straight-line program of the delta forms of the owners (`keyWordBP_run`); so it
gives the keys of the recipe words, with its copies at most the letters keyed by their own copies (`keyWordBP_ok`,
`keyWordBP_budget`). At the respelled terminal state of the route these hold from the facts of its segments
(`routeKeyWordBP_ok`, `routeKeyWordBP_budget`), and with one budget of the input covering the letters keyed by their
own copies and the circles cut with no rail (`exists_budgetProgram_both`) the compressed program computed from the
program of the keys carries the decorated words of the decorated replay of the route (`routeCompactDecoP_keyWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
  SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB UB MSB vertB PB RB tableB LNB optCase optCase_run kindProgram lensOf
  lensOf_getD lensProgram lensProgram_run tableAddr)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  takeP takeP_run enumProgram enumProgram_run flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (addP addP_run appP appP_run)

/-! ## The port places of a node -/

/-- **The port places of a node are the letters of the words of the ribbon program at its ports**: the length of the
word of the ribbon program at the address of every port, summed over the ports. -/
theorem length_portSegsZero_lens (p : MacroState) (v : MacroVertex) :
    (portSegsZero p v).length = (v.2.map fun q => (lensOf (ribbonProgram p)).getD (wrapperAddr p q.1) 0).sum := by
  unfold portSegsZero
  rw [List.length_flatMap]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  have h : (portSegsAt (fun a => occSegs (ribbonProgram p) a fun _ => 0) (wrapperAddr p) q).length =
      (occSegs (ribbonProgram p) (wrapperAddr p q.1) fun _ => 0).length := by
    unfold portSegsAt
    split_ifs
    · simp [dualSegs]
    · rfl
  rw [h, length_occSegs, DecoProgram.length_occs, lensOf_getD]
  rfl

namespace StateProg

/-! ## The programs -/

/-- The context of the nodes of a state: the state, the bound of the identifiers, and the lengths of the words of the
ribbon program with the table of the addresses of the ribbons. -/
abbrev Ctx := MacroState × (List Unit × (List ℕ × List (ℕ × ℕ)))

/-- The bit encoding of the context of the key program. -/
abbrev CtxB : BitEncoding Ctx := prodBitEncoding MSB (prodBitEncoding UB (prodBitEncoding LNB tableB))

/-- The counts of a node: its new nodes, its new copies and its port places. -/
abbrev CntB : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- The context of the writing: the context of the nodes and the counts of all nodes. -/
abbrev WCtxB : BitEncoding (Ctx × List (ℕ × ℕ × ℕ)) := prodBitEncoding CtxB (listBitEncoding CntB)

/-- The input of the program of the nodes of an owner: `((((state, recipe), start of the port places), (nodes before,
copies before)), bound of the identifiers)`. -/
abbrev OwnInB : BitEncoding ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding (prodBitEncoding MSB exprBits) NB) (prodBitEncoding NB NB)) UB

/-- **The context of the nodes of a state**: the state, the bound doubled, and the lengths of the ribbon program with
the table of its wrappers. -/
def ctxOf (B : List Unit) (p : MacroState) : Ctx :=
  (p, (B ++ B, (lensOf (ribbonProgram p), DerivedProg.wrapperTableProgram.run p)))

/-- The context of the nodes as a program of the bound and the state. -/
def ctxP : Program (List Unit × MacroState) Ctx circleInB CtxB :=
  let B : Program _ (List Unit) circleInB UB := projectFirst _ _
  let p : Program _ MacroState circleInB MSB := projectSecond _ _
  p.fanout (((appendFramedList unitBitEncoding).comp (B.fanout B)).fanout
    (((lensProgram.comp ribbonReplayP).fanout DerivedProg.wrapperTableProgram).comp p))

/-- Running the program `ctxP` on `(B, p)` returns `ctxOf B p`. -/
theorem ctxP_run (B : List Unit) (p : MacroState) : ctxP.run (B, p) = ctxOf B p := by
  simp only [ctxP, ctxOf, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    appendFramedList_run, lensProgram_run, ribbonReplayProgram_run]

/-- The nodes of the state of the context. -/
def vertsP : Program Ctx (List MacroVertex) CtxB (listBitEncoding vertB) :=
  (projectSecond tableB _).comp ((projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst MSB _)))

/-- Running the program `vertsP` on `c` returns `c.1.1.2.2`. -/
theorem vertsP_run (c : Ctx) : vertsP.run c = c.1.1.2.2 := rfl

/-- The recipe of a node, when it is an owner. -/
def ownerOf (v : MacroVertex) : Option SymPlGH.Record.Direct.Expr :=
  match v.1 with
  | .inl _ => none
  | .inr r => some r

/-- The recipe of a node as a program. -/
def ownerOfProgram {J : Type} {eJ : BitEncoding J} (v : Program J MacroVertex eJ vertB) :
    Program J (Option SymPlGH.Record.Direct.Expr) eJ (optionBitEncoding exprBits) :=
  (projectSecond _ _).comp (kindProgram.comp ((projectFirst _ RB).comp v))

/-- Running the program `ownerOfProgram v` on `i` returns `ownerOf (v.run i)`. -/
theorem ownerOfProgram_run {J : Type} {eJ : BitEncoding J} (v : Program J MacroVertex eJ vertB) (i : J) :
    (ownerOfProgram v).run i = ownerOf (v.run i) := by
  unfold ownerOfProgram ownerOf
  cases hk : (v.run i).1 with
  | inl l =>
      simp [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inl, hk,
        Program.fanout_run, optionSome_run, constant_run]
  | inr r =>
      simp [Program.comp_run, projectFirst_run, projectSecond_run, kindProgram, twoWaySumProgram_run_inr, hk,
        Program.fanout_run, optionSome_run, constant_run]

/-- The copies of a list of intervals of copies, as a program. -/
def repLenProgram {J : Type} {eJ : BitEncoding J}
    (l : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))) :
    Program J ℕ eJ NB :=
  naturalListSum.comp ((mapFramedList ((projectSecond NB NB).comp (projectSecond NB (prodBitEncoding NB NB)))).comp l)

/-- Running the program `repLenProgram l` on `i` returns `repLen (l.run i)`. -/
theorem repLenProgram_run {J : Type} {eJ : BitEncoding J}
    (l : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))) (i : J) :
    (repLenProgram l).run i = repLen (l.run i) := by
  simp only [repLenProgram, Program.comp_run, mapFramedList_run, naturalListSum_run, repLen]
  rfl

section Owner

variable (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP OwnInB
  keySLPBits)

/-- **The program of the nodes of an owner** at the state and the bound of a context, a recipe, a start of the port
places and numbers of nodes and copies before. -/
def ownerAtP {J : Type} {eJ : BitEncoding J} (ctx : Program J Ctx eJ CtxB)
    (r : Program J SymPlGH.Record.Direct.Expr eJ exprBits) (pb n R : Program J ℕ eJ NB) :
    Program J KeySLP eJ keySLPBits :=
  oP.comp ((((((projectFirst MSB _).comp ctx).fanout r).fanout pb).fanout (n.fanout R)).fanout
    ((projectFirst UB _).comp ((projectSecond MSB _).comp ctx)))

/-- Running the program `ownerAtP oP ctx r pb n R` on `i` returns the value of `oP.run` given in the
statement. -/
theorem ownerAtP_run {J : Type} {eJ : BitEncoding J} (ctx : Program J Ctx eJ CtxB)
    (r : Program J SymPlGH.Record.Direct.Expr eJ exprBits) (pb n R : Program J ℕ eJ NB) (i : J) :
    (ownerAtP oP ctx r pb n R).run i =
      oP.run (((((ctx.run i).1, r.run i), pb.run i), (n.run i, R.run i)), (ctx.run i).2.1) := by
  simp only [ownerAtP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- **The new nodes and copies of a node** at a context: those of the owner at the offsets `0`; none at a coupon. -/
def cntOf (c : Ctx) (v : MacroVertex) : ℕ × ℕ :=
  match ownerOf v with
  | none => (0, 0)
  | some r => ((oP.run ((((c.1, r), 0), (0, 0)), c.2.1)).1.length, repLen (oP.run ((((c.1, r), 0), (0, 0)), c.2.1)).2.1)

/-- **The counts of a node** at a context: its new nodes and copies, and its port places, the lengths of the words of
the ribbon program at its ports. -/
def vCount (c : Ctx) (v : MacroVertex) : ℕ × ℕ × ℕ :=
  ((cntOf oP c v).1, (cntOf oP c v).2, (v.2.map fun q => c.2.2.1.getD (tableAddr c.2.2.2 q.1) 0).sum)

/-- The new nodes and copies of a node as a program. -/
def cntProgram : Program (MacroVertex × Ctx) (ℕ × ℕ) (prodBitEncoding vertB CtxB) (prodBitEncoding NB NB) :=
  let I := prodBitEncoding vertB CtxB
  let J := prodBitEncoding exprBits I
  let o : Program _ KeySLP J keySLPBits :=
    ownerAtP oP ((projectSecond vertB CtxB).comp (projectSecond exprBits I)) (projectFirst exprBits I) (natProgram 0)
      (natProgram 0) (natProgram 0)
  let cnt : Program _ (ℕ × ℕ) J (prodBitEncoding NB NB) :=
    (lengthProgram ((projectFirst _ _).comp o)).fanout (repLenProgram ((projectFirst _ _).comp ((projectSecond _ _).comp o)))
  optCase (ownerOfProgram (projectFirst vertB CtxB)) (.identity 0) cnt (constant I (prodBitEncoding NB NB) (0, 0))

/-- Running the program `cntProgram oP` on `(v, c)` returns `cntOf oP c v`. -/
theorem cntProgram_run (v : MacroVertex) (c : Ctx) : (cntProgram oP).run (v, c) = cntOf oP c v := by
  unfold cntProgram cntOf
  rw [optCase_run, ownerOfProgram_run]
  simp only [projectFirst_run]
  cases ownerOf v with
  | none => simp only [constant_run]
  | some r =>
      simp only [Program.fanout_run, lengthProgram_run, repLenProgram_run, Program.comp_run, projectFirst_run,
        projectSecond_run, ownerAtP_run, natProgram_run]

/-- The counts of a node as a program. -/
def countP : Program (MacroVertex × Ctx) (ℕ × ℕ × ℕ) (prodBitEncoding vertB CtxB) CntB :=
  let I := prodBitEncoding vertB CtxB
  let lt : Program _ (List ℕ × List (ℕ × ℕ)) I (prodBitEncoding LNB tableB) :=
    (projectSecond UB _).comp ((projectSecond MSB _).comp (projectSecond vertB CtxB))
  let ports : Program _ (List (ℕ × Bool)) I RB := (projectSecond _ RB).comp (projectFirst vertB CtxB)
  let plen : Program _ ℕ I NB := naturalListSum.comp ((mapFramedList CutGraph.portLenProgram).comp
    ((attachRetainedToFramedList PB (prodBitEncoding LNB tableB)).comp (ports.fanout lt)))
  ((projectFirst NB NB).comp (cntProgram oP)).fanout (((projectSecond NB NB).comp (cntProgram oP)).fanout plen)

/-- Running the program `countP oP` on `(v, c)` returns `vCount oP c v`. -/
theorem countP_run (v : MacroVertex) (c : Ctx) : (countP oP).run (v, c) = vCount oP c v := by
  simp only [countP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, cntProgram_run,
    naturalListSum_run, mapFramedList_run, attachRetainedToFramedList_run, List.map_map, vCount]
  congr 3
  refine List.map_congr_left fun q _ => ?_
  exact CutGraph.portLenProgram_run q c.2.2.1 c.2.2.2

/-- **The counts of the nodes of the state of a context**, by a map over the nodes. -/
def countsP : Program Ctx (List (ℕ × ℕ × ℕ)) CtxB (listBitEncoding CntB) := mapWithProgram vertsP (countP oP)

/-- Running the program `countsP oP` on `c` returns `c.1.1.2.2.map (vCount oP c)`. -/
theorem countsP_run (c : Ctx) : (countsP oP).run c = c.1.1.2.2.map (vCount oP c) := by
  simp only [countsP, mapWithProgram_run, vertsP_run, countP_run]

/-- **The writing of the node `j`** at a context with the counts of all nodes: the nodes of its owner after `4` plus
the new nodes of the nodes before it, the copies of the nodes before it and the port places of the nodes before it;
nothing at a coupon. -/
def vOut (c : Ctx) (cn : List (ℕ × ℕ × ℕ)) (j : ℕ) (v : MacroVertex) : KeySLP :=
  match ownerOf v with
  | none => ([], [], [])
  | some r => oP.run ((((c.1, r), ((cn.take j).map fun x => x.2.2).sum),
      (4 + ((cn.take j).map fun x => x.1).sum, ((cn.take j).map fun x => x.2.1).sum)), c.2.1)

/-- The writing of a node with its position as a program. -/
def outP : Program ((ℕ × MacroVertex) × (Ctx × List (ℕ × ℕ × ℕ))) KeySLP
    (prodBitEncoding (prodBitEncoding NB vertB) WCtxB) keySLPBits :=
  let I := prodBitEncoding (prodBitEncoding NB vertB) WCtxB
  let j : Program _ ℕ I NB := (projectFirst NB vertB).comp (projectFirst _ _)
  let v : Program _ MacroVertex I vertB := (projectSecond NB vertB).comp (projectFirst _ _)
  let ctx : Program _ Ctx I CtxB := (projectFirst CtxB _).comp (projectSecond _ _)
  let cn : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CntB) := (projectSecond CtxB _).comp (projectSecond _ _)
  let pre : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CntB) := takeP j cn
  let o1 : Program _ ℕ I NB := addP (natProgram 4) (naturalListSum.comp ((mapFramedList (projectFirst NB _)).comp pre))
  let o2 : Program _ ℕ I NB :=
    naturalListSum.comp ((mapFramedList ((projectFirst NB NB).comp (projectSecond NB _))).comp pre)
  let o3 : Program _ ℕ I NB :=
    naturalListSum.comp ((mapFramedList ((projectSecond NB NB).comp (projectSecond NB _))).comp pre)
  optCase (ownerOfProgram v) (.identity 0)
    (ownerAtP oP (ctx.comp (projectSecond exprBits I)) (projectFirst exprBits I) (o3.comp (projectSecond exprBits I))
      (o1.comp (projectSecond exprBits I)) (o2.comp (projectSecond exprBits I)))
    (constant I keySLPBits ([], [], []))

/-- Running the program `outP oP` on `((j, v), (c, cn))` returns `vOut oP c cn j v`. -/
theorem outProgram_run (j : ℕ) (v : MacroVertex) (c : Ctx) (cn : List (ℕ × ℕ × ℕ)) :
    (outP oP).run ((j, v), (c, cn)) = vOut oP c cn j v := by
  unfold outP vOut
  rw [optCase_run, ownerOfProgram_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run]
  cases ownerOf v with
  | none => simp only [constant_run]
  | some r =>
      simp only [ownerAtP_run, Program.comp_run, projectFirst_run, projectSecond_run, addP_run, natProgram_run,
        naturalListSum_run, mapFramedList_run, takeP_run]
      rfl

/-- **The writing of the straight-line program of the keys** at a context with the counts of all nodes: the four
sources, then the nodes of the owners at their offsets, by a map over the nodes with their positions. -/
def writeProgram : Program (Ctx × List (ℕ × ℕ × ℕ)) KeySLP WCtxB keySLPBits :=
  let I := WCtxB
  let outs : Program _ (List KeySLP) I (listBitEncoding keySLPBits) :=
    mapWithProgram (enumProgram (vertsP.comp (projectFirst CtxB _))) (outP oP)
  let ns : Program _ (List (List KNode)) I (listBitEncoding (listBitEncoding knodeBits)) :=
    (mapFramedList (projectFirst _ _)).comp outs
  let rs : Program _ (List (List (ℕ × ℕ × ℕ))) I
      (listBitEncoding (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB)))) :=
    (mapFramedList ((projectFirst _ _).comp (projectSecond _ _))).comp outs
  let ts : Program _ (List (List (ℕ × ℕ))) I (listBitEncoding (listBitEncoding (prodBitEncoding NB NB))) :=
    (mapFramedList ((projectSecond _ _).comp (projectSecond _ _))).comp outs
  (appP (constant I (listBitEncoding knodeBits) sourceNodes) (flattenProgram ns)).fanout ((flattenProgram rs).fanout (flattenProgram ts))

/-- Running the writer program returns the source nodes followed by the vertex outputs. -/
theorem writeProgram_run (c : Ctx) (cn : List (ℕ × ℕ × ℕ)) :
    (writeProgram oP).run (c, cn) =
      (sourceNodes ++ (c.1.1.2.2.mapIdx (vOut oP c cn)).flatMap Prod.fst,
        (c.1.1.2.2.mapIdx (vOut oP c cn)).flatMap (fun o => o.2.1),
        (c.1.1.2.2.mapIdx (vOut oP c cn)).flatMap (fun o => o.2.2)) := by
  have houts : (mapWithProgram (enumProgram (vertsP.comp (projectFirst CtxB (listBitEncoding CntB)))) (outP oP)).run (c, cn) =
      c.1.1.2.2.mapIdx (vOut oP c cn) := by
    simp only [mapWithProgram_run, enumProgram_run, Program.comp_run, projectFirst_run, vertsP_run]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_mapIdx]
    exact outProgram_run oP i _ c cn
  simp only [writeProgram, Program.fanout_run, appP_run, constant_run, flattenProgram_run, Program.comp_run, mapFramedList_run,
    houts, List.flatMap_def]
  rfl

end Owner

end StateProg

open SymPlGH.Record.Direct.OrbitKeys.StateProg

section Program

variable (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP OwnInB
  keySLPBits)

/-- **The straight-line program of the keys as a program of a unary bound and the state** (Lemma 14.34): the context of
the nodes (the state, the bound doubled, the lengths of the ribbon program with the table of its wrappers), the counts
of the nodes by a map, and the writing of the owners at their offsets by a map over the nodes with their positions,
from the program `oP` of the nodes of an owner. -/
def keyWordBP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits :=
  ((writeProgram oP).comp ((Program.identity CtxB).fanout (countsP oP))).comp ctxP

/-- The run of the program, before the counts are identified: the writing at the context of the bound and the state
with the counts of its nodes. -/
theorem keyWordBP_eq (B : List Unit) (p : MacroState) :
    (keyWordBP oP).run (B, p) =
      (writeProgram oP).run (StateProg.ctxOf B p, p.1.2.2.map (vCount oP (StateProg.ctxOf B p))) := by
  simp only [keyWordBP, Program.comp_run, Program.fanout_run, Program.identity_run, ctxP_run, countsP_run]
  rfl

end Program

/-! ## The run equation -/

section Run

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP OwnInB
    keySLPBits)

/-- The identifiers of the orbits of an owner are at most twice the circles of the state cut with no rail. -/
theorem count_le_circleCuts (I : OrbitIds listOne tsrc noRail) {p : MacroState} {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hrv : v.1 = .inr r)
    (hr : r.CircleTyped p.1.1 listOne tsrc) :
    I.count p.1.1 r ≤ 2 * (circleCuts listOne tsrc noRail p).length := by
  have h1 := SymPlGH.Record.Direct.count_le I (fun _ => rfl) hr
  have h2 : (Expr.circleCutsOf p.1.1 listOne tsrc noRail r).length ≤ (circleCuts listOne tsrc noRail p).length := by
    have e : nodeCircleCuts listOne tsrc noRail p.1.1 v = Expr.circleCutsOf p.1.1 listOne tsrc noRail r := by
      unfold nodeCircleCuts
      rw [hrv]
    rw [← e]
    exact length_le_length_flatMap _ hv
  omega

/-- The owner of an owner vertex is its recipe. -/
theorem ownerOf_eq_some {v : MacroVertex} {r : SymPlGH.Record.Direct.Expr} (h : v.1 = .inr r) :
    ownerOf v = some r := by
  unfold ownerOf
  rw [h]

/-- A coupon vertex has no owner. -/
theorem ownerOf_eq_none {v : MacroVertex} {l : ℕ} (h : v.1 = .inl l) : ownerOf v = none := by
  unfold ownerOf
  rw [h]

/-- **The owners of a state with the facts of its segments read words of its program.** -/
theorem addrsIn_owners {p : MacroState} (hF : SegFacts listOne tsrc p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → AddrsIn p.1.1 r :=
  fun v hv r hr => addresses_lt _ r (hF.wf.recipes v hv r hr)

/-- **The counts of a node of the state** at the context of the bound: the counts of the delta form of its owner and
its port places. -/
theorem vCount_eq (TP : TablePieces listOne tsrc) (I : OrbitIds listOne tsrc noRail) {B : List Unit} {p : MacroState}
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        oP.run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r)
    (haddr : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → AddrsIn p.1.1 r)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc noRail p).length ≤ B.length) {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    vCount oP (StateProg.ctxOf B p) v =
      ((vertCount listOne tsrc TP p v).1, (vertCount listOne tsrc TP p v).2, (portSegsZero p v).length) := by
  unfold vCount
  have h3 : (v.2.map fun q => (StateProg.ctxOf B p).2.2.1.getD (tableAddr (StateProg.ctxOf B p).2.2.2 q.1) 0).sum =
      (portSegsZero p v).length := by
    rw [length_portSegsZero_lens, DerivedProg.wrapperAddr_program]
    rfl
  rw [h3]
  have hc : cntOf oP (StateProg.ctxOf B p) v = vertCount listOne tsrc TP p v := by
    unfold cntOf vertCount
    rcases hk : v.1 with l | r
    · rw [ownerOf_eq_none hk]
    · rw [ownerOf_eq_some hk]
      have hr := hown v hv r hk
      have hD : I.count p.1.1 r ≤ (StateProg.ctxOf B p).2.1.length := by
        have := count_le_circleCuts I hv hk hr
        simp only [StateProg.ctxOf, List.length_append]
        omega
      have e := hO r 0 0 0 (StateProg.ctxOf B p).2.1 (haddr v hv r hk) hr hD
      simp only [StateProg.ctxOf] at e ⊢
      rw [e]
  rw [hc]

/-- **The writing of a node of the state** at the context of the bound with the counts of all nodes is the writing of
the delta form of its owner at its offsets. -/
theorem vOut_eq (TP : TablePieces listOne tsrc) (I : OrbitIds listOne tsrc noRail) {B : List Unit} {p : MacroState}
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        oP.run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r)
    (haddr : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → AddrsIn p.1.1 r)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc noRail p).length ≤ B.length) (j : ℕ) {v : MacroVertex} (hv : v ∈ p.1.2.2) :
    vOut oP (StateProg.ctxOf B p) (p.1.2.2.map (vCount oP (StateProg.ctxOf B p))) j v =
      vertOut listOne tsrc TP p j v := by
  have hcn : p.1.2.2.map (vCount oP (StateProg.ctxOf B p)) = p.1.2.2.map fun v =>
      ((vertCount listOne tsrc TP p v).1, (vertCount listOne tsrc TP p v).2, (portSegsZero p v).length) :=
    List.map_congr_left fun v hv => vCount_eq oP TP I hO haddr hown hB hv
  rw [hcn]
  unfold vOut vertOut
  rcases hk : v.1 with l | r
  · rw [ownerOf_eq_none hk]
  · rw [ownerOf_eq_some hk]
    have hr := hown v hv r hk
    have hD : I.count p.1.1 r ≤ (StateProg.ctxOf B p).2.1.length := by
      have := count_le_circleCuts I hv hk hr
      simp only [StateProg.ctxOf, List.length_append]
      omega
    simp only [← List.map_take, List.map_map]
    simp only [StateProg.ctxOf] at hD ⊢
    rw [hO r _ _ _ _ (haddr v hv r hk) hr hD]
    rfl

/-- **The run of the program of the keys is the straight-line program of the delta forms of the owners**
(Lemma 14.34): when the program of the nodes of an owner gives its delta form for every recipe reading words of the
program, typed for its circles, and every bound of its identifiers, the owners of the state read words of its program
and are typed for their circles, and the circles of the state cut with no rail are at most as many as the bound. -/
theorem keyWordBP_run (TP : TablePieces listOne tsrc) (I : OrbitIds listOne tsrc noRail) {B : List Unit}
    {p : MacroState}
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        oP.run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r)
    (haddr : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → AddrsIn p.1.1 r)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc noRail p).length ≤ B.length) :
    (keyWordBP oP).run (B, p) = keyWordD listOne tsrc TP p := by
  rw [keyWordBP_eq, writeProgram_run]
  have hm : (StateProg.ctxOf B p).1.1.2.2.mapIdx
      (vOut oP (StateProg.ctxOf B p) (p.1.2.2.map (vCount oP (StateProg.ctxOf B p)))) =
      p.1.2.2.mapIdx (vertOut listOne tsrc TP p) := by
    refine List.ext_getElem (by simp [StateProg.ctxOf]) fun i h1 h2 => ?_
    simp only [List.getElem_mapIdx]
    exact vOut_eq oP TP I hO haddr hown hB i (List.getElem_mem _)
  rw [hm]
  rfl

/-- **The program of the keys gives the keys of the recipe words** (Lemma 14.34): at a state with the facts of its
segments, its owners typed for their circles and at most as many circles cut with no rail as the bound. -/
theorem keyWordBP_ok (TP : TablePieces listOne tsrc) (I : OrbitIds listOne tsrc noRail) {B : List Unit}
    {p : MacroState}
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        oP.run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r)
    (hF : SegFacts listOne tsrc p) (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc noRail p).length ≤ B.length) :
    KeySLPOK p (termKey listOne tsrc p) ((keyWordBP oP).run (B, p)) := by
  rw [keyWordBP_run oP TP I hO (addrsIn_owners hF) hown hB]
  exact keyWordD_ok TP hF hown

/-- **The copies of the program of the keys are at most the letters keyed by their own copies** (Lemma 14.34). -/
theorem keyWordBP_budget (TP : TablePieces listOne tsrc) (I : OrbitIds listOne tsrc noRail) {B : List Unit}
    {p : MacroState}
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn p.1.1 r →
      r.CircleTyped p.1.1 listOne tsrc → I.count p.1.1 r ≤ D.length →
        oP.run ((((p, r), pb), (n, R)), D) = ownerNodesD n R listOne tsrc TP p pb r)
    (hF : SegFacts listOne tsrc p) (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    (hB : (circleCuts listOne tsrc noRail p).length ≤ B.length) :
    (((keyWordBP oP).run (B, p)).2.1.map fun r => r.2.2).sum ≤ (repLetters listOne tsrc p).length := by
  rw [keyWordBP_run oP TP I hO (addrsIn_owners hF) hown hB]
  exact keyWordD_budget TP hF hown

end Run

/-! ## One budget for the copies and the identifiers -/

/-- **One unary budget covers two budgets of the input**: the budget at the sum of the constants and the larger
degree. -/
theorem exists_budgetProgram_both {X : Type} (enc : BitEncoding X) (f g : X → ℕ)
    (hf : ∃ c e : ℕ, ∀ x, f x ≤ ((budgetProgram enc c e).run x).length)
    (hg : ∃ c e : ℕ, ∀ x, g x ≤ ((budgetProgram enc c e).run x).length) :
    ∃ c e : ℕ, ∀ x, f x ≤ ((budgetProgram enc c e).run x).length ∧ g x ≤ ((budgetProgram enc c e).run x).length := by
  obtain ⟨c₁, e₁, h₁⟩ := hf
  obtain ⟨c₂, e₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max e₁ e₂, fun x => ?_⟩
  have hp₁ : (enc.size x + 1) ^ e₁ ≤ (enc.size x + 1) ^ max e₁ e₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hp₂ : (enc.size x + 1) ^ e₂ ≤ (enc.size x + 1) ^ max e₁ e₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have a₁ := h₁ x
  have a₂ := h₂ x
  simp only [budgetProgram_run, List.length_replicate] at a₁ a₂ ⊢
  constructor
  · calc f x ≤ c₁ * (enc.size x + 1) ^ e₁ := a₁
      _ ≤ (c₁ + c₂) * (enc.size x + 1) ^ max e₁ e₂ :=
        Nat.mul_le_mul (Nat.le_add_right _ _) hp₁
  · calc g x ≤ c₂ * (enc.size x + 1) ^ e₂ := a₂
      _ ≤ (c₁ + c₂) * (enc.size x + 1) ^ max e₁ e₂ :=
        Nat.mul_le_mul (Nat.le_add_left _ _) hp₂

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (oP : Program ((((MacroState × SymPlGH.Record.Direct.Expr) × ℕ) × (ℕ × ℕ)) × List Unit) KeySLP OwnInB
    keySLPBits)

/-- **The owners of the respelled terminal state of the route are typed for their circles** (Lemma 14.34):
they read their own addresses typed by the labels of their ports, their tables continue their letters, and every table
continues every letter at most once. -/
alias routeRespell_circleTyped := SymPlGH.Record.Direct.StrandProg.routeOwner_circleTyped

/-- **The program of the keys gives the keys of the recipe words at the respelled terminal state of the route**
(Lemma 14.34): from the program of the nodes of an owner and a bound covering the circles cut with no rail. -/
theorem routeKeyWordBP_ok {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) noRail)
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn (respellState p).1.1 r →
      r.CircleTyped (respellState p).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) →
      I.count (respellState p).1.1 r ≤ D.length → oP.run ((((respellState p, r), pb), (n, R)), D) =
        ownerNodesD n R (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) TP
          (respellState p) pb r)
    {B : List Unit} (hB : (circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) noRail
          (respellState p)).length ≤ B.length) :
    KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
      ((keyWordBP oP).run (B, respellState p)) :=
  keyWordBP_ok oP TP I hO (route_seg_facts X hT hprobes typed hlabels)
    (routeRespell_circleTyped X hT hprobes typed hlabels) hB

/-- **The copies of the program of the keys at the respelled terminal state of the route are at most the letters keyed
by their own copies** (Lemma 14.34). -/
theorem routeKeyWordBP_budget {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (TP : TablePieces (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)))
    (I : OrbitIds (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) noRail)
    (hO : ∀ (r : SymPlGH.Record.Direct.Expr) (pb n R : ℕ) (D : List Unit), AddrsIn (respellState p).1.1 r →
      r.CircleTyped (respellState p).1.1 (routeTableSide X).NT.listOne
        (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) →
      I.count (respellState p).1.1 r ≤ D.length → oP.run ((((respellState p, r), pb), (n, R)), D) =
        ownerNodesD n R (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
          (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) TP
          (respellState p) pb r)
    {B : List Unit} (hB : (circleCuts (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) noRail
          (respellState p)).length ≤ B.length) :
    (((keyWordBP oP).run (B, respellState p)).2.1.map fun r => r.2.2).sum ≤
      (repLetters (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
          (respellState p)).length :=
  keyWordBP_budget oP TP I hO (route_seg_facts X hT hprobes typed hlabels)
    (routeRespell_circleTyped X hT hprobes typed hlabels) hB

end Route

end SymPlGH.Record.Direct.OrbitKeys
