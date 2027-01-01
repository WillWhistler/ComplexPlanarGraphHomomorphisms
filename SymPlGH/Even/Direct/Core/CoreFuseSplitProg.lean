module

public import SymPlGH.Even.Direct.Core.CoreFuseProgBasic

/-!
# The two searches of the elimination on nodes with any payload

Lemma 14.23: the greedy elimination finds the first port of the rows whose
other end lies at another node (`fuseSplit`) and otherwise the first port whose other end follows it at its node
(`capSplit`). The searches read the rows only, so they are programs on nodes with a payload of any encoding
(`fuseSplitGP`, `capSplitGP`), as the searches of the compiled elimination are on nodes with tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB ifProgram ifProgram_run optCase optCase_run matePort matePort_run memRow
  memRow_run extractFirstProgram extractFirstProgram_run findProgram findProgram_run adjacentProgram
  adjacentProgram_run)

variable {S : Type} (eS : BitEncoding S) (dS : S)

/-- The encoding of a node with a payload. -/
abbrev gNodeB : BitEncoding (List (ℕ × Bool) × S) := prodBitEncoding RB eS

/-- The encoding of a list of nodes with payloads. -/
abbrev gNodesB : BitEncoding (List (List (ℕ × Bool) × S)) := listBitEncoding (gNodeB eS)

/-- `(x, p) ↦ p ∈ x.1`. -/
def nodeHasGP : Program ((List (ℕ × Bool) × S) × (ℕ × Bool)) Bool (prodBitEncoding (gNodeB eS) PB) BB :=
  memRow.comp ((projectSecond (gNodeB eS) PB).fanout ((projectFirst RB eS).comp (projectFirst (gNodeB eS) PB)))

/-- Running the program `nodeHasGP eS` on `(x, p)` returns `decide (p ∈ x.1)`. -/
@[simp] theorem nodeHasGP_run (x : List (ℕ × Bool) × S) (p : ℕ × Bool) :
    (nodeHasGP eS).run (x, p) = decide (p ∈ x.1) := by
  simp [nodeHasGP, projectFirst_run, projectSecond_run]

/-- The first node containing a port, and the other nodes. -/
def extractHasGP : Program (List (List (ℕ × Bool) × S) × (ℕ × Bool)) (Option ((List (ℕ × Bool) × S) ×
    List (List (ℕ × Bool) × S))) (prodBitEncoding (gNodesB eS) PB)
    (optionBitEncoding (prodBitEncoding (gNodeB eS) (gNodesB eS))) :=
  extractFirstProgram (nodeHasGP eS) ([], dS)

/-- Running the program `extractHasGP eS dS` on `(l, p)` returns `extractFirst (fun x => decide (p ∈
x.1)) l`. -/
@[simp] theorem extractHasGP_run (l : List (List (ℕ × Bool) × S)) (p : ℕ × Bool) :
    (extractHasGP eS dS).run (l, p) = extractFirst (fun x => decide (p ∈ x.1)) l := by
  simp [extractHasGP]

/-- The predicate of a fusion at a port. -/
def fusePredGP : Program ((ℕ × Bool) × List (List (ℕ × Bool) × S)) Bool (prodBitEncoding PB (gNodesB eS)) BB :=
  optCase ((extractHasGP eS dS).comp ((projectSecond PB (gNodesB eS)).fanout (projectFirst PB (gNodesB eS))))
    (([], dS), [])
    ((optionIsSome (prodBitEncoding (gNodeB eS) (gNodesB eS))).comp ((extractFirstProgram (nodeHasGP eS) ([], dS)).comp
      (((projectSecond (gNodeB eS) (gNodesB eS)).comp (projectFirst (prodBitEncoding (gNodeB eS) (gNodesB eS))
        (prodBitEncoding PB (gNodesB eS)))).fanout
        (matePort.comp ((projectFirst PB (gNodesB eS)).comp
          (projectSecond (prodBitEncoding (gNodeB eS) (gNodesB eS)) (prodBitEncoding PB (gNodesB eS))))))))
    (constant _ BB false)

/-- Running the program `fusePredGP eS dS` on `(p, l)` returns `fusePred l p`. -/
@[simp] theorem fusePredGP_run (p : ℕ × Bool) (l : List (List (ℕ × Bool) × S)) :
    (fusePredGP eS dS).run (p, l) = fusePred l p := by
  rw [fusePredGP, optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHasGP_run]
  unfold fusePred
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => simp [constant_run]
  | some q => simp [optionIsSome_run]

/-- The ports of all nodes. -/
def portsOfGP : Program (List (List (ℕ × Bool) × S)) (List (ℕ × Bool)) (gNodesB eS) RB :=
  (flattenFramedList PB).comp (mapFramedList (projectFirst RB eS))

/-- Running the program `portsOfGP eS` on `l` returns `l.flatMap Prod.fst`. -/
@[simp] theorem portsOfGP_run (l : List (List (ℕ × Bool) × S)) : (portsOfGP eS).run l = l.flatMap Prod.fst := by
  simp only [portsOfGP, Program.comp_run, flattenFramedList_run, mapFramedList_run]
  rfl

/-- **The search of a fusion** (`fuseSplit`). -/
def fuseSplitGP : Program (List (List (ℕ × Bool) × S)) (Option ((ℕ × Bool) × (List (ℕ × Bool) × S) ×
    (List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S))) (gNodesB eS)
    (optionBitEncoding (prodBitEncoding PB (prodBitEncoding (gNodeB eS) (prodBitEncoding (gNodeB eS)
      (gNodesB eS))))) :=
  let NodeB := gNodeB eS
  let nodesB := gNodesB eS
  let I2 := prodBitEncoding PB nodesB
  let found : Program (List (List (ℕ × Bool) × S)) (Option (ℕ × Bool)) nodesB (optionBitEncoding PB) :=
    (findProgram (fusePredGP eS dS)).comp ((portsOfGP eS).fanout (Program.identity nodesB))
  let first : Program ((ℕ × Bool) × List (List (ℕ × Bool) × S)) (Option ((List (ℕ × Bool) × S) ×
      List (List (ℕ × Bool) × S))) I2 (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    (extractHasGP eS dS).comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))
  let I3 := prodBitEncoding (prodBitEncoding NodeB nodesB) I2
  let second : Program (((List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S)) ×
      ((ℕ × Bool) × List (List (ℕ × Bool) × S))) (Option ((List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S))) I3
      (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    (extractHasGP eS dS).comp (((projectSecond NodeB nodesB).comp
      (projectFirst (prodBitEncoding NodeB nodesB) I2)).fanout
      (matePort.comp ((projectFirst PB nodesB).comp (projectSecond (prodBitEncoding NodeB nodesB) I2))))
  let I4 := prodBitEncoding (prodBitEncoding NodeB nodesB) I3
  let OB := prodBitEncoding PB (prodBitEncoding NodeB (prodBitEncoding NodeB nodesB))
  let assemble : Program (((List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S)) ×
      (((List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S)) × ((ℕ × Bool) × List (List (ℕ × Bool) × S))))
      (Option ((ℕ × Bool) × (List (ℕ × Bool) × S) × (List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S))) I4
      (optionBitEncoding OB) :=
    (optionSome OB).comp
      (((projectFirst PB nodesB).comp ((projectSecond (prodBitEncoding NodeB nodesB) I2).comp
          (projectSecond (prodBitEncoding NodeB nodesB) I3))).fanout
        (((projectFirst NodeB nodesB).comp ((projectFirst (prodBitEncoding NodeB nodesB) I2).comp
            (projectSecond (prodBitEncoding NodeB nodesB) I3))).fanout
          (((projectFirst NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) I3)).fanout
            ((projectSecond NodeB nodesB).comp (projectFirst (prodBitEncoding NodeB nodesB) I3)))))
  optCase found (0, false)
    (optCase first (([], dS), []) (optCase second (([], dS), []) assemble (constant _ _ none)) (constant _ _ none))
    (constant _ _ none)

/-- Running the program `fuseSplitGP eS dS` on `l` returns `fuseSplit l`. -/
theorem fuseSplitGP_run (l : List (List (ℕ × Bool) × S)) : (fuseSplitGP eS dS).run l = fuseSplit l := by
  simp only [fuseSplitGP]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, Program.identity_run, findProgram_run, fusePredGP_run,
    portsOfGP_run]
  unfold fuseSplit
  cases (l.flatMap Prod.fst).find? (fusePred l) with
  | none => simp [constant_run]
  | some p =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHasGP_run]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => simp [constant_run]
    | some q =>
      simp only
      rw [optCase_run]
      simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHasGP_run,
        matePort_run]
      cases extractFirst (fun x => decide (mate p ∈ x.1)) q.2 with
      | none => simp [constant_run]
      | some r => simp

/-- The predicate of a cap at a port. -/
def capPredGP : Program ((ℕ × Bool) × List (List (ℕ × Bool) × S)) Bool (prodBitEncoding PB (gNodesB eS)) BB :=
  optCase ((extractHasGP eS dS).comp ((projectSecond PB (gNodesB eS)).fanout (projectFirst PB (gNodesB eS))))
    (([], dS), [])
    (adjacentProgram.comp
      (((projectFirst RB eS).comp ((projectFirst (gNodeB eS) (gNodesB eS)).comp
          (projectFirst (prodBitEncoding (gNodeB eS) (gNodesB eS)) (prodBitEncoding PB (gNodesB eS))))).fanout
        ((projectFirst PB (gNodesB eS)).comp (projectSecond (prodBitEncoding (gNodeB eS) (gNodesB eS))
          (prodBitEncoding PB (gNodesB eS))))))
    (constant _ BB false)

/-- Running the program `capPredGP eS dS` on `(p, l)` returns `capPred l p`. -/
@[simp] theorem capPredGP_run (p : ℕ × Bool) (l : List (List (ℕ × Bool) × S)) :
    (capPredGP eS dS).run (p, l) = capPred l p := by
  rw [capPredGP, optCase_run]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHasGP_run]
  unfold capPred
  cases extractFirst (fun x => decide (p ∈ x.1)) l with
  | none => simp [constant_run]
  | some q => simp

/-- **The search of a cap** (`capSplit`). -/
def capSplitGP : Program (List (List (ℕ × Bool) × S)) (Option ((ℕ × Bool) × (List (ℕ × Bool) × S) ×
    List (List (ℕ × Bool) × S))) (gNodesB eS)
    (optionBitEncoding (prodBitEncoding PB (prodBitEncoding (gNodeB eS) (gNodesB eS)))) :=
  let NodeB := gNodeB eS
  let nodesB := gNodesB eS
  let I2 := prodBitEncoding PB nodesB
  let found : Program (List (List (ℕ × Bool) × S)) (Option (ℕ × Bool)) nodesB (optionBitEncoding PB) :=
    (findProgram (capPredGP eS dS)).comp ((portsOfGP eS).fanout (Program.identity nodesB))
  let first : Program ((ℕ × Bool) × List (List (ℕ × Bool) × S)) (Option ((List (ℕ × Bool) × S) ×
      List (List (ℕ × Bool) × S))) I2 (optionBitEncoding (prodBitEncoding NodeB nodesB)) :=
    (extractHasGP eS dS).comp ((projectSecond PB nodesB).fanout (projectFirst PB nodesB))
  let I3 := prodBitEncoding (prodBitEncoding NodeB nodesB) I2
  let OB := prodBitEncoding PB (prodBitEncoding NodeB nodesB)
  let assemble : Program (((List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S)) ×
      ((ℕ × Bool) × List (List (ℕ × Bool) × S)))
      (Option ((ℕ × Bool) × (List (ℕ × Bool) × S) × List (List (ℕ × Bool) × S))) I3 (optionBitEncoding OB) :=
    (optionSome OB).comp
      (((projectFirst PB nodesB).comp (projectSecond (prodBitEncoding NodeB nodesB) I2)).fanout
        (projectFirst (prodBitEncoding NodeB nodesB) I2))
  optCase found (0, false) (optCase first (([], dS), []) assemble (constant _ _ none)) (constant _ _ none)

/-- Running the program `capSplitGP eS dS` on `l` returns `capSplit l`. -/
theorem capSplitGP_run (l : List (List (ℕ × Bool) × S)) : (capSplitGP eS dS).run l = capSplit l := by
  simp only [capSplitGP]
  rw [optCase_run]
  simp only [Program.comp_run, Program.fanout_run, Program.identity_run, findProgram_run, capPredGP_run,
    portsOfGP_run]
  unfold capSplit
  cases (l.flatMap Prod.fst).find? (capPred l) with
  | none => simp [constant_run]
  | some p =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, extractHasGP_run]
    cases extractFirst (fun x => decide (p ∈ x.1)) l with
    | none => simp [constant_run]
    | some q => simp

end SymPlGH.Record.Direct.CoreProg
