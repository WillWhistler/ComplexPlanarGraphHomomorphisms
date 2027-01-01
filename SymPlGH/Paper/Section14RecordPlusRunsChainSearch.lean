module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanNbrs
public import SymPlGH.Paper.Section14RecordPlusRunsChainReaders
public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds
public import SymPlGH.Paper.Section14RecordPlusRunsChainResidual
public import SymPlGH.Paper.Section14RecordPlusRunsChainWalk

/-!
# The search for the starts of the chains of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

The executable search for the public starts of the expansion `D⁺` and the chains from them: the steps of a chain from
the start of a run (`StartStep`); the seeds and the search from them (`seedWalk`); the search for the start of the
ribbon of a letter node (`Record.startWalk`) and for a letter (`Record.letterWalk`); the reader after a transport
(`Record.bankWalk`) and the normalised start (`Record.normStart`), with its label (`Record.startLabel`); the starts of
the ribbons (`Record.startSeed`) and of the leaves of their own of the word nodes (`Record.extraSeed`). Every test is
decidable and every walk is bounded by its fuel. The specifications are proved in the files of the chains of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A step of a chain from the start of a run**: a step of a chain of letters, the traversal of the ribbon of a
flattened node `X` at its letter `p`, from its first end to its last (`dir`) or back, or the passage through the reader
or the free selection of one letter at the leaf `o`, from its target letter to its source letter. -/
inductive StartStep
  | step (st : FlowStep) (dir : Bool)
  | ribbon (X p : ℕ) (dir : Bool)
  | read (o : ℕ)
  deriving DecidableEq

/-! ## The search -/

section Search

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

/-- **The seeds at a leaf**: the start `x₀`, the letter `prev` the walk leaves behind, the letter `cur` it starts from,
and the steps from `x₀` to `cur`. The list `free` holds the leaves of the free selections. -/
def leafSeeds (free : List ℕ) : ℕ × CExpr R₀.signature → List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List StartStep)
  | (o, .read _) => [((o, 1), (o, 0), (o, 1), []), ((o, 1), (o, 1), (o, 0), [.read o])]
  | (o, .select [_]) => ((o, 1), (o, 0), (o, 1), []) ::
      (if o ∈ free then [((o, 1), (o, 1), (o, 0), [.read o])] else [])
  | (o, .table _ s _) => if s.2 = false then
      [((o, (portWordAt ws s).length), (o, tableCont ws s (portWordAt ws s).length 0),
        (o, (portWordAt ws s).length), [])] else []
  | _ => []

/-- **The seeds of an expression**, in the order of its leaves. -/
def seedsOf (c : CExpr R₀.signature) : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List StartStep) :=
  (leavesFrom c 0).flatMap (leafSeeds ws ((freeSelects c 0).map Prod.fst))

/-- **The listed neighbours of a letter**, with the steps to them. -/
def walkNbrs (c : CExpr R₀.signature) (x : ℕ × ℕ) : List ((ℕ × ℕ) × StartStep) :=
  (spanNbrs ws c x).map fun e => (e.1, match e.2 with
    | some p => StartStep.step p.1 p.2
    | none => StartStep.read x.1)

/-- **The search from the seeds**: the first seed from which the walk reaches a letter where `stop` answers, with the
steps from the seed. -/
def seedWalk (c : CExpr R₀.signature) (stop : ℕ × ℕ → Option (List StartStep)) (fuel : ℕ) :
    Option ((ℕ × ℕ) × List StartStep) :=
  (seedsOf ws c).findSome? fun sd =>
    (degWalk (walkNbrs ws c) stop fuel sd.2.1 sd.2.2.1).map fun ls => (sd.1, sd.2.2.2 ++ ls)

end Search

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The expansion `D⁺` of a record**, read at the starts of its runs. -/
abbrev Record.plusD (r : Record) : CExpr P.R.signature := (Record.plusWith Cat (Record.runStarts Cat K r) K r).2

/-- **A leaf of a spelling**: a letter node of the flattened program. -/
def Record.isLetterNode (r : Record) (X : ℕ) : Bool :=
  match (Record.tws Cat K r).getD X .empty with
  | .letter _ _ => true
  | _ => false

variable (r : Record)

/-- **The stopping test at a letter.** -/
def stopAt (x : ℕ × ℕ) (v : ℕ × ℕ) : Option (List StartStep) := if v = x then some [] else none

/-! ## The search -/

/-- **The stopping test of the search for the start of the ribbon of `ℓ`**: at the letter of its first end, and at
the letter of its last end with the traversal of the ribbon backwards. -/
def Record.startStop (ℓ : ℕ) (C : Chain) (v : ℕ × ℕ) : Option (List StartStep) :=
  if v = blockLetter (Record.tws Cat K r) ℓ C.2.1 0 then some []
  else if v = blockLetter (Record.tws Cat K r) ℓ C.2.2 0 then some [.ribbon ℓ 0 false] else none

/-- **The fuel of the search**: the number of residual letters of `D⁺`, and two. -/
def Record.startFuel : ℕ :=
  (resLetters (Record.tws Cat K r) (Cat.n0 r.program) (Record.plusD Cat K r)).length + 2

/-- **The search for the start of the ribbon of `ℓ`.** -/
def Record.startWalk (ℓ : ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (Record.chainOfF Cat K r ℓ).bind fun C =>
    seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (Record.startStop Cat K r ℓ C) (Record.startFuel Cat K r)

/-! ## The search -/

/-- **The two ends of the ribbon of `ℓ` as candidates**: the start of the ribbon, the end, and the chain from the start
to the end. -/
def Record.ribbonCands (ℓ : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ) × List StartStep) :=
  match Record.chainOfF Cat K r ℓ, Record.startWalk Cat K r ℓ with
  | some C, some (s, p) => [(s, blockLetter (Record.tws Cat K r) ℓ C.2.1 0, p),
      (s, blockLetter (Record.tws Cat K r) ℓ C.2.2 0, p ++ [.ribbon ℓ 0 true])]
  | _, _ => []

/-- **The candidates**: the ends of the ribbons of the letter nodes of the flattened prefix. -/
def Record.allCands : List ((ℕ × ℕ) × (ℕ × ℕ) × List StartStep) :=
  (List.range (Cat.n0 r.program)).flatMap fun ℓ =>
    if Record.isLetterNode Cat K r ℓ then Record.ribbonCands Cat K r ℓ else []

/-- **The walk to `x` from a candidate end**: at once when the end is `x`, otherwise from each first edge out of the
end. -/
def Record.fromCand (x : ℕ × ℕ) (cd : (ℕ × ℕ) × (ℕ × ℕ) × List StartStep) : Option ((ℕ × ℕ) × List StartStep) :=
  if cd.2.1 = x then some (cd.1, cd.2.2) else
    (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) cd.2.1).findSome? fun va =>
      (degWalk (walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r)) (stopAt x) (Record.startFuel Cat K r) cd.2.1
        va.1).map fun ls => (cd.1, cd.2.2 ++ va.2 :: ls)

/-- **The search for a letter.** -/
def Record.letterWalk (x : ℕ × ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (seedWalk (Record.tws Cat K r) (Record.plusD Cat K r) (stopAt x) (Record.startFuel Cat K r)).orElse fun _ =>
    (Record.allCands Cat K r).findSome? (Record.fromCand Cat K r x)

/-! ## The reader after a transport -/

/-- **A reader at the leaf `o`** of `D⁺`, as a test. -/
def Record.isReadAt (o : ℕ) : Bool :=
  match (leavesFrom (Record.plusD Cat K r) 0).find? (fun e => e.1 == o) with
  | some (_, .read _) => true
  | _ => false

/-- **The reader after a transport**: for the letter `(o, m)`, the reader at the leaf `o + 1` whose source letter is
joined to it by a band; its target letter and the chain from it to `(o, m)`. -/
def Record.bankWalk (o m : ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  if Record.isReadAt Cat K r (o + 1) then
    ((walkNbrs (Record.tws Cat K r) (Record.plusD Cat K r) (o + 1, 0)).find? (fun p => p.1 == (o, m))).map
      fun p => ((o + 1, 1), [.read (o + 1), p.2])
  else none

/-- **A start that carries a variable**, as a test. -/
def Record.isVarLetter (x : ℕ × ℕ) : Bool :=
  (varLetters (Record.plusD Cat K r) 0 0).any fun p => p.1 == x

/-- **The normalised start**: a start that carries a variable is kept; a cut start is replaced by the reader after its
transport. -/
def Record.normStart (w : (ℕ × ℕ) × List StartStep) : Option ((ℕ × ℕ) × List StartStep) :=
  if Record.isVarLetter Cat K r w.1 then some w
  else (Record.bankWalk Cat K r w.1.1 w.1.2).map fun b => (b.1, b.2 ++ w.2)

/-- **The label of a start**: the variable that its letter carries. -/
def Record.startLabel (x : ℕ × ℕ) : ℕ :=
  (((varLetters (Record.plusD Cat K r) 0 0).find? fun p => p.1 == x).map Prod.snd).getD 0

/-- **The start of the ribbon of a letter node `ℓ`**: the normalised start of its search, with its chain. -/
def Record.startWalkN (ℓ : ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (Record.startWalk Cat K r ℓ).bind (Record.normStart Cat K r)

/-- **The start of the ribbon of `ℓ`**, a letter that carries a variable. -/
def Record.startSeed (ℓ : ℕ) : Option (ℕ × ℕ) := (Record.startWalkN Cat K r ℓ).map Prod.fst

/-- **The chain from the start of the ribbon of `ℓ` to its first end.** -/
def Record.startSteps (ℓ : ℕ) : List StartStep := ((Record.startWalkN Cat K r ℓ).map Prod.snd).getD []

/-- **The start of the leaf of its own of a word node**: the reader after a table, the normalised search at a bend. -/
def Record.extraWalk (e : ℕ × ℕ × CExpr P.R.signature) : Option ((ℕ × ℕ) × List StartStep) :=
  match e.2.2 with
  | .table _ s _ => Record.bankWalk Cat K r e.2.1 (portWordAt (Record.tws Cat K r) s).length
  | _ => (Record.letterWalk Cat K r (e.2.1, 0)).bind (Record.normStart Cat K r)

/-- **The public start of the leaf of its own of a word node.** -/
def Record.extraSeed (e : ℕ × ℕ × CExpr P.R.signature) : Option (ℕ × ℕ) := (Record.extraWalk Cat K r e).map Prod.fst

/-- **The chain from the public start to the letter of the leaf of its own of a word node.** -/
def Record.extraSteps (e : ℕ × ℕ × CExpr P.R.signature) : List StartStep :=
  ((Record.extraWalk Cat K r e).map Prod.snd).getD []

/-- **The letter of the leaf of its own of a word node**: the first letter of the target of a table, the letter `0` of
any other leaf. -/
def Record.extraTarget (e : ℕ × ℕ × CExpr P.R.signature) : ℕ × ℕ :=
  (e.2.1, match e.2.2 with
    | .table _ s _ => (portWordAt (Record.tws Cat K r) s).length
    | _ => 0)

end Plus

end SymPlGH.Paper.Section14Record
