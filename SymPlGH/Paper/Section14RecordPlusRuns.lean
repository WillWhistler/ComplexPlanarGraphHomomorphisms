module

public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordP1Counts
public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# The runs of the expansion `D⁺` (Section 14.10, 'Runs and ribbons')

The runs of a compressed expression are those of `Section14RecordPlusRunsGraph` (`RunLinked`).

The legs of the local tensors of a record are named by triples `(i, j, o)`: the node `i` of the expressions, the local
tensor `j` of its expansion, the leg `o` (the source legs, then the target legs), as `Record.plusWith` names them.
`Record.plusTagged` is the expansion with a marker on every leg (`legTag`: a crossing of the dual leaf of the letter
of the leg with itself, labelled by the code `legCode i j o` of the leg, a form that the expansion uses nowhere
else). The legs of a run are the markers on it. A leg is **auxiliary** when its letter is no colour letter.

* `Record.legLeaving`, `Record.legAux`: the orientation and the letter of a leg, from the words of its local tensor
  read off the node (`Record.legWords`, with the expansion).
* `Record.runStarts Cat K r`: the auxiliary legs at which the wire leaves its local tensor, where its run starts.
* `Record.legLeaf Cat r i j o`: the leaf letter of the program that a leg carries, traced down the program.
* `Record.RunEnd`, `Record.AuxEnd`, `Record.RunStart`: the ends of the runs (the markers of the legs), the auxiliary
  ones, and the starts.
* `Record.RunsArcs Cat K r`: no leg carries two markers (no wire is copied), every run of the expansion has exactly two
  ends (an arc), and a run with an auxiliary end has exactly one start.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## The expansion with a marker on every leg -/

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The code of a leg** `(i, j, o)`. -/
def legCode (i j o : ℕ) : ℕ := Nat.pair i (Nat.pair j o)

/-- The leg of a code. -/
def legOfCode (m : ℕ) : ℕ × ℕ × ℕ := ((Nat.unpair m).1, (Nat.unpair (Nat.unpair m).2).1, (Nat.unpair (Nat.unpair m).2).2)

theorem legOfCode_legCode (i j o : ℕ) : legOfCode (legCode i j o) = (i, j, o) := by
  simp [legOfCode, legCode]

/-- **The marker on a leg**: the crossing of the dual leaf of its letter with itself, labelled by the code of the
leg. -/
def PlusCatalogue.legTag (i j o : ℕ) (a : Letter) : CExpr P.R.signature :=
  .table (legCode i j o) (Cat.leafAddr ws a, true) (Cat.leafAddr ws a, true)

variable (K : RecordKit)

/-- **The expansion of a record with a marker on every leg.** -/
def Record.plusTagged (r : Record) : WordProgram × CExpr P.R.signature :=
  Record.plusWithG Cat (Cat.legTag r.program) K r

/-! ## The legs of the runs -/

/-- The colour letters of the catalogue. -/
def PlusCatalogue.IsColour (a : Letter) : Prop := a.1 = (Cat.colour false).1 ∨ a.1 = (Cat.colour true).1

/-- **A marker of the expansion is auxiliary** when the letter of its leg is no colour letter. -/
def Record.AuxMarker (r : Record) (e : ℕ × ℕ × (ℕ × Bool)) : Prop :=
  ∀ a ∈ portWordAt (Record.plusTagged Cat K r).1 e.2.2, ¬ Cat.IsColour a

/-- **Two markers on one run** of the expansion. -/
def Record.MarkerLinked (r : Record) (e e' : ℕ × ℕ × (ℕ × Bool)) : Prop :=
  RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (e.1, 0) (e'.1, 0)

/-- The lexicographic order of legs. -/
def legLE (t t' : ℕ × ℕ × ℕ) : Prop :=
  t.1 < t'.1 ∨ (t.1 = t'.1 ∧ (t.2.1 < t'.2.1 ∨ (t.2.1 = t'.2.1 ∧ t.2.2 ≤ t'.2.2)))

/-! ## The leaf letter that a leg carries -/

/-- The number of letters of the datum of the string of a node. -/
def PlusCatalogue.flatLen (ws : WordProgram) (q : ℕ) : ℕ := (Cat.flatW (ws.word q)).length

/-- **The leaf letter at the letter `k` of the datum of the string of the node `n`**: found down the concatenations
and duals of the program (`fuel` steps); `(q, p)`: the letter `p` of the leaf `q`. -/
def PlusCatalogue.traceLeaf (ws : WordProgram) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, n, k =>
      match ws.getD n .empty with
      | .letter _ _ => some (n, k)
      | .cat a b => if k < Cat.flatLen ws a then (if a < n then PlusCatalogue.traceLeaf ws fuel a k else none)
          else (if b < n then PlusCatalogue.traceLeaf ws fuel b (k - Cat.flatLen ws a) else none)
      | .dual a => if a < n then PlusCatalogue.traceLeaf ws fuel a (Cat.flatLen ws a - 1 - k) else none
      | .empty => none

/-- The leaf letter at the letter `k` of the string of a list of nodes. -/
def PlusCatalogue.traceList (ws : WordProgram) : List ℕ → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | n :: rest, k => if k < Cat.flatLen ws n then Cat.traceLeaf ws (n + 1) n k
      else PlusCatalogue.traceList ws rest (k - Cat.flatLen ws n)

/-- The leaf letter at the letter `k` of a word of a map of the system on the string of the node `p` and displacement
wires, the node standing first (`first`) or last; `none` at the displacement wires. -/
def PlusCatalogue.traceKit (ws : WordProgram) (p : ℕ) (first : Bool) (w : Word) (k : ℕ) : Option (ℕ × ℕ) :=
  if first then (if k < Cat.flatLen ws p then Cat.traceLeaf ws (p + 1) p k else none)
  else (if (Cat.flatW w).length - Cat.flatLen ws p ≤ k ∧ k < (Cat.flatW w).length then
    Cat.traceLeaf ws (p + 1) p (k - ((Cat.flatW w).length - Cat.flatLen ws p)) else none)

/-- **The leaf letter that the leg `o` of the local tensor `j` of the node `i` carries** (`none` for a colour leg and
for a displacement wire of a map of the system): the letter of a string of the program at the leg, traced down to a
leaf. -/
def Record.legLeaf (r : Record) (i j o : ℕ) : Option (ℕ × ℕ) :=
  match r.exprs.getD i (.cup 0) with
  | .fixed _ s g | .fixedMap _ s g =>
      if j = 0 then
        (if o < (Cat.flatW (legWord r.program s)).length then Cat.traceList r.program s o
          else Cat.traceList r.program g (o - (Cat.flatW (legWord r.program s)).length))
      else none
  | .detached t _ =>
      match ((RTree.readoutLegs r.program t 2).1.find? fun jp => jp.1 = j) with
      | some jp => if 1 ≤ o then Cat.traceLeaf r.program (jp.2 + 1) jp.2 (Cat.flatLen r.program jp.2 - o) else none
      | none => none
  | _ => none

/-- The leaf letter of the leg of a marker. -/
def Record.markerLeaf (r : Record) (e : ℕ × ℕ × (ℕ × Bool)) : Option (ℕ × ℕ) :=
  Record.legLeaf Cat r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2

/-! ## The orientation of a leg, and the starts of the runs -/

/-- The letter at the leg `o` of the local tensor `j` of the node `i` (the legs of the source first). -/
def Record.legLetter (r : Record) (i j o : ℕ) : Option Letter :=
  (Record.legWords Cat K r i j).bind fun uv => (uv.1 ++ uv.2)[o]?

/-- **The wire leaves the local tensor at the leg**: a target leg with a letter read forwards, or a source leg with a
letter read as its dual. -/
def Record.legLeaving (r : Record) (i j o : ℕ) : Bool :=
  match Record.legWords Cat K r i j with
  | some uv => if o < uv.1.length then ((uv.1 ++ uv.2).getD o (0, false)).2
      else !((uv.1 ++ uv.2).getD o (0, false)).2
  | none => false

/-- A colour letter, as a test. -/
def PlusCatalogue.isColour (a : Letter) : Bool := a.1 == (Cat.colour false).1 || a.1 == (Cat.colour true).1

/-- **An auxiliary leg**: its letter is no colour letter. -/
def Record.legAux (r : Record) (i j o : ℕ) : Bool :=
  match Record.legLetter Cat K r i j o with
  | some a => !Cat.isColour a
  | none => false

/-- **The starts of the runs** (one end per run): the auxiliary legs at which the wire leaves its local tensor, the
end at which its run starts. -/
def Record.runStarts (r : Record) (i j o : ℕ) : Bool := Record.legLeaving Cat K r i j o && Record.legAux Cat K r i j o

/-- The leg of a marker is auxiliary. -/
def Record.markerAux (r : Record) (e : ℕ × ℕ × (ℕ × Bool)) : Bool :=
  Record.legAux Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2

/-- **An end of a run of the expansion**: a leg of a local tensor, at its marker. -/
def Record.RunEnd (r : Record) (y : ℕ × ℕ) : Prop :=
  ∃ e ∈ markers (Record.plusTagged Cat K r).2, y = (e.1, 0)

/-- **An auxiliary end**: a marker of an auxiliary leg. -/
def Record.AuxEnd (r : Record) (y : ℕ × ℕ) : Prop :=
  ∃ e ∈ markers (Record.plusTagged Cat K r).2, y = (e.1, 0) ∧ Record.markerAux Cat K r e = true

/-- **A start of a run**: a marker of a leg that `Record.runStarts` names. -/
def Record.RunStart (r : Record) (y : ℕ × ℕ) : Prop :=
  ∃ e ∈ markers (Record.plusTagged Cat K r).2, y = (e.1, 0) ∧
    Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true

/-- **No run of the expansion is closed, no wire is copied, and every auxiliary run starts once** (Lemma 14.40,
(RN1)): no leg carries two markers; every letter of the expansion lies on a run with exactly two ends; and a run with
an auxiliary end has exactly one start. -/
def Record.RunsArcs (r : Record) : Prop :=
  (∀ e ∈ markers (Record.plusTagged Cat K r).2,
    ∀ e' ∈ markers (Record.plusTagged Cat K r).2, e.2.1 = e'.2.1 → e = e') ∧
  (∀ x, RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x →
    ∃ a b, a ≠ b ∧ Record.RunEnd Cat K r a ∧ Record.RunEnd Cat K r b ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a ∧
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x b ∧
      ∀ c, Record.RunEnd Cat K r c → RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x c →
        c = a ∨ c = b) ∧
  (∀ x, RunLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x →
    (∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a) →
    ∃! a, Record.RunStart Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x a)

mutual
/-- The crossings of a tree: key and node. -/
def RTree.crossingsKN : RTree → List (ℕ × ℕ)
  | .equality cs => cs.crossingsKN
  | .crossing key p _ c => (key, p) :: c.crossingsKN
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The crossings of a forest: key and node. -/
def RForest.crossingsKN : RForest → List (ℕ × ℕ)
  | .nil => []
  | .cons t rest => t.crossingsKN ++ rest.crossingsKN
end

mutual
/-- The readout leaves of a tree: key, node and number of absorbed crossings. -/
def RTree.readoutsKND : RTree → List (ℕ × ℕ × ℕ)
  | .equality cs => cs.readoutsKND
  | .crossing _ _ _ c => c.readoutsKND
  | .readout key _ p d => [(key, p, d)]
  | .corner _ => []

/-- The readout leaves of a forest: key, node and number of absorbed crossings. -/
def RForest.readoutsKND : RForest → List (ℕ × ℕ × ℕ)
  | .nil => []
  | .cons t rest => t.readoutsKND ++ rest.readoutsKND
end

/-- The crossings of the trees of a record: key and node. -/
def Record.crossingItems (r : Record) : List (ℕ × ℕ) := r.trees.flatMap RTree.crossingsKN

mutual
/-- The crossings of a tree: key and whether the passage is inverse. -/
def RTree.crossingsKI : RTree → List (ℕ × Bool)
  | .equality cs => cs.crossingsKI
  | .crossing key _ inv c => (key, inv) :: c.crossingsKI
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The crossings of a forest: key and whether the passage is inverse. -/
def RForest.crossingsKI : RForest → List (ℕ × Bool)
  | .nil => []
  | .cons t rest => t.crossingsKI ++ rest.crossingsKI
end

/-- The crossings of the trees of a record: key and whether the passage is inverse. -/
def Record.crossingInvs (r : Record) : List (ℕ × Bool) := r.trees.flatMap RTree.crossingsKI

/-- **The side of an item reads the dual of the string of its node**: the near side of a crossing by the passage
(`W^∨` for `W` the string of its node) and the far side of a crossing by the inverse passage. -/
def Record.sideDual (r : Record) (κ c : ℕ) : Bool :=
  match c, (Record.crossingInvs r).lookup κ with
  | 0, some inv => !inv
  | 1, some inv => inv
  | _, _ => false

/-- The readout leaves of the trees of a record: key, node and number of absorbed crossings. -/
def Record.readoutItems (r : Record) : List (ℕ × ℕ × ℕ) := r.trees.flatMap RTree.readoutsKND

/-- **The node `q` of a program lies below the node `p`**: `p` itself, or below a child of `p` (a part of a
concatenation, the node of a dual). -/
inductive ProgReach (ws : WordProgram) : ℕ → ℕ → Prop
  | refl (p : ℕ) : ProgReach ws p p
  | catL {p a b q : ℕ} : ws.getD p .empty = .cat a b → ProgReach ws a q → ProgReach ws p q
  | catR {p a b q : ℕ} : ws.getD p .empty = .cat a b → ProgReach ws b q → ProgReach ws p q
  | dual {p a q : ℕ} : ws.getD p .empty = .dual a → ProgReach ws a q → ProgReach ws p q

/-- **The nodes of the items of a record**: the nodes of the items of the readings, of the crossings and of the
readout leaves of the trees. -/
def Record.itemNodes (r : Record) : List ℕ :=
  r.allItems.map RItem.node ++ (Record.crossingItems r).map Prod.snd ++ (Record.readoutItems r).map fun x => x.2.1

/-- **The nodes of the program that a node of the expressions uses as the port of a leaf**: the node of a closing,
of a cup, of a placed cup, of an identity and of a transport. -/
def ENode.portRoots : ENode → List ℕ
  | .close _ _ p => [p]
  | .cup p => [p]
  | .placeCup p _ _ => [p]
  | .ident p => [p]
  | .transport p _ _ => [p]
  | _ => []

/-- **The node `q` lies below no node that the expressions use as a port.** -/
def Record.PortFree (r : Record) (q : ℕ) : Prop :=
  ∀ p ∈ r.exprs.flatMap ENode.portRoots, ¬ ProgReach r.program p q

/-- **A shared leaf of the program**: a leaf whose letter is a letter of a bank of the kit (the type of a
displacement wire), that lies below no node used as a port by the expressions, and below the node of no item of a
reading, no crossing and no readout leaf: a leaf written once for all the wires of its type, used only in the maps of
the base-vector forms. -/
def Record.SharedLeaf (r : Record) (q : ℕ) : Prop :=
  (∃ c o, r.program.getD q .empty = .letter c o ∧ (∃ s, K.bank s (c, o)) ∧ Record.PortFree r q) ∧
    ∀ p ∈ Record.itemNodes r, ¬ ProgReach r.program p q

/-- **The ribbons** (Lemma 14.40, (RN3)): for every node `q` of the program of the record other than a shared leaf and
every letter `p` of its string, the letters at which `p` stands at the occurrences of `q` in the expansion lie on one
run. -/
def Record.Ribbons (r : Record) : Prop :=
  ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → ∀ p x y,
    OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p x →
    OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p y →
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y

/-- **A leaf of the program is used for one wire only** (Lemma 14.39(a)): when an occurrence of the
letter `p` of the leaf `q` and an occurrence of the letter `p'` of the leaf `q'` of the program lie on one run, the
leaves and the letters are the same (shared leaves excepted). -/
def Record.LeafWires (r : Record) : Prop :=
  ∀ q < r.program.length, ∀ q' < r.program.length,
    (∃ c o, r.program.getD q .empty = .letter c o) → (∃ c o, r.program.getD q' .empty = .letter c o) →
    ¬ Record.SharedLeaf K r q → ¬ Record.SharedLeaf K r q' →
    ∀ p p' x y,
      OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p x →
      OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q') p' y →
      RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 x y → q = q' ∧ p = p'

/-- **A shared leaf does not occur** (closed form): no letter of the expansion is an occurrence of a letter of
a shared leaf of the program. -/
def Record.LegWiresC (r : Record) : Prop :=
  ∀ q < r.program.length, Record.SharedLeaf K r q → ∀ p x,
    ¬ OccLetter (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) p x

end SymPlGH.Paper.Section14Record
