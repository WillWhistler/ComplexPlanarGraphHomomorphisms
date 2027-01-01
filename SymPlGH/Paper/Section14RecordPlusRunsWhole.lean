module

public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordDenotes
public import SymPlGH.Paper.Section14RecordP1Counts

/-!
# The runs of the diagram of a record (Lemma 14.40, for the diagram after every operation)

Lemma 14.40 is proved for the diagram of the entrance and for the diagram after each operation of the moves, with its
contents written out as in the definition of `D⁺`; there a run may also end, for the moment, at a readout leaf of a
tree of the diagram. This file gives the runs of that diagram, letter by letter in the letters of the datum.

* The **letters** (`WPos`): the letters `content f x` of the expansion with markers of the content of the face `f`
  (`Record.nodeTagged`), and the letters `side κ c k` of the items of the trees: the letter `k` of the near side
  (`c = 0`), of the far side (`c = 1`) of the crossing with key `κ`, or of the string of the readout leaf with key `κ`
  (`c = 2`), the string of the node of the item spelled out (`Record.itemLen`).
* The **joins** (`Record.WJoin`): the joins inside a content (`RunJoins`); a letter of the target of the content of a
  face and the letter of the reading of the face at its place (`Record.readingSlots`); the two sides of a crossing,
  the near side reading the dual of the string that the far side reads (the near letter `k` and the far letter
  `|W| - 1 - k`); and, in a readout leaf with absorbed crossings, the letter of the dual `X^∨` of an absorbed string
  and the letter of `X` that it is bent to (`Record.readoutPairs`).
* The **ends** (`Record.WEnd`): the markers of the contents (the legs of the local tensors), and the letters of the
  string of the listed readout of a readout leaf, inside all its absorbed strings; such a letter is auxiliary
  (`Record.WSideAux`) when it is no colour letter, and a start (`Record.WSideStart`) when the item reads it as a dual
  letter.
* The **occurrences** of a node `q` of the program (`Record.WOcc`): its occurrences in the contents (`OccLetter`) and
  at the items of the trees whose node contains it.

`PlusRunInvW Cat K r` (`Section14RecordPlusRunsInvW`): no leg carries two markers; every letter lies on a run with exactly two ends (an arc); a run
with an auxiliary leg starts at exactly one leg (`Record.runStarts`); the
occurrences of a node lie on one run for each letter (its ribbon); and two letters of leaves of the program on one run
are the same letter of the same leaf. At a closed record the diagram is the expansion `D⁺` of its content, and
`PlusRunInvW` is `Record.RunsArcs ∧ Record.Ribbons ∧ Record.LeafWires` (`plusRunInvW_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-! ## The contents and the items -/

/-- **The expansion with markers of the node `i`** of the expressions of a record. -/
def Record.nodeTagged (r : Record) (i : ℕ) : CExpr P.R.signature :=
  ((PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD i none).getD
    (.identity (Cat.emptyAddr r.program, false))

theorem plusTagged_snd (r : Record) : (Record.plusTagged Cat K r).2 = Record.nodeTagged Cat K r r.rootNode := rfl

/-- The content of the face `f` of a record. -/
def Record.faceContent (r : Record) (f : ℕ) : ℕ := (r.faces.getD f ([], [], 0)).2.2

/-- The number of letters of the datum of the string of a node of the program. -/
def Record.itemLen (r : Record) (q : ℕ) : ℕ := (Cat.flatW (r.program.word q)).length

/-- **The letters of the reading of a face**, in order: the key, the side code and the letter of each letter of the
datum of the string of each item. -/
def Record.readingSlots (r : Record) (f : ℕ) : List (ℕ × ℕ × ℕ) :=
  (Record.faceReading (r.faces.getD f ([], [], 0))).flatMap fun it =>
    (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)

/-- **The bends of a readout leaf with absorbed crossings**: on the string `X^∨ Z X` of its node (from the letter
`off`), the letter `i` of `X^∨` and the letter of `X` that it is bent to, and so on inside `Z`. -/
def Record.readoutPairs (r : Record) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | _, 0, _ => []
  | p, d + 1, off =>
      match nodeAt r.program p with
      | .cat l x =>
          match nodeAt r.program l with
          | .cat dx z =>
              ((List.range (Record.itemLen Cat r x)).map fun i =>
                (off + i, off + Record.itemLen Cat r dx + Record.itemLen Cat r z + Record.itemLen Cat r x - 1 - i)) ++
                Record.readoutPairs r z d (off + Record.itemLen Cat r dx)
          | _ => []
      | _ => []

/-! ## The letters, the joins, the ends -/

/-- **A letter of the diagram of a record**: a letter of the expansion of the content of a face, or a letter of an
item of a tree. -/
inductive WPos
  | content (f : ℕ) (x : ℕ × ℕ)
  | side (key code k : ℕ)
  deriving DecidableEq

/-- **The letters of the diagram**: the letters of the expansions of the contents of the faces, and the letters of
the sides of the crossings and of the strings of the readout leaves of the trees. -/
def Record.WLetter (r : Record) : WPos → Prop
  | .content f x => f < r.faces.length ∧
      RunLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) x
  | .side κ c k => (∃ p, (κ, p) ∈ Record.crossingItems r ∧ c < 2 ∧ k < Record.itemLen Cat r p) ∨
      (∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ c = 2 ∧ k < Record.itemLen Cat r p)

/-- **Two letters of the diagram next to each other on a run.** -/
def Record.WJoin (r : Record) : WPos → WPos → Prop
  | .content f x, .content f' y => f = f' ∧ f < r.faces.length ∧
      ∃ φ, RunJoins (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 x y φ
  | .content f x, .side κ c k => f < r.faces.length ∧ ∃ (j : ℕ) (b : Bool),
      (runTgt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) 0)[j]? = some (x, b) ∧
      (Record.readingSlots Cat r f)[j]? = some (κ, c, k)
  | .side κ c k, .side κ' c' k' => κ = κ' ∧
      ((∃ p, (κ, p) ∈ Record.crossingItems r ∧ c = 0 ∧ c' = 1 ∧ k < Record.itemLen Cat r p ∧
          k' = Record.itemLen Cat r p - 1 - k) ∨
       (∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ c = 2 ∧ c' = 2 ∧ (k, k') ∈ Record.readoutPairs Cat r p d 0))
  | _, _ => False

/-- **Two letters of the diagram on one run.** -/
def Record.WLinked (r : Record) : WPos → WPos → Prop := Relation.EqvGen (Record.WJoin Cat K r)

/-- **An end of a run of the diagram**: a marker of a content (a leg of a local tensor), or a letter of the string of
the listed readout of a readout leaf. -/
def Record.WEnd (r : Record) : WPos → Prop
  | .content f x => f < r.faces.length ∧
      ∃ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), x = (e.1, 0)
  | .side κ c k => ∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ c = 2 ∧ k < Record.itemLen Cat r p ∧
      ∀ ij ∈ Record.readoutPairs Cat r p d 0, k ≠ ij.1 ∧ k ≠ ij.2

/-- **An auxiliary end in the content of the face `f`**: a marker of an auxiliary leg. -/
def Record.WAuxEnd (r : Record) (f : ℕ) (y : ℕ × ℕ) : Prop :=
  ∃ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), y = (e.1, 0) ∧
    Record.markerAux Cat K r e = true

/-- **A start in the content of the face `f`**: a marker of a leg that `Record.runStarts` names. -/
def Record.WStart (r : Record) (f : ℕ) (y : ℕ × ℕ) : Prop :=
  ∃ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)), y = (e.1, 0) ∧
    Record.runStarts Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2 = true

/-- **An auxiliary end at a readout leaf**: the letter `k` of the string of the readout leaf with key `κ`, inside all
its absorbed strings (a letter of the target of its listed readout), when it is no colour letter. -/
def Record.WSideAux (r : Record) (κ k : ℕ) : Prop :=
  ∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ k < Record.itemLen Cat r p ∧
    (∀ ij ∈ Record.readoutPairs Cat r p d 0, k ≠ ij.1 ∧ k ≠ ij.2) ∧
    ∃ a, (Cat.flatW (r.program.word p))[k]? = some a ∧ Cat.isColour a = false

/-- **A start at a readout leaf**: an auxiliary end at a readout leaf whose letter, as the string of the item reads it,
is a dual letter: the content below the item carries the same letter at a target leg read as a dual, where the wire
arrives, so the wire leaves the listed readout there. -/
def Record.WSideStart (r : Record) (κ k : ℕ) : Prop :=
  ∃ p d, (κ, p, d) ∈ Record.readoutItems r ∧ k < Record.itemLen Cat r p ∧
    (∀ ij ∈ Record.readoutPairs Cat r p d 0, k ≠ ij.1 ∧ k ≠ ij.2) ∧
    ∃ a, (Cat.flatW (r.program.word p))[k]? = some a ∧ Cat.isColour a = false ∧ a.2 = true

/-- **An occurrence letter of the letter `p` of the node `q` of the program in the diagram**: in the expansion of a
content, or at the side of a crossing or the string of a readout leaf whose node contains `q`, read as the side reads
the string of the node (its dual on the near side of a passage and the far side of an inverse passage, `sideDual`). -/
def Record.WOcc (r : Record) (q p : ℕ) : WPos → Prop
  | .content f x => f < r.faces.length ∧
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f))
        (Cat.flatAddr r.program q) p x
  | .side κ c k => p < Record.itemLen Cat r q ∧
      ((∃ p', (κ, p') ∈ Record.crossingItems r ∧ c < 2) ∨ (∃ p' d, (κ, p', d) ∈ Record.readoutItems r ∧ c = 2)) ∧
      ∃ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) ∧
        ∃ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
            (Cat.flatAddr r.program p', Record.sideDual r κ c),
          k = if kd.2 then kd.1 + Record.itemLen Cat r q - 1 - p else kd.1 + p

end SymPlGH.Paper.Section14Record
