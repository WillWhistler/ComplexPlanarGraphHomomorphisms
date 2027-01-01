module

public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14RecordPlusRunsChainColourBit
public import SymPlGH.Paper.Section14RecordPlusRuns

/-!
# The letters of the expansion along the discs linked to the variables (Section 14.10, Lemmas 14.43, 14.47, 14.55)

The expansion `D⁺′` written along the disc of the root of a record (`flatten`) names the run through a letter by the
chain of letters from a reader of a variable of the text to the letter. Two letters are **linked** (`StepLinked`)
when a chain of letters joins them: the steps are the bands of the composites, the crossings passing a letter of
their source on, and the readers. A letter is **linked to a variable** (`VarLinked`) when it is linked to the letter of
the reader of a variable of the text. A letter on a colour wire carries no name (`ColourTurnC`, Lemma 14.47).

A part of the expansion (a term of parts, `Term Letter (Piece P)`) has its letters **linked** (`PartLinked`) when every
letter of a cup, a cap or a table off the colour wires is linked to a variable or to a letter of its boundary, the letters of its source and of its
target. The parts of a node (`NodeParts`: its disc, its construction (C1) and the local tensor in its port) have their
letters linked when all three have (`PartsLinked`). Only the letters of the cups, the caps and the tables count
(`TurnLeafLetter`): they carry the turn coordinates. The parts of a composite have their letters linked when those of
the arms have and no wire through the middle of the composite closes without a variable (`NoMidFree`). At a
closed record every run of the expansion has two ends at legs of local tensors and every run with an end at an
auxiliary leg has one start (`Record.RunsArcs`): the wires closed by the nodes of the expressions pass a leg read by a
variable.

The starts of the runs of the discs (`Record.discStarts`): the legs that `Record.runStarts` names, and at a map of a
rotated form the sources `o = 0` of the inclusions of its sides (the local tensors `(i, 0)` and `(i, 1)`). The legs of the
discs (`Record.discLeg`): the selection of the label at the outputs read forwards of the local tensors that carry no wire
across (`Record.fwdOut`), a reader at the starts, and the standard legs elsewhere.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## Letters linked along chains -/

/-- **A letter on a colour wire** of an expression over the program of the expansion of the program `wsr`: its colour
bit (`colAt`). -/
def ColourTurnC (wsr : WordProgram) (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop :=
  colAt Cat wsr (leavesFrom c 0) x = true

/-- **Two letters linked by a chain of letters**: the classes of the steps of chains (`StepJoins`: the bands of the
composites, the crossings passing a letter of their source on (`plusPasses`), the readers). -/
def StepLinked (ws : WordProgram) (c : CExpr P.R.signature) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun x y => ∃ st, StepJoins ws (plusPasses ws) c st x y

/-- **A letter linked to a variable**: linked to the letter of the reader of a variable of the text. -/
def VarLinked (ws : WordProgram) (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop :=
  ∃ (x₀ : ℕ × ℕ) (v : ℕ), (x₀, v) ∈ varLetters c 0 0 ∧ StepLinked ws c x₀ x

/-- **The letters of the boundary of an expression**: the letters read by its source and by its target. -/
def bdLetters (ws : WordProgram) (c : CExpr P.R.signature) : List (ℕ × ℕ) :=
  (runSrc ws c 0 ++ runTgt ws c 0).map Prod.fst

/-! ## Parts with their letters linked -/

/-- **A leaf that can carry a turn coordinate**: a cup, a cap or a table. -/
def isTurnLeaf : CExpr P.R.signature → Bool
  | .cup _ => true
  | .cap _ => true
  | .table _ _ _ => true
  | _ => false

/-- **A letter of a leaf that can carry a turn coordinate**: a letter of a cup, of a cap or of a table (the letters of
`turnLetters` are among them). -/
def TurnLeafLetter (ws : WordProgram) (c : CExpr P.R.signature) (x : ℕ × ℕ) : Prop :=
  ∃ e ∈ leavesFrom c 0, isTurnLeaf e.2 = true ∧ e.1 = x.1 ∧
    (x ∈ (runSrc ws e.2 e.1).map Prod.fst ∨ x ∈ (runTgt ws e.2 e.1).map Prod.fst)

/-- **A part of the expansion with its letters linked**: in its flattened expression over the program of the
expansion, every letter of a cup, a cap or a table off the colour wires is linked to a variable or to a letter of the
boundary. -/
def PartLinked (wsr : WordProgram) (t : Term Letter (Piece P)) : Prop :=
  ∀ x, TurnLeafLetter (Cat.plusProgram wsr) (flatten Cat wsr t) x → ¬ ColourTurnC Cat wsr (flatten Cat wsr t) x →
    VarLinked (Cat.plusProgram wsr) (flatten Cat wsr t) x ∨
      ∃ b ∈ bdLetters (Cat.plusProgram wsr) (flatten Cat wsr t), StepLinked (Cat.plusProgram wsr) (flatten Cat wsr t) x b

/-- **The parts of a node with their letters linked**: its disc, its construction (C1) and the local tensor in its
port. -/
def PartsLinked (wsr : WordProgram) (np : NodeParts P) : Prop :=
  (∀ Δ, np.disc = some Δ → PartLinked Cat wsr (Disc.term (plusKinds Cat wsr) Δ)) ∧
    (∀ b, np.body = some b → PartLinked Cat wsr (Body.term (plusKinds Cat wsr) b)) ∧
    ∀ t, np.port = some t → PartLinked Cat wsr t

/-- **The middle letters of a composite**: the letters read by the target of its first arm and by the source of its
second arm. -/
def midLetters (wsr : WordProgram) (f g : Term Letter (Piece P)) : List (ℕ × ℕ) :=
  (runTgt (Cat.plusProgram wsr) (flatten Cat wsr f) 0 ++
    runSrc (Cat.plusProgram wsr) (flatten Cat wsr g) (leafCount (flatten Cat wsr f))).map Prod.fst

/-- **No wire through the middle of a composite closes without a variable**: every middle letter of the composite
linked to a letter off the colour wires is, in the composite, linked to a variable or to a letter of the boundary of
the composite. -/
def NoMidFree (wsr : WordProgram) (f g : Term Letter (Piece P)) : Prop :=
  ∀ x ∈ midLetters Cat wsr f g,
    (∃ x', StepLinked (Cat.plusProgram wsr) (flatten Cat wsr (.comp f g)) x x' ∧
      ¬ ColourTurnC Cat wsr (flatten Cat wsr (.comp f g)) x') →
    VarLinked (Cat.plusProgram wsr) (flatten Cat wsr (.comp f g)) x ∨
      ∃ b ∈ bdLetters (Cat.plusProgram wsr) (flatten Cat wsr (.comp f g)),
        StepLinked (Cat.plusProgram wsr) (flatten Cat wsr (.comp f g)) x b

/-! ## The starts and the legs of the discs -/

variable (K : RecordKit)

/-- **The starts of the runs of the discs** of a record: at a map of a rotated form the sources `o = 0` of the
inclusions of its sides (the local tensors `(i, 0)` and `(i, 1)`), elsewhere the starts of `Record.runStarts`. -/
def Record.discStarts (r : Record) (i j o : ℕ) : Bool :=
  match r.exprs.getD i (.cup 0) with
  | .rotMap _ _ _ _ => decide (j < 2 ∧ o = 0)
  | _ => Record.runStarts Cat K r i j o

/-- **The legs of the discs** of a record: the selection of the label at the outputs read forwards of the local
tensors that carry no wire across, a reader at the starts of the runs of the discs, the standard legs elsewhere. -/
def Record.discLeg (r : Record) : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature :=
  Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.discStarts Cat K r)

/-! ## The statements of the induction

Notation: `r` a record of the run at the concrete catalogue `concreteCat X` and kit `recordKit X Cp.tagPeriod`,
`leg := Record.discLeg Cat K r`, `legs := r.exprLegs K`, `G := Record.gapPlan Cat K r`, `env j` the parts of the node
`j < i` (`(partsFrom Cat r.program leg K legs G 0 [] r.exprs).getD j ⟨none, none, none⟩`), and
`hW : Record.RunsArcs Cat K r` the wire fact of the record, which holds at the closed records of the run
(`plusRunInvW_closed`, from `S.pieces.outcome_spec`).

Generic in `wsr`:
* `stepLinked_letterChain : StepLinked ws c x₀ x₁ → ∃ s, LetterChainOK ws (plusPasses ws) c x₀ s x₁`;
* `partLinked_comp : PartLinked Cat wsr f → PartLinked Cat wsr g → NoMidFree Cat wsr f g →
    PartLinked Cat wsr (.comp f g)` (for the second arm, split on `selAfterOcc` first: in its true branch the first
  arm is a bare occurrence and the second a selection, and neither carries a turn);
* `partLinked_tensor : PartLinked Cat wsr f → PartLinked Cat wsr g → PartLinked Cat wsr (.tensor f g)`;
* `partLinked_ident : PartLinked Cat wsr (.ident w)`.

One theorem per kind of node, all of the form
`(∀ j < i, PartsLinked Cat r.program (env j)) → r.exprs[i]? = some e →
    PartsLinked Cat r.program (nodeParts Cat r.program leg K legs G env i e)`:
* no wire closed: `.fixed`, `.fixedMap` (`localParts` of `occSelAt`, legs from `leg`), `.cup` (`.bend X`),
  `.ident`, `.juxt`, `.mtensor`, `.scalar`, `.placeCup` (`Disc.insertCups` at the suffix `front.drop n`, `portCup`);
* with the premise `hW`: `.close` (the pairing of `Y Y∨` by `.cap`), `.rotate` (`wrapItems`, then the pairing of `Y∨` with
  the first part of the front);
* with the premise `hW` at the locals (C1): `.apply`, `.mcomp` (`compParts`, `regroupParts`; `InPort.zero_equiv` for an
  identity port), `.bend` (the cup of the dual letters beside the identity of the port, the leg `X` in front);
* with the premise `hW`, the trees: `.detached` (`detachedDisc`, coupon and subtree in the order of `Section14CompositeDetachedDisc`),
  `.rotMap` (`rotMapDisc`, the inclusions of the sides with their starts at `(i, 0, 0)` and `(i, 1, 0)`).

The assembly (induction over `partsFrom`) gives `PartsLinked` at the root, and at the disc `Δ` of the root, closed
(port and front empty, so no letter of the boundary), every turn letter off the colour wires is linked to a variable:
`∀ x₁ k, (x₁, k) ∈ turnLetters P.X (Cat.plusProgram r.program) letterCup plusTabTurns c' 0 0 →
  ¬ ColourTurnC Cat r.program c' x₁ → VarLinked (Cat.plusProgram r.program) c' x₁`, at
`c' := flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)`. -/

end SymPlGH.Paper.Section14Composite
