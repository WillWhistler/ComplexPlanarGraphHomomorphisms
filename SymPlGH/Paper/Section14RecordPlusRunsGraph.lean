module

public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The letters and the runs of a compressed expression

A **letter** of a compressed expression is a letter of a word at one of its leaves: the leaves are numbered from the
left (`leafCount`), and the letter `i` of the leaf `o` is the pair `(o, i)`. An identity and a bend read the letters
of their port at both of their sides (`runSrc`, `runTgt`), as the recipes of the word program do (`Expr.srcPos`); a
local tensor, a reader, a selection and a crossing have letters of their own at their source and at their target.
Two letters are **joined** (`RunJoins`) when a composite reads one at the target of its first arm and the other at
the same place of the source of its second, or when a crossing or a reader continues one into the other: a crossing
of a colour letter with a string `Y` from the right, `Y A → A Y`, takes the last letter of its source to the first of
its target and every other letter one place on, and a crossing from the left the other way round (`tableCont`). The
**runs** are the classes of the joins (`RunLinked`); their ends are the letters of the local tensors. The
**markers** are the crossings of a dualized port with itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The letters and the runs of a compressed expression -/

section Runs

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- The number of leaves of a compressed expression. -/
def leafCount : CExpr S → ℕ
  | .comp f g => leafCount f + leafCount g
  | .tensor f g => leafCount f + leafCount g
  | _ => 1

/-- **The continuation of a crossing**: the letter of the source that the letter `j` of the target continues, for a
source of `m` letters given by the port `s`. A crossing from the right reads `Y A` (a concatenation whose second part
is one letter) and continues it as `A Y`; a crossing from the left the other way round. -/
def tableCont (s : ℕ × Bool) (m j : ℕ) : ℕ :=
  if s.2 then j else
    match ws.getD s.1 .empty with
    | .cat _ y => if (ws.word y).length = 1 then (j + m - 1) % m else (j + 1) % m
    | _ => j

/-- The letters `(o, i)` for `i < m`, read with the flag `b`. -/
def lettersAt (o m : ℕ) (b : Bool) : List ((ℕ × ℕ) × Bool) := (List.range m).map fun i => ((o, i), b)

/-- **The letters read by the source of an expression** whose first leaf is `o`, each with `true` when read
dualized. -/
def runSrc : CExpr S → ℕ → List ((ℕ × ℕ) × Bool)
  | .occ k, o => lettersAt o (S.input k).length false
  | .read _, o => lettersAt o 1 false
  | .select ls, o => lettersAt o ls.length false
  | .table _ s _, o => lettersAt o (portWordAt ws s).length false
  | .identity w, o => lettersAt o (portWordAt ws w).length false
  | .cup _, _ => []
  | .cap w, o => (lettersAt o (portWordAt ws w).length true).reverse ++ lettersAt o (portWordAt ws w).length false
  | .comp f _, o => runSrc f o
  | .tensor f g, o => runSrc f o ++ runSrc g (o + leafCount f)

/-- **The letters read by the target of an expression** whose first leaf is `o`. A local tensor, a reader, a
selection and a crossing number the letters of their target after those of their source. -/
def runTgt : CExpr S → ℕ → List ((ℕ × ℕ) × Bool)
  | .occ k, o => ((List.range (S.output k).length).map fun j => ((o, (S.input k).length + j), false))
  | .read _, o => [((o, 1), false)]
  | .select ls, o => (List.range ls.length).map fun j => ((o, ls.length + j), false)
  | .table _ s t, o => (List.range (portWordAt ws t).length).map fun j => ((o, (portWordAt ws s).length + j), false)
  | .identity w, o => lettersAt o (portWordAt ws w).length false
  | .cup w, o => lettersAt o (portWordAt ws w).length false ++ (lettersAt o (portWordAt ws w).length true).reverse
  | .cap _, _ => []
  | .comp f g, o => runTgt g (o + leafCount f)
  | .tensor f g, o => runTgt f o ++ runTgt g (o + leafCount f)

/-- **Two letters next to each other on a run**, `φ` when one reads the dual of the other: a letter of the target of
a reader, a selection or a crossing and the letter of its source that it continues, or a letter of the target of the
first arm of a composite and the letter at its place in the source of the second. -/
def RunJoins : CExpr S → ℕ → ℕ × ℕ → ℕ × ℕ → Bool → Prop
  | .read _, o, x, y, φ => x = (o, 1) ∧ y = (o, 0) ∧ φ = false
  | .select ls, o, x, y, φ => ∃ j < ls.length, x = (o, ls.length + j) ∧ y = (o, j) ∧ φ = false
  | .table _ s t, o, x, y, φ => ∃ j < (portWordAt ws t).length,
      x = (o, (portWordAt ws s).length + j) ∧ y = (o, tableCont ws s (portWordAt ws s).length j) ∧ φ = false
  | .comp f g, o, x, y, φ => RunJoins f o x y φ ∨ RunJoins g (o + leafCount f) x y φ ∨
      ∃ (k : ℕ) (a b : Bool), (runTgt ws f o)[k]? = some (x, a) ∧ (runSrc ws g (o + leafCount f))[k]? = some (y, b) ∧
        φ = (a != b)
  | .tensor f g, o, x, y, φ => RunJoins f o x y φ ∨ RunJoins g (o + leafCount f) x y φ
  | _, _, _, _, _ => False

/-- **Two letters on one run** of an expression: the classes of the joins. -/
def RunLinked (c : CExpr S) : ℕ × ℕ → ℕ × ℕ → Prop :=
  Relation.EqvGen fun x y => ∃ φ, RunJoins ws c 0 x y φ

/-- The leaves of an expression whose first leaf is `o`, with their numbers. -/
def leavesFrom : CExpr S → ℕ → List (ℕ × CExpr S)
  | .comp f g, o => leavesFrom f o ++ leavesFrom g (o + leafCount f)
  | .tensor f g, o => leavesFrom f o ++ leavesFrom g (o + leafCount f)
  | c, o => [(o, c)]

/-- **The letters of an expression**: the letters of all its leaves. -/
def RunLetter (c : CExpr S) (x : ℕ × ℕ) : Prop :=
  ∃ e ∈ leavesFrom c 0, e.1 = x.1 ∧
    (x ∈ (runSrc ws e.2 e.1).map Prod.fst ∨ x ∈ (runTgt ws e.2 e.1).map Prod.fst)

/-- **The markers of an expression**: the leaves that are crossings of a dualized port with itself, with their
labels and their ports. -/
def markers (c : CExpr S) : List (ℕ × ℕ × (ℕ × Bool)) :=
  (leavesFrom c 0).filterMap fun e => match e.2 with
    | .table l s t => if s.2 && t.2 && s == t then some (e.1, l, s) else none
    | _ => none


/-- **The letters of the selections of an expression**: the letter `i` of the source of a selection at the leaf `o`,
where it reads its `i`-th letter. -/
def selectLetters (c : CExpr S) : List (ℕ × ℕ) :=
  (leavesFrom c 0).flatMap fun e => match e.2 with
    | .select ls => (List.range ls.length).map fun i => (e.1, i)
    | _ => []

end Runs

/-! ## Occurrences of a node of the program -/

section Occ

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The occurrences of the node `Q` in the word of the node `P`**, found down its concatenations and duals to the
nodes before `P` (`fuel` steps), as the word of `P` reads them: the offset of each occurrence in the word of `P`, with
`true` when it is read reversed (as its dual). -/
def subOcc (Q : ℕ) : ℕ → ℕ → List (ℕ × Bool)
  | 0, _ => []
  | fuel + 1, P => (if P = Q then [(0, false)] else []) ++
      match ws.getD P .empty with
      | .cat a b => (if a < P then subOcc Q fuel a else []) ++
          (if b < P then (subOcc Q fuel b).map fun kd => (kd.1 + (if a < P then (ws.word a).length else 0), kd.2)
            else [])
      | .dual a => if a < P then (subOcc Q fuel a).map fun kd => ((ws.word a).length - kd.1 - (ws.word Q).length, !kd.2)
          else []
      | _ => []

/-- The occurrences of the node `Q` in a port: in the word of its node, reversed for a dualized port. -/
def portOccs (Q : ℕ) (p : ℕ × Bool) : List (ℕ × Bool) :=
  (subOcc ws Q (p.1 + 1) p.1).map fun kd =>
    if p.2 then ((ws.word p.1).length - kd.1 - (ws.word Q).length, !kd.2) else kd

/-- The ports of a leaf, each with the position of its first letter among the letters of the leaf: the port of an
identity or a bend, the two sides of a crossing. -/
def leafPorts : CExpr S → List (ℕ × (ℕ × Bool))
  | .identity w => [(0, w)]
  | .cup w => [(0, w)]
  | .cap w => [(0, w)]
  | .table _ s t => [(0, s), ((portWordAt ws s).length, t)]
  | _ => []

/-- **An occurrence letter of the letter `p` of the node `Q`**: the letter of an expression at which the letter `p`
of an occurrence of `Q` stands, in a port of an identity, of a bend or of a side of a crossing. -/
def OccLetter (c : CExpr S) (Q p : ℕ) (x : ℕ × ℕ) : Prop :=
  p < (ws.word Q).length ∧ ∃ e ∈ leavesFrom c 0, ∃ bp ∈ leafPorts ws e.2, ∃ kd ∈ portOccs ws Q bp.2,
    x = (e.1, bp.1 + if kd.2 then kd.1 + (ws.word Q).length - 1 - p else kd.1 + p)

/-- The variable of the leaf `o` of an expression: the number of variables of the leaves before it. -/
def varIndex (c : CExpr S) (o : ℕ) : ℕ :=
  (((leavesFrom c 0).filter fun e => e.1 < o).map fun e => (CExpr.varKinds e.2).length).sum

end Occ

end SymPlGH.Paper.Section14Record
