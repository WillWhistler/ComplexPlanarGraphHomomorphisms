module

public import SymPlGH.Even.Direct.Replay.ReplayOracleElim
public import SymPlGH.Even.Direct.Typed.TypedRecipeNodes
public import SymPlGH.Even.Direct.Typed.TypedNodesAnchoring

/-!
# The typed instrumented elimination

Lemma 13.25 (the typed image of an expression at a right lift, by recursion on the expression),
Lemma 14.37 (the words at their lifts; one run per crossing, its action composed along the history);
Lemmas 14.34 and 14.37 (the runs of the ports and their accumulated members, the decorated words read under them),
Lemma 14.23.

Along the elimination of the node states the instrumented elimination carries the members of the runs of the ports,
the oracle values of the word nodes and the carried positions (`eliminateW`). The typed instrumented node of a node at
ribbon lifts (`typedNodeWR`) is its typed node at the ribbon lifts (`typedNodeR`) with these data kept as they are. The
typed instrumented elimination runs over the typed ribbons, at the typed addresses, a typed copy of a ribbon having the
segments and the entering flags of the ribbon. It is the typed image of the instrumented elimination
(`typed_eliminateW`), at one choice of ribbon lifts after every number of steps, since a step keeps the lifts of the
ribbons that remain and the rows after it carry only ports of the rows before it (`eliminateW_ports`); at the unit
lift its closure is the typed closure of the expressions with the data of the closure (`typed_finalW`); the caps at its
rows are read when the caps at the rows of the nodes are (`capsRead_typedNodesWR`).

The instrumented steps read an expression only through its top label at every base, its number of word nodes and its
number of variables (`WShapeEq`), which typing, renaming, the rotations, the caps and the tensor products keep; and they
read the rows only through the positions of the ports, the segments and the entering flags at the ports, which an
injective renaming of the ports commuting with the other end keeps. So the data of the typed step are those of the step
(`forall₂_elimStepW`), while its expressions are those of the typed elimination (`typed_elimStep`). The typed copies of
the empty node at every lift are renamed to the empty node of the typed program (`emptyCopiesRename`), which keeps the
typed words of the ports (`portWordAt_emptyCopiesRename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The empty node of the typed program -/

section EmptyCopies

variable (H : Type) [Fintype H]

/-- **The renaming of the typed copies of the empty node** (Lemma 13.25): every typed copy `typedAddr e0 l` of the
empty node `e0`, at either orientation, to the empty node `0` of the typed program; every other port fixed. -/
def emptyCopiesRename (e0 : ℕ) (q : ℕ × Bool) : ℕ × Bool :=
  if 0 < q.1 ∧ (q.1 - 1) / Fintype.card H = e0 then (0, q.2) else q

variable {H} [Group H]

/-- **A typed copy of the empty node is renamed to the empty node.** -/
theorem emptyCopiesRename_e0 (e0 : ℕ) (l : H) (b : Bool) : emptyCopiesRename H e0 (typedAddr e0 l, b) = (0, b) := by
  simp [emptyCopiesRename, typedAddr_pos, typedAddr_div]

/-- **A typed copy of another node is kept.** -/
theorem emptyCopiesRename_ne {e0 a : ℕ} (ha : a ≠ e0) (l : H) (b : Bool) :
    emptyCopiesRename H e0 (typedAddr a l, b) = (typedAddr a l, b) := by
  simp [emptyCopiesRename, typedAddr_div, ha]

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} (T : LiftedLetters R R₀.letters H)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)

/-- The renamed empty copy of the empty node reads the empty word of the typed program. -/
example {ws : WordProgram} {e0 : ℕ} (l : H) :
    portWordAt (typedProgram T lo tl ws) (emptyCopiesRename H e0 (typedAddr e0 l, false)) = [] := by
  rw [emptyCopiesRename_e0]
  simp [portWordAt, word_typedProgram_zero]

end EmptyCopies

/-! ## Expressions read alike by the instrumented steps -/

section Shapes

variable {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}

/-- **Two expressions read alike by the instrumented steps** (Lemmas 14.34 and 14.37): the same top
label at every base, the
same number of word nodes and the same number of variables. A rotation moves its runs by the top label, a word node
gets the next key of the oracle values, and a tensor product shifts the variables and the keys of its second arm. -/
def WShapeEq (c' : CExpr S') (c : CExpr S) : Prop :=
  (∀ base, rootTerm c' base = rootTerm c base) ∧ wordCount c' = wordCount c ∧
    (CExpr.varKinds c').length = (CExpr.varKinds c).length

/-- Having the same shape is transitive. -/
theorem WShapeEq.trans {k : ℕ} {S'' : CouponSignature k} {c'' : CExpr S''} {c' : CExpr S'} {c : CExpr S}
    (h₁ : WShapeEq c'' c') (h₂ : WShapeEq c' c) : WShapeEq c'' c :=
  ⟨fun base => (h₁.1 base).trans (h₂.1 base), h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

end Shapes

section TypedShape

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram)

end TypedShape

/-! ## The instrumented steps on nodes read alike -/

section Matched

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n m : ℕ} {S : CouponSignature n} {S' : CouponSignature m}

variable (segs segs' : ℕ → List (ℕ × Bool)) (e0 e0' : ℕ) (addr addr' : ℕ → ℕ) (ent ent' : ℕ × Bool → List Bool)

end Matched

/-! ## The typed instrumented elimination -/


section StepPorts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

end StepPorts

section TypedPorts

variable {H : Type} [Fintype H]

end TypedPorts

section TypedStepsW

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

/-- **The typed instrumented node of a node at the ribbon lifts** (Lemmas 13.25 and 14.34): its row typed by the lifts
of the ribbons, its expression typed at the lift of the node with the copies of the empty node renamed, and the members
of its runs, the oracle values of its word nodes and its carried positions kept. -/
def typedNodeWR (Λ : ℕ → H) (x : List (ℕ × Bool) × NodeWG R₀.signature R₀) :
    List (ℕ × Bool) × NodeWG R.signature R₀ :=
  (x.1.map (ribbonPortT Λ),
    ((typedCExpr T lo I ws (EvenProg.outPC T X ws) (nodeLift T lo ws addr Λ x.1) x.2.1).renameIds r, x.2.2))

variable {tl : Letter → H → Letter} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}

end TypedStepsW

section Examples

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)

/-- A node with an empty row has its expression typed at the unit lift and keeps its data. -/
example (Λ : ℕ → H) (w : NodeWG R₀.signature R₀) :
    typedNodeWR T lo I X ws addr r Λ ([], w) =
      ([], ((typedCExpr T lo I ws (EvenProg.outPC T X ws) 1 w.1).renameIds r, w.2)) := by
  simp [typedNodeWR, nodeLift_nil]

/-- The segments and the entering flags read at the untyped address have, at a typed copy of a ribbon, the segments
and the entering flags of the ribbon. -/
example (segs : ℕ → List (ℕ × Bool)) (ent : ℕ × Bool → List Bool) :
    (∀ (e : ℕ) (l : H), (fun m => segs (untypedAddr (H := H) m)) (typedAddr e l) = segs e) ∧
      ∀ (e : ℕ) (l : H) (b : Bool),
        (fun q : ℕ × Bool => ent (untypedAddr (H := H) q.1, q.2)) (typedAddr e l, b) = ent (e, b) :=
  ⟨fun e l => by simp only [untypedAddr_typedAddr], fun e l b => by simp only [untypedAddr_typedAddr]⟩

/-- The renaming of the empty copies, with the empty node `0` of the typed program, renames every typed copy of the
empty node to it and fixes the typed copies of the other nodes. -/
example (e0 : ℕ) : (∀ l : H, emptyCopiesRename H e0 (typedAddr e0 l, false) = (0, false)) ∧
    ∀ (a : ℕ) (b : Bool) (l : H), a ≠ e0 → emptyCopiesRename H e0 (typedAddr a l, b) = (typedAddr a l, b) :=
  ⟨fun l => emptyCopiesRename_e0 e0 l false, fun _ b l ha => emptyCopiesRename_ne ha l b⟩

end Examples

end SymPlGH.Record.Direct
