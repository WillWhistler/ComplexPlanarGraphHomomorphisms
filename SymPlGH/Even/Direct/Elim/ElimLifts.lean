module

public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Even.Direct.Replay.ReplayOracleFinal
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Util.SharedFacts

/-!
# The right lifts of the word nodes along the elimination

Lemma 13.25 (the propagation of the lifts: a composite keeps the common right lift, and in a tensor product the first
arm is read at the left lift of the output of the second) and Lemma 14.37 (the lifts are computed from the permutations
of the words, the common cut from the right child first), on the compiled expression of a state
(Lemmas 14.23, 14.34 and 14.37: the elimination of the drawing).

The right lifts of the word nodes of a compressed expression read at a right lift `ρ` are those read at `1`, multiplied
on the right by `ρ` (`wordLiftsC_mul`). Along the elimination every node state is read through the permutations of the
words of its ribbons:

* the output of the identities of a row, of a rotation and of a cap is the row word, and a node denoting a state of its
  row word has the row word as output (`outLettersC_of_wdenotes`);
* a rotation by the port `p` reads its cup at the right lift `ρ`, the inner state at the left lift of the word of `p`,
  and its cap at the left lift of the whole new row (`liftAt_rotNode_cup`, `liftAt_rotNode_inner`,
  `liftAt_rotNode_cap`);
* a cap reads the inner state at `ρ` and the cap at the left lift of the remaining row (`liftAt_capNode_inner`,
  `liftAt_capNode_cap`);
* a tensor product reads its second arm at `ρ` and its first at the left lift of the output of the second
  (`liftAt_tensor_left`, `liftAt_tensor_right`).

For the instrumented elimination these give the lifts of the turns, the oracle values of the word nodes, at every move
(`turnLift`, `turnLift_rotNodeW_cup`, `turnLift_rotNodeW_old`, `turnLift_rotNodeW_cap`, `turnLift_capNodeW_old`,
`turnLift_capNodeW_cap`, `turnLift_tensorW_left`, `turnLift_tensorW_right`), in the order of the elimination.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The lifts at a right lift -/

section GetD

/-- The entry after a prefix is the entry of the second list. -/
alias getD_append_length_add := SymPlGH.Shared.listGetD_append_right

end GetD

section Mul

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)

/-- There is one word lift per word of the expression. -/
theorem length_wordLiftsC_wordCount (ρ : H) (c : CExpr R₀.signature) :
    (wordLiftsC outP ρ c).length = wordCount c := by
  rw [length_wordLiftsC, ← nWord_eq_wordCount]

end Mul

/-! ## The output letters of the node states -/

section Letters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (e0 : ℕ) (addr : ℕ → ℕ)

end Letters

/-! ## The lifts at the moves of the elimination -/

section Moves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ)
  (addr : ℕ → ℕ)

/-- The letters of the word of a port. -/
abbrev portWordLetters (p : ℕ × Bool) : List (Fin R₀.letters) := (portWordAt ws (portAt addr p)).map X.letterOf

/-- The letters of the row word of a node. -/
abbrev rowWordLetters (row : List (ℕ × Bool)) : List (Fin R₀.letters) := (rowWord ws addr row).map X.letterOf

/-- The output permutation of an identity row is the permutation of its row word. -/
theorem outPC_idRow (empty : ws.word e0 = []) (row : List (ℕ × Bool)) :
    outPC T X ws (idRow e0 addr row) = wordPerm T.σ (rowWordLetters X ws addr row) := by
  simp only [outPC, outLettersC_idRow X ws e0 addr empty]

/-- The output permutation of an identity is the permutation of its port word. -/
theorem outPC_identity (q : ℕ × Bool) :
    outPC T X ws (.identity q) = wordPerm T.σ ((portWordAt ws q).map X.letterOf) := rfl

/-- **The lifts of the word nodes of a rotation** (the snake of Lemmas 13.25 and 14.23): the cup at `ρ`, the identity
of the dual port at the left lift of the inner output, the inner state at the left lift `λ` of the word of the port,
the identity of the port at `ρ`, the cap at the left lift of the remaining row, the identities of the remaining row
from `λ`, and the identity of the port at `ρ`. -/
theorem wordLiftsC_rotNode (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (ρ : H) :
    wordLiftsC (outPC T X ws) ρ (rotNode e0 addr p row c) =
      [ρ] ++ ([leftLift T.σ (outLettersC X ws c) (leftLift T.σ (portWordLetters X ws addr p) ρ)] ++
        wordLiftsC (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) c ++ [ρ]) ++
      ([leftLift T.σ (rowWordLetters X ws addr row) (leftLift T.σ (portWordLetters X ws addr p) ρ)] ++
        wordLiftsC (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) (idRow e0 addr row) ++ [ρ]) := by
  simp only [rotNode, rotateExpr, wordLiftsC, leftLift, outPC, outLettersC, outLettersC_idRow X ws e0 addr empty,
    portWordLetters, rowWordLetters, List.append_assoc, List.cons_append, List.nil_append]

/-- The cup of a rotation is read at the right lift. -/
theorem liftAt_rotNode_cup (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (ρ : H) : (wordLiftsC (outPC T X ws) ρ (rotNode e0 addr p row c)).getD 0 1 = ρ := by
  rw [wordLiftsC_rotNode T X ws e0 addr empty]
  rfl

/-- **The inner state of a rotation is read at the left lift of the word of the rotated port.** -/
theorem liftAt_rotNode_inner (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (ρ : H) {t : ℕ} (ht : t < wordCount c) :
    (wordLiftsC (outPC T X ws) ρ (rotNode e0 addr p row c)).getD (t + 2) 1 =
      (wordLiftsC (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) c).getD t 1 := by
  rw [wordLiftsC_rotNode T X ws e0 addr empty]
  have hl := length_wordLiftsC_wordCount (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) c
  have e : ∀ (a b : H) (W I : List H), [ρ] ++ ([a] ++ W ++ [ρ]) ++ ([b] ++ I ++ [ρ]) =
      [ρ, a] ++ (W ++ ([ρ, b] ++ I ++ [ρ])) := fun _ _ _ _ => by simp
  rw [e, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
  rw [List.getD_append _ _ _ _ (by omega)]

/-- **The cap of a rotation is read at the left lift of the whole new row** (the rest of the row, then the rotated
port). -/
theorem liftAt_rotNode_cap (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (ρ : H) :
    (wordLiftsC (outPC T X ws) ρ (rotNode e0 addr p row c)).getD (wordCount c + 3) 1 =
      leftLift T.σ (rowWordLetters X ws addr (row ++ [p])) ρ := by
  rw [wordLiftsC_rotNode T X ws e0 addr empty]
  have hl := length_wordLiftsC_wordCount (outPC T X ws) (leftLift T.σ (portWordLetters X ws addr p) ρ) c
  have hrow : rowWordLetters X ws addr (row ++ [p]) = rowWordLetters X ws addr row ++ portWordLetters X ws addr p := by
    simp [rowWordLetters, portWordLetters]
  rw [hrow, leftLift_append]
  have e : ∀ (a b : H) (W I : List H), [ρ] ++ ([a] ++ W ++ [ρ]) ++ ([b] ++ I ++ [ρ]) =
      ([ρ, a] ++ W ++ [ρ]) ++ (b :: (I ++ [ρ])) := fun _ _ _ _ => by simp
  rw [e, List.getD_append_right _ _ _ _ (by simp [hl])]
  simp [hl]

/-- **The lifts of the word nodes of a cap**: the inner state at `ρ`, the cap at the left lift of the remaining row. -/
theorem wordLiftsC_capNode (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (ρ : H) :
    wordLiftsC (outPC T X ws) ρ (capNode e0 addr p' row c) =
      wordLiftsC (outPC T X ws) ρ c ++
        ([leftLift T.σ (rowWordLetters X ws addr row) ρ] ++ wordLiftsC (outPC T X ws) ρ (idRow e0 addr row)) := by
  simp only [capNode, wordLiftsC, outPC_idRow T X ws e0 addr empty, leftLift]

/-- The word lifts of a capped node at an inner word are those of the node. -/
theorem liftAt_capNode_inner (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (ρ : H) {t : ℕ} (ht : t < wordCount c) :
    (wordLiftsC (outPC T X ws) ρ (capNode e0 addr p' row c)).getD t 1 =
      (wordLiftsC (outPC T X ws) ρ c).getD t 1 := by
  rw [wordLiftsC_capNode T X ws e0 addr empty]
  have hl := length_wordLiftsC_wordCount (outPC T X ws) ρ c
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

/-- **The cap is read at the left lift of the remaining row.** -/
theorem liftAt_capNode_cap (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (c : CExpr R₀.signature)
    (ρ : H) :
    (wordLiftsC (outPC T X ws) ρ (capNode e0 addr p' row c)).getD (wordCount c) 1 =
      leftLift T.σ (rowWordLetters X ws addr row) ρ := by
  rw [wordLiftsC_capNode T X ws e0 addr empty]
  have hl := length_wordLiftsC_wordCount (outPC T X ws) ρ c
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp [hl]

end Moves

/-! ## The lifts of the turns along the instrumented elimination -/

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (ent : ℕ × Bool → List Bool)

/-- **The right lift of the word node of a turn** of an instrumented node state read at the right lift `ρ`. -/
def turnLift (x : NodeW R₀) (ρ : H) (k : ℕ) : H := (wordLiftsC (outPC T X ws) ρ x.1).getD k 1

/-- **The cup turn of a rotation** (its key `0`) is read at the right lift. -/
theorem turnLift_rotNodeW_cup (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) : turnLift T X ws (rotNodeW segs e0 addr p row x) ρ 0 = ρ :=
  liftAt_rotNode_cup T X ws e0 addr empty p row x.1 ρ

/-- **The old turns of a rotation** (their keys moved by two) are read at the lifts of the inner state at the left
lift of the word of the rotated port. -/
theorem turnLift_rotNodeW_old (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀) (ρ : H)
    {k : ℕ} (hk : k < wordCount x.1) :
    turnLift T X ws (rotNodeW segs e0 addr p row x) ρ (k + 2) =
      turnLift T X ws x (leftLift T.σ (portWordLetters X ws addr p) ρ) k :=
  liftAt_rotNode_inner T X ws e0 addr empty p row x.1 ρ hk

/-- **The cap turn of a rotation** (its key the word count of the cup, the dual identity, the inner state and the
identity of the port) is read at the left lift of the whole new row. -/
theorem turnLift_rotNodeW_cap (empty : ws.word e0 = []) (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) :
    turnLift T X ws (rotNodeW segs e0 addr p row x) ρ
        (wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
          (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p))))) =
      leftLift T.σ (rowWordLetters X ws addr (row ++ [p])) ρ := by
  have h : wordCount (CExpr.comp (.cup ((portAt addr p).1, !(portAt addr p).2))
      (.tensor (.tensor (.identity ((portAt addr p).1, !(portAt addr p).2)) x.1) (.identity (portAt addr p)))) =
      wordCount x.1 + 3 := by
    simp only [wordCount]
    omega
  rw [h]
  exact liftAt_rotNode_cap T X ws e0 addr empty p row x.1 ρ

/-- **The old turns of a cap** keep their keys and are read at the right lift of the inner state. -/
theorem turnLift_capNodeW_old (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) {k : ℕ} (hk : k < wordCount x.1) :
    turnLift T X ws (capNodeW segs e0 addr ent p' row x) ρ k = turnLift T X ws x ρ k :=
  liftAt_capNode_inner T X ws e0 addr empty p' row x.1 ρ hk

/-- **The cap turn of a cap** (its key the word count of the inner state) is read at the left lift of the remaining
row. -/
theorem turnLift_capNodeW_cap (empty : ws.word e0 = []) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R₀)
    (ρ : H) :
    turnLift T X ws (capNodeW segs e0 addr ent p' row x) ρ (wordCount x.1) =
      leftLift T.σ (rowWordLetters X ws addr row) ρ :=
  liftAt_capNode_cap T X ws e0 addr empty p' row x.1 ρ

end Turns

end SymPlGH.Record.Direct
