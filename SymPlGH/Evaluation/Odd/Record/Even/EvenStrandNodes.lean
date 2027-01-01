module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandAnchor
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandNodes

/-!
# The carried positions through the nodes of the elimination

Lemma 14.23 (the elimination: rotations by snakes, fusions and caps of ribbons) and Lemma 14.34 (the position of a
strand at a piece is its start variable carried along the strand and moved by `h_c` across a branch of the reference
with the list `h`).

The carried positions (`flowC`) and the compatibility of the turn slots (`StrandCompatibleC`) at the pieces
of the elimination: the identities and the identity of a row carry their input unchanged and have no turn slot;
a read cup writes the slots of its reader layer; a read cap reads them; the snake that rotates a node. The
invariant of a node (`NodeHolds`) is that at the trivial lifts (`nodeHoldsL_trivial`), and a node and a state of the
elimination with their invariants (`NodeOK`, `ElimOK`) satisfy those at the trivial lifts (`nodeOKL_trivial`,
`elimOKL_trivial`), so the eliminated network has a strand
correspondence (`eliminate_correspondence`, from `LiftedLetters.eliminate_okL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter readsOn readsPos
  portWordAt idRow Forced)
open RecordDatum (trivialLetters_readerCount)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Identities -/

section Identities

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

end Identities

/-! ## The snake -/

section Snake

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The top label of an identity node is `1`. -/
theorem topC_identity (q : ℕ × Bool) (y : List (Fin d)) : topC code (CExpr.identity (S := R.signature) q) y = 1 := rfl

end Snake

/-! ## The invariant of a node of the elimination -/

section Invariant

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ)

variable (laws) in
/-- **The invariant of a node** `(row, ce)`: at every compatible tuple of turn slots, the reader variables slots of
their letters, there are values at the end
pieces from which the positions at the letters of the row and the turn slots are read through the maps of the
node, linked along its steps and fixed at its starts. -/
def NodeHolds (row : List (ℕ × Bool)) (ce : CExpr R.signature) (D : NodeData d) : Prop :=
  inLen ws ce = 0 ∧
  ∀ y t : List (Fin d), t.length = nTurns X ws letterCup ce → ReadsRange ce y →
    StrandCompatibleC laws code X ws letterCup couponOut carries isStrip ce y t [] →
    (flowC (laws := laws) code X ws letterCup couponOut ce y t []).length = rowLen len row ∧
    ∃ val : Bool × ℕ × ℕ → ℕ,
      (∀ j < rowLen len row,
        R.posOf (flowC (laws := laws) code X ws letterCup couponOut ce y t []) j = D.pm y j (val (pieceOf len row j))) ∧
      (∀ k < t.length, slotVal t k = D.sm y k (val (D.nd k))) ∧
      (∀ pq ∈ D.links, val pq.2 = D.mv y pq.1 pq.2 (val pq.1)) ∧
      (∀ s ∈ D.starts, val s = D.startVal y s)

end Invariant

/-! ## The elimination -/

section Elimination

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

variable (laws) in
/-- **A node of the elimination satisfies the invariant** with owned sides `own`, steps `links` and starts
`starts`. -/
def NodeOK (own : List (Bool × ℕ)) (links : List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)))
    (starts : List (Bool × ℕ × ℕ)) (x : List (ℕ × Bool) × CExpr R.signature) : Prop :=
  ∃ D : NodeData d, D.links = links ∧ D.starts = starts ∧
    NodeHolds laws code X ws letterCup couponOut carries isStrip len x.1 x.2 D ∧
    D.Owned own (nTurns X ws letterCup x.2) x.1 ∧ D.InRange len (nTurns X ws letterCup x.2)

end Elimination

/-! ## The elimination steps -/

section Steps

variable {d : ℕ} (code : R.Perms ↪ Fin d) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (len : ℕ → ℕ) (e0 : ℕ) (addr : ℕ → ℕ)

end Steps

end SymPlGH.Evaluation.Odd.Record
