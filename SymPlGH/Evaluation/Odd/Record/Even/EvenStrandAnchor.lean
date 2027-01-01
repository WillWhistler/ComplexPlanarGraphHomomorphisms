module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAnchor

/-!
# Strand correspondences of a compressed expression

Lemma 14.34 (every strand `τ` of the expansion has one start, at an end or at a cut of a circle, with a variable
`x_τ`; its position at a piece is `x_τ` carried along the strand: unchanged through the continuations of the wiring,
and moved by `h_c` across a branch of the reference with the list `h`).

A strand correspondence of a compressed expression (`StrandCorrespondence`) places its turn slots on the
nodes of a strand graph (pieces of strands joined by steps) and says that every compatible tuple of turn slots
is read (through a map, the moves of the branches crossed by the snakes of the expression) from values at the
nodes that are linked along every step by injective maps on both sides (the moves of the branches crossed) and
are fixed at the starts by the text. A strand correspondence at the trivial lifts is one of the datum
(`strandCorrespondence_of_L`); anchored strands give anchored turns at every lift
(`LiftedLetters.anchoredCL_of_correspondence`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter)
open RecordDatum (trivialLetters_readerCount)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} {code : R.Perms ↪ Fin d}
  {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool} {isStrip : ℕ → Bool}

variable (laws code X ws letterCup couponOut carries isStrip) in
/-- **A strand correspondence of a compressed expression** (Lemma 14.34) over a strand graph with nodes `N`,
steps `Step` and starts `starts`: every turn slot is read, through a map `slotMove`, from the value at its
node; along every step the values at the two ends are linked by injective maps on both sides (the moves of
the branches crossed, `stepL` at the source and `stepR` at the target); at the starts the values are read from
the text. Every compatible tuple of turn slots comes from such values. -/
structure StrandCorrespondence (c : CExpr R.signature) {N : Type} (Step : N → N → Prop) (starts : List N) where
  /-- The node of every turn slot. -/
  node : ℕ → N
  /-- The turn slot read from the value at its node, at a text tuple. -/
  slotMove : List (Fin d) → ℕ → ℕ → ℕ
  /-- The map at the source of a step, at a text tuple. -/
  stepL : List (Fin d) → N → N → ℕ → ℕ
  /-- The map at the target of a step, at a text tuple. -/
  stepR : List (Fin d) → N → N → ℕ → ℕ
  stepL_injective : ∀ y p q, Step p q → Function.Injective (stepL y p q)
  stepR_injective : ∀ y p q, Step p q → Function.Injective (stepR y p q)
  /-- The value at a start, read from the text. -/
  startVal : List (Fin d) → N → ℕ
  /-- Every compatible turn tuple is read from linked values at the nodes. -/
  vals : ∀ y t : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length →
    ReadsRange c y → StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c y t [] →
    ∃ val : N → ℕ, (∀ k (hk : k < t.length), (t.get ⟨k, hk⟩).val = slotMove y k (val (node k))) ∧
      (∀ p q, Step p q → stepL y p q (val p) = stepR y p q (val q)) ∧ (∀ s ∈ starts, val s = startVal y s)

end SymPlGH.Evaluation.Odd.Record
