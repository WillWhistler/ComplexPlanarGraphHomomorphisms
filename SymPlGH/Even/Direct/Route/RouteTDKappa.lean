module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Even.Direct.Replay.ReplayLiveMarks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Even.Direct.LabelNodeLetters

/-!
# The typing of the oracle of the route

Lemmas 14.34 and 14.37, read in the labelled frame of Lemma 14.24: at the bounded entrance every start and circle has
the sort prescribed by its local index and lift, and a key is kept only when its sort action sends the start sorts,
after the stored decorations, to the prescribed global reader sorts, so that every key generated this way is typed.

At the route the oracle values are the values of a table over a decorated program, their members and decorations
being addresses of a list of group words (the compact values of the output with sharing, with their rails put back,
Lemmas 14.36 and 14.37). The twist of a group word is its value at the twists of the occurrence
leaves at their right lifts from
the root lift `1` (`routeWordTw`), and the start reader of a label is the reader of the variable of its first start, at
its lift offset from the root lift (`routeStart`). When every reference of the values is typed at the lift of the turn
coordinate of its first letter with the twist of its member, the decoration of the copy of a node at a lift `l` is read
at `l⁻¹ κ_i` with the first twist `κ_i` typing the node (`routeKappa`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The start reader of a label at the route** (Lemmas 14.34 and 14.37): the variable of the first start of
the label among the start marks at a variable, with its letter and its lift offset from the root lift `1`
(`CExpr.liftOffsets`); the lift `1` and the default letter `a₀ lab` of the label at a label without a start variable
(at the route the letter of the label in the program, `labelDefault`: the rails are summed letters and their labels
carry no start, Lemma 14.36). -/
def routeStart (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters) (lab : ℕ × ℕ) :
    H × Fin R₀.letters :=
  match mk.1.find? (fun s => s.1 == lab) with
  | some s =>
      match (CExpr.liftOffsets T X ws c)[s.2]? with
      | some (some a, π) => (π, a)
      | _ => (1, a₀ lab)
  | none => (1, a₀ lab)

/-- **The twist of a group word at the route**: its value at the twists of the occurrence leaves of the expression at
their right lifts from the root lift `1`. -/
def routeWordTw (c : CExpr R₀.signature) (words : List GroupWordNode) (h : ℕ) : H :=
  groupWordValue words (liftLeafTwist T (EvenProg.outPC T X ws) c) h

variable [Fintype H]

omit [Fintype H] in
/-- **The twists of the values of the group words at the leaves of a tuple are those of the route**: the twist of a
leaf at the lifts does not depend on the tuple. -/
theorem pairValue_right_route {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
    (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
    {d : ℕ} (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature) (y : List (Fin d)) (words : List GroupWordNode) :
    (fun h => (pairValue hact hmul words (liftLeaf T code (EvenProg.outPC T X ws) c y) h).right) =
      routeWordTw T X ws c words := by
  funext h
  exact liftValue_twist T hact hmul code _ c y words h

end Route

end SymPlGH.Record.Direct
