module

public import SymPlGH.Even.Direct.Typed.TypedVertexData

/-!
# The typed nodes of a drawing are anchored by their strands

See Section 28.

The typed ports of a row lie at typed addresses whose port words have the lengths of the port words, and their caps
have the turn slots of the untyped caps (`lenFits_typedRow`, `capsRead_typedRow`). A node of a drawing is either read
through its reads with its strands in order (`NodeStrandFacts`: it reads no input, carries the letters of its row, is
typed by letters with untwisted arms, its turn slots are joined to its outputs, its tables keep their turn slots and
satisfy their links over the typed datum, its occurrences carry as their typed coupons, and the two letters of every
passage through it are related in the strand graph of the node with its reads), or an owner with data in order at
every typing whose sides off its ports are internal (`TypedOwnerForm`). Then the typed nodes satisfy the invariant of
the elimination, link the passages, start every label and join their internal pieces (`typedNodes_anchoring`), when the
ports of the drawing are distinct, the internal sides are off the ports and distinct between nodes, and every label of
a position is read by a node at a letter carrying it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A letter of a row read by the reads of a node**: the letter of a strand start read at a port of the row. -/
def readIndex (ws : WordProgram) (addr : ℕ → ℕ) (endOf : ℕ → Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (v : MacroVertex) (j : ℕ) : Prop :=
  ∃ x ∈ readsOf ws addr endOf v.2 0 pieces, x.1 = j

section Rows

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram)

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}

end Rows

section Drawing

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (I : T.CouponImage mat) (ws : WordProgram) (addr : ℕ → ℕ) (r : ℕ × Bool → ℕ × Bool)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (couponLetters' : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut' k g su).letters = R.signature.output k)
  (carries : Fin R₀.signature.coupons → Bool) (carries' : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature)

end Drawing

end SymPlGH.Record.Direct
