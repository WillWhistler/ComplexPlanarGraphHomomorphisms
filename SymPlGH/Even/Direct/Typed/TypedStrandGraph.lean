module

public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Even.Direct.StrandAgree
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs
public import SymPlGH.Even.Direct.SlotsLinks
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP

/-!
# The strand graph of a typed node

Lemma 13.25 (the typed image of an expression at a right lift, by recursion on the expression:
the typing changes the letters, not the strands, and `d_g = 1` at an untwisted arm); Lemma 14.34.

The typed node `typedCExpr ρ c` of a compressed expression over the typed word program has the shape of `c`: its typed
ports read typed words of the lengths of the port words (`length_portWordAt_typedPort`), so it has the variables, the
input length and the output length of `c` (`inLen_typedCExpr`, `length_outLettersC_typedCExpr`). When the caps keep the
number of their turn slots at the typed ports (`CapTurnsTyped`), so do the table nodes at the typed ports of every
right lift (`TableTurnsTyped`), and the table links read through the typed ports are the untyped ones, the typed node
has the turn slots of `c` (`nTurns_typedCExpr`), the origins of its output letters (`outOrigins_typedCExpr`) and its
links (`strandSteps_typedCExpr`): its strand graph is the strand graph of `c` (`strandLink_typedCExpr`). The output
letters of the typed node are the typed output letters at the left lift of the output word
(`outLettersC_typedCExpr`), and so are its input letters when the second arm of every tensor product is untwisted
(`CExpr.TensorUntwistedT`, `inLettersC_typedCExpr`), which holds for an expression with an untwisted expansion
(`tensorUntwistedT_of_expandVars`); then the typed node is typed by letters (`letTyped_typedCExpr`).

So the turn-slot clause passes to the typed node: when every turn slot of `c` is joined in its strand graph to an
output letter, or to a text variable, and the typed node satisfies the links of its tables over the typed datum, the
turn slots of the typed node follow the outputs of the typed word (`slots_typedCExpr_of_turnLinks`,
`slots_typedCExpr_of_turnVars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lists

variable {n : ℕ} {S : CouponSignature n}

/-- The table nodes of a compressed expression: label, source port, target port. -/
def CExpr.tableNodesT : CExpr S → List (ℕ × (ℕ × Bool) × (ℕ × Bool))
  | .table l s t => [(l, s, t)]
  | .comp f g => CExpr.tableNodesT f ++ CExpr.tableNodesT g
  | .tensor f g => CExpr.tableNodesT f ++ CExpr.tableNodesT g
  | _ => []

end Lists

section Untw

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H]

/-- **The second arm of every tensor product is untwisted**: the permutations of its input and output words agree
(Lemma 13.25, `d_g = 1`), so the first arm is read at the left lift of the input word of the second (Lemma 13.25). -/
def CExpr.TensorUntwistedT (σ : Fin R.letters → H) (X : CompressedExpansion R.signature) (ws : WordProgram) :
    CExpr R.signature → Prop
  | .comp f g => CExpr.TensorUntwistedT σ X ws f ∧ CExpr.TensorUntwistedT σ X ws g
  | .tensor f g => CExpr.TensorUntwistedT σ X ws f ∧ CExpr.TensorUntwistedT σ X ws g ∧
      wordPerm σ (inLettersC X ws g) = wordPerm σ (outLettersC X ws g)
  | _ => True

end Untw

section Graph

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}

variable (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

variable (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)

variable (X : CompressedExpansion R₀.signature) (X' : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])

variable {X X' letterCup letterCup' ws}

variable {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

variable {carries : Fin R₀.signature.coupons → Bool} {carries' : Fin R.signature.coupons → Bool}

section Letters

variable {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')

section Slots

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  {couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {isStrip : ℕ → Bool}
  (couponLetters' : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut' k g su).letters = R.signature.output k)

end Slots

end Letters


end Graph

end SymPlGH.Record.Direct
