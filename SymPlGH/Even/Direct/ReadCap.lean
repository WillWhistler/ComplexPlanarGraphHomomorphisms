module

public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.RecordCompressed

/-!
# The genuine cups and caps of words read by reader layers

Lemma 14.34 (genuine cups and caps carry no
positions). The read cup of a word `w` is its genuine cup followed by a layer of readers on `w wᵛ`
(`readCup`): it is read at its output, where the positions of the strands through it are read. The read
cap is a layer of readers on `wᵛ w` followed by its genuine cap (`readCap`): it is read at its input, its
output being empty.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)

/-- **The read cup of a word** (Section 14): its genuine cup followed by a layer of readers on `w wᵛ`. -/
def readCup (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)]) (w : Word) :
    OExpr S [] ((w ++ WordNode.dualWord w).map lo) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (wordCup lo letterCup w) (readsOn _)

/-- **The read cap of a word** (Section 14): a layer of readers on `wᵛ w` followed by its genuine cap. -/
def readCap (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []) (w : Word) :
    OExpr S ((WordNode.dualWord w ++ w).map lo) [] :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn _) (wordCap lo letterCap w)

end SymPlGH.Record.Direct
