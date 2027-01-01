module

public import SymPlGH.Paper.Section14PlusCrossDualWord

/-! # Values of genuine cup and cap expressions on equal letters -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {b c c' : Fin R.letters}

theorem value_cup_delta {cA : OExpr R.signature [] [c, c']} (hcupG : CupsGenuine R)
    (e : c = b) (e' : c' = R.dual b)
    (h : HEq (Expr.value R.letterDim R.signatureMat cA) (letterCupMat R b)) :
    ∀ y o, Expr.value R.letterDim R.signatureMat cA (y, (o, ())) () = if y.val = o.val then 1 else 0 := by
  subst c c'
  rw [eq_of_heq h]
  exact hcupG b

theorem value_cap_delta {kA : OExpr R.signature [c', c] []} (hcapG : CapsGenuine R)
    (e : c = b) (e' : c' = R.dual b)
    (h : HEq (Expr.value R.letterDim R.signatureMat kA) (letterCapMat R b)) :
    ∀ i x, Expr.value R.letterDim R.signatureMat kA () (i, (x, ())) = if i.val = x.val then 1 else 0 := by
  subst c c'
  rw [eq_of_heq h]
  exact hcapG b


end SymPlGH.Paper.StepsDiscs
