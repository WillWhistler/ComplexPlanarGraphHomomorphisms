module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand

/-!
# The dual colour passing a whole string from its left (Lemma 14.51)

At a crossing wrap by a string `Y` of several letters the dual colour passes the whole string from its left by the
colour passing it from its right bent along the cup and the cap of the colour (`crossDualXW`,
`[c'₀] ++ Y → Y ++ [c'₁]`): the cup of the colour beside the identities of the dual colour and of `Y`, the colour passing
`Y` from its right between the identities of the dual colour, and the cap of the colour before the identities of `Y`
and of the dual colour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **The dual colour passing a whole string from its left** `[c'₀] ++ Y → Y ++ [c'₁]`: the cup `cA` of the colour
beside the identities of the dual colour and of `Y`, the colour passing `Y` from its right (`L`) between the identities
of the dual colour, and the cap `kA` of the colour before the identities of `Y` and of the dual colour. -/
def crossDualXW {Y : List (Fin n)} {c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁])
    (L : OExpr S ([] ++ (Y ++ [c₁])) ([c] ++ Y)) (kA : OExpr S [c'₀, c] []) :
    OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])) :=
  Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor (Expr.id Y) cA))
    (castSource (by simp : [c'₀] ++ (([] ++ (Y ++ [c₁])) ++ [c'₁]) = [c'₀] ++ (Y ++ [c₁, c'₁]))
      (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor L (Expr.id [c'₁])))
        (castSource (by simp : [c'₀, c] ++ (Y ++ [c'₁]) = [c'₀] ++ (([c] ++ Y) ++ [c'₁]))
          (Expr.tensor kA (Expr.tensor (Expr.id Y) (Expr.id [c'₁]))))))

end SymPlGH.Paper.Section14Record
