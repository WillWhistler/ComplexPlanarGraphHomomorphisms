module

public import SymPlGH.Even.Direct.Table.TableWordFoldReps
public import SymPlGH.Even.Direct.WordCupAppend

/-!
# The transport through a concatenation

Lemma 14.13 (the transport `β_{X,M}` of a current through a whole old word) and Lemma 14.37
(along a reused word each result is stored by word node). The transport of the current `M` through
`X₁ X₂` passes the current through `X₂` first and then, as the running current `trW X₂ M`, through `X₁`
(`transportSplit`). The split represents the entries of the transport through the concatenation
(`mapRep_transportSplit`, from `transportEntry_append`), so it has the value of the transport fold
(`value_transportFold_append`). The transport of a word of the program is therefore computed from the
transports of the parts of its node, the running current being part of the key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

/-- The middle of the split transport word regroups as `X₁`, then the closing letter at the current
    transported along `X₂`, then `X₂`. -/
theorem transportSplit_mid (X₁ X₂ : Word) (M : ℕ) :
    (X₁.map lo ++ [cl (trW tr X₂ M)]) ++ X₂.map lo = X₁.map lo ++ (cl (trW tr X₂ M) :: X₂.map lo) := by simp

/-- The source of the split transport word is the letters of `X₁ ++ X₂` followed by the closing
    letter at `M`. -/
theorem transportSplit_source (X₁ X₂ : Word) (M : ℕ) :
    X₁.map lo ++ (X₂.map lo ++ [cl M]) = (X₁ ++ X₂).map lo ++ [cl M] := by simp

/-- The target of the split transport word is the closing letter at the current transported along
    `X₁ ++ X₂`, followed by the letters of `X₁ ++ X₂`. -/
theorem transportSplit_target (X₁ X₂ : Word) (M : ℕ) :
    (cl (trW tr X₁ (trW tr X₂ M)) :: X₁.map lo) ++ X₂.map lo = cl (trW tr (X₁ ++ X₂) M) :: (X₁ ++ X₂).map lo := by
  rw [trW_append]; simp

/-- The composite of the split transport, before retyping: the current through `X₂`, then through `X₁`. -/
def transportSplitCore (X₁ X₂ : Word) (M : ℕ) :
    OExpr S (X₁.map lo ++ (X₂.map lo ++ [cl M])) ((cl (trW tr X₁ (trW tr X₂ M)) :: X₁.map lo) ++ X₂.map lo) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (X₁.map lo))
      (transportFold lo cl tr tp tin tout X₂ M))
    (castSource (transportSplit_mid lo cl tr X₁ X₂ M)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (transportFold lo cl tr tp tin tout X₁ (trW tr X₂ M))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (X₂.map lo))))

/-- **The transport through a concatenation, split at the concatenation** (Section 14). -/
def transportSplit (X₁ X₂ : Word) (M : ℕ) :
    OExpr S ((X₁ ++ X₂).map lo ++ [cl M]) (cl (trW tr (X₁ ++ X₂) M) :: (X₁ ++ X₂).map lo) :=
  castTarget (transportSplit_target lo cl tr X₁ X₂ M)
    (castSource (transportSplit_source lo cl X₁ X₂ M) (transportSplitCore lo cl tr tp tin tout X₁ X₂ M))

section Values

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

variable {lo cl tr tp tin tout}

end Values

end SymPlGH.Record.Direct
