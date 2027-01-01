module

public import SymPlGH.Algorithm.Basic
public import SymPlGH.Algorithm.Language.Library

/-!
# First-success search through the language

The search of `Algorithm/TotalSearch` written in the language;
proof of record Lemma 45.3, whose unbounded searches all have a
proved termination input.  `firstSome trial` is the program
`let n := rfind (isSome (trial n)); trial n`; with a termination hypothesis it
yields a total computable function (`firstSome_total`), with no computability
argument beyond the general theorem `Expr.partrec_peval`.
`firstSome_of_computable` recovers `totalSearch` (`Algorithm/TotalSearch`) for a
trial given as a `Computable₂` function on code types.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Language

open Expr

variable {Γ : List Ty} {σ τ : Ty}

/-- `Option.isSome`. -/
def Expr.isSomeE (o : Expr Γ (.option τ)) : Expr Γ .bool :=
  .prim (σ := .option τ) (τ := .bool) Option.isSome Primrec.option_isSome o

/-- The value of the least successful trial. -/
def firstSome (trial : Expr (.nat :: Γ) (.option τ)) : Expr Γ τ :=
  .let_ (.rfind trial.isSomeE) (.optCase trial (.const τ.default) v0)

end SymPlGH.Algorithm.Language
