module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Structure`

Notations that several files of `SymPlGH/Evaluation/Odd/Structure` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.ShoreSide.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place
where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.ShoreSide.Notation.ισ_ιτ_etc

set_option hygiene false in
/-- `sw` abbreviates `carrierHom O.res hV hp hf pW' pW`. -/
scoped notation "sw" => carrierHom O.res hV hp hf pW' pW

set_option hygiene false in
/-- `ιτ` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "ιτ" => BimCat.cutι (τ.pos O hV i') (τ.pos_central O hV i') (carrierData O.res τ.W hV hp pW').letter
  (τ.pos_idem O hV i') (τ.pos_star O hV i')

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory in
/-- `jT` abbreviates a term built from `x`. -/
scoped notation "jT" => x ≫ BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫
  (((ιτ) ≫ (sw)) ⊗ₘ BimCat.conjHom ((ιτ) ≫ (sw)))

set_option hygiene false in
/-- `ισ` abbreviates a term built from `BimCat.cutι`. -/
scoped notation "ισ" => BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
  (σ.pos_idem O hV i) (σ.pos_star O hV i)

end SymPlGH.Evaluation.Odd.ShoreSide.Notation.ισ_ιτ_etc

namespace SymPlGH.Evaluation.Odd.ShoreSide.Notation.pUc

set_option hygiene false in
/-- `pUc` abbreviates `passesCarrier_unitC O.res hV hp`. -/
scoped notation "pUc" => passesCarrier_unitC O.res hV hp

end SymPlGH.Evaluation.Odd.ShoreSide.Notation.pUc
