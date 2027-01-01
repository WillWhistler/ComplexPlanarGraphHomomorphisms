module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus
public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The subexpression at a compressed path and its first variable (Lemma 14.36)

`VarsAt d c p i`: the expression `d` is the subexpression of `c` at the compressed path `p`, and `i` is the index of
its first variable; the variables of `d` then lie among those of `c` (`VarsAt.bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

/-- The subexpression at a compressed path, with the index of its first variable. -/
inductive VarsAt {n : ℕ} {S : CouponSignature n} (d : CExpr S) : CExpr S → List Step → ℕ → Prop
  | here : VarsAt d d [] 0
  | compL {f g : CExpr S} {p : List Step} {i : ℕ} :
      VarsAt d f p i → VarsAt d (.comp f g) (.compL :: p) i
  | compR {f g : CExpr S} {p : List Step} {i : ℕ} :
      VarsAt d g p i → VarsAt d (.comp f g) (.compR :: p) ((CExpr.varKinds f).length + i)
  | tensorL {f g : CExpr S} {p : List Step} {i : ℕ} :
      VarsAt d f p i → VarsAt d (.tensor f g) (.tens_l :: p) i
  | tensorR {f g : CExpr S} {p : List Step} {i : ℕ} :
      VarsAt d g p i → VarsAt d (.tensor f g) (.tens_r :: p) ((CExpr.varKinds f).length + i)

variable {n : ℕ} {S : CouponSignature n} {d c : CExpr S} {p : List Step} {i : ℕ}

theorem VarsAt.bound (h : VarsAt d c p i) :
    i + (CExpr.varKinds d).length ≤ (CExpr.varKinds c).length := by
  induction h <;> simp only [CExpr.varKinds, List.length_append, Nat.zero_add] <;> omega


end SymPlGH.Paper.Section14Record
