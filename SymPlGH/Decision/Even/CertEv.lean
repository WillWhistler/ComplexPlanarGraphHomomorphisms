module

public import SymPlGH.Decision.Even.CertCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# Evaluating the token lists of the even certificate

See Section 42. The identities of
the even certificate are postfix token lists of matrix expressions (`mres`). A token list *evaluates*
to a sized value (`Ev`) when, run from any stack, it pushes exactly that value. Slots and identities
evaluate to their matrices; `bin a b op` evaluates to the product, Kronecker product or sum of the
values of `a` and `b` when their sizes fit (`Ev.mul`, `Ev.kron`, `Ev.add`), and a token list that
evaluates has that value as its result (`Ev.mres`).
-/

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

variable {α : Type} (o : MOps α) (rows cols : ℕ → ℕ)

/-- A token list pushes the value `x` on every stack. -/
def Ev (ts : List MTok) (x : ℕ × ℕ × α) : Prop :=
  ∀ st, ts.foldl (mstep o rows cols) (some st) = some (x :: st)

variable {o rows cols}

/-- If a token expression evaluates to `x`, the matrix stack machine returns `x`. -/
theorem Ev.mres {ts : List MTok} {x : ℕ × ℕ × α} (h : Ev o rows cols ts x) : mres o rows cols ts = some x := by
  unfold SymPlGH.Decision.Compile.Bal.mres; rw [h []]

/-- A slot token evaluates to the matrix of the slot with its dimensions. -/
theorem ev_slot (k : ℕ) : Ev o rows cols (slotTok k) (rows k, cols k, o.mat k) := fun _ => rfl

/-- An identity token evaluates to the `n × n` identity. -/
theorem ev_id (n : ℕ) : Ev o rows cols [(1, n, 0)] (n, n, o.idm n) := fun _ => rfl

/-- If `a` and `b` evaluate to composable matrices, their product token expression evaluates to the
    product. -/
theorem Ev.mul {a b : List MTok} {x y : ℕ × ℕ × α} (ha : Ev o rows cols a x) (hb : Ev o rows cols b y)
    (h : x.2.1 = y.1) : Ev o rows cols (bin a b 2) (x.1, y.2.1, o.mul x.1 x.2.1 y.2.1 x.2.2 y.2.2) := by
  intro st
  simp only [bin, List.foldl_append, ha st, hb (x :: st), List.foldl_cons, List.foldl_nil, mstep, h, ↓reduceIte]

/-- If `a` and `b` evaluate to matrices, their Kronecker token expression evaluates to the
    Kronecker product. -/
theorem Ev.kron {a b : List MTok} {x y : ℕ × ℕ × α} (ha : Ev o rows cols a x) (hb : Ev o rows cols b y) :
    Ev o rows cols (bin a b 3) (x.1 * y.1, x.2.1 * y.2.1, o.kron x.1 x.2.1 y.1 y.2.1 x.2.2 y.2.2) := by
  intro st
  simp only [bin, List.foldl_append, ha st, hb (x :: st), List.foldl_cons, List.foldl_nil, mstep]

/-- If `a` and `b` evaluate to matrices of the same size, their sum token expression evaluates to
    the sum. -/
theorem Ev.add {a b : List MTok} {x y : ℕ × ℕ × α} (ha : Ev o rows cols a x) (hb : Ev o rows cols b y)
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) :
    Ev o rows cols (bin a b 5) (x.1, x.2.1, o.add x.1 x.2.1 x.2.2 y.2.2) := by
  intro st
  simp only [bin, List.foldl_append, ha st, hb (x :: st), List.foldl_cons, List.foldl_nil, mstep, h1, h2,
    and_self, ↓reduceIte]

/-- If `a` evaluates to a matrix, `a` followed by an adjoint token evaluates to its adjoint. -/
theorem Ev.adj {a : List MTok} {x : ℕ × ℕ × α} (ha : Ev o rows cols a x) :
    Ev o rows cols (a ++ [(4, 0, 0)]) (x.2.1, x.1, o.adj x.1 x.2.1 x.2.2) := by
  intro st
  simp only [List.foldl_append, ha st, List.foldl_cons, List.foldl_nil, mstep]

/-- Evaluation of token expressions respects equality of results. -/
theorem Ev.congr {ts : List MTok} {x y : ℕ × ℕ × α} (h : Ev o rows cols ts x) (e : x = y) :
    Ev o rows cols ts y := e ▸ h

end SymPlGH.Decision.Even.Cert
