module

public import SymPlGH.Decision.Spaces.Diagram

/-!
# Row expressions of the leaves and their generated values

Section 43 (the rows `U = B_{U,a} u_a`; a representative is indexed by its input line, so
each coefficient slot occurs at just one `g`; one leaf per transport
class; in the scalar initial opening all row expressions are actual
states on `A` words up to scale, since joins are tensor products and the last row inserts a state between
the outputs of a coordinate cup).

A row expression of the scalar line is the unit, an entry of the palette, the join of two expressions, the
bend of an expression into a cup, or a scalar multiple (`LeafExpr`). On an alphabet with one letter, its
word (`LeafExpr.word`) and its value (`LeafExpr.eval`) at given palette states and a given cup are defined by
recursion: the join is the tensor product, the bend inserts the state between the two outputs of the cup,
`((1 ⊗ u) ⊗ 1) · cup`. When the palette states and the cup are generated, the value of every row
expression is generated (`LeafExpr.eval_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- **A row expression of the scalar line** (for Theorem 43.9): the unit, an entry of the palette, the join
of two expressions, the bend of an expression into a cup, a scalar multiple. -/
inductive LeafExpr where
  | unit : LeafExpr
  | pal : ℕ → LeafExpr
  | join : LeafExpr → LeafExpr → LeafExpr
  | bend : LeafExpr → LeafExpr
  | smul : ℂ → LeafExpr → LeafExpr

namespace LeafExpr

variable (pw : ℕ → Word Unit)

/-- The word of a row expression: the words of the palette entries are `pw`, a join is the tensor word and
a bend puts the word of the inserted state between two letters. -/
def word : LeafExpr → Word Unit
  | unit => .empty
  | pal k => pw k
  | join a b => .tensor (word a) (word b)
  | bend a => .tensor (.tensor (.letter ()) (word a)) (.letter ())
  | smul _ a => word a

variable {F : Alphabet Unit} (pv : ∀ k, Word.Mat F.dim .empty (pw k))
  (cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ())))

/-- **The value of a row expression** at the palette states `pv` and the cup. -/
def eval : (e : LeafExpr) → Word.Mat F.dim .empty (e.word pw)
  | unit => (1 : Word.Mat F.dim .empty .empty)
  | pal k => pv k
  | join a b => (eval a ⊗ₖ eval b) * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ
  | bend a => (((1 : Matrix (Index F.dim (.letter ())) (Index F.dim (.letter ())) ℂ) ⊗ₖ eval a) ⊗ₖ
      (1 : Matrix (Index F.dim (.letter ())) (Index F.dim (.letter ())) ℂ)) *
      (((ofEquiv (Equiv.prodUnique (Index F.dim (.letter ())) Unit))ᴴ ⊗ₖ
        (1 : Matrix (Index F.dim (.letter ())) (Index F.dim (.letter ())) ℂ)) * cup)
  | smul c a => c • eval a

variable {pw pv cup}

/-- **Generated palette states and a generated cup give generated values of all row expressions**
(Section 43: joins are tensor products, a bend inserts a state between the outputs of a cup). -/
theorem eval_mem (hpal : ∀ k, pv k ∈ F.homSpan .empty (pw k))
    (hcup : cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ()))) :
    ∀ e : LeafExpr, e.eval pw pv cup ∈ F.homSpan .empty (e.word pw)
  | unit => F.one_mem .empty
  | pal k => hpal k
  | join a b => F.comp_mem (F.adjoint_mem (F.read_mem (.unitL .empty)))
      (F.tensor_mem (eval_mem hpal hcup a) (eval_mem hpal hcup b))
  | bend a => F.comp_mem
      (F.comp_mem hcup (F.tensor_mem (F.adjoint_mem (F.read_mem (.unitR (.letter ())))) (F.one_mem _)))
      (F.tensor_mem (F.tensor_mem (F.one_mem _) (eval_mem hpal hcup a)) (F.one_mem _))
  | smul c a => (F.homSpan _ _).smul_mem c (eval_mem hpal hcup a)

end LeafExpr

end SymPlGH.Decision.Spaces
