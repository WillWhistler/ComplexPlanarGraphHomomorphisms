module

public import SymPlGH.Statement.FieldKernelBasis
public import SymPlGH.Statement.FieldColumnBasis

/-!
# The linear algebra of a join of the tree of intervals, on tables

Section 15 (with $B$ having independent spanning columns of $V$ and $G=B^*B$, for each required
three-cycle operator $W$ one computes $B^*WB$ and intersects the kernels of $B^*WB-G$, obtaining an independent
column matrix $K$ of solutions; the projection of $B$ onto the common fixed space is $BK(K^*GK)^{-1}K^*G$, and
the independent columns of this product are kept with their original ambient labels), Theorem 15.20 (every
saved basis column is one ambient projected coordinate).

The join works on *blocks*: for `n` candidates and an `R` line with `c` indices, a block table is a function
`Fin n → Fin n → Fin c → Fin c → K`, the matrix elements `(c_j^* X c_{j'})(t, t')` of an operator `X`. From the
blocks of the Gram (`X = 1`), of the tests and of further operators, the join computes:

* `gtr G`: the trace Gram `tr(c_j^* c_{j'})`; `sel₁ G`: the flagged candidates (independent, spanning);
* `testArr G Wt`: the compressed tests on the flagged candidates, rows `(q, i, t, t')`;
  `kvec G Wt`: the kernel vectors of its unflagged columns (the matrix `K`);
* `gam`, `rhs`, `lam`: the trace Gram `Γ = K^* G K` and the solution `λ_α = Γ⁻¹ K^* G e_α` of the projection
  of the candidate `α` onto the span of the kernel family;
* `coef G Wt α`: the coefficients over the flagged candidates of the projected candidate `α`;
* `hgram`, `sel₂`: the trace Gram of the projected candidates and its flagged columns, the family of the node;
* `outBlocks G Wt Ot`: the blocks of an operator on the family of the node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinCore

open Matrix
open SymPlGH.Statement.FieldSolve (Flagged kerVec)
open scoped BigOperators

variable {K : Type} [Field K] (conj : K →+* K) {c : ℕ}

/-- Block tables of `n` candidates on an `R` line with `c` indices. -/
abbrev Blocks (K : Type) (c n : ℕ) := Fin n → Fin n → Fin c → Fin c → K

/-- **The trace Gram** `tr(c_j^* c_{j'})` from the Gram blocks. -/
def gtr {n : ℕ} (G : Blocks K c n) : Matrix (Fin n) (Fin n) K := Matrix.of fun j j' => ∑ t, G j j' t t

open scoped Classical in
/-- The flagged columns of a square matrix, in increasing order. -/
def flagSel {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : List (Fin n) := (List.finRange n).filter fun j => Flagged M j

/-- **The flagged candidates**: the columns of the trace Gram not in the span of the earlier ones. -/
def sel₁ {n : ℕ} (G : Blocks K c n) : List (Fin n) := flagSel (gtr G)

/-- The index of a row `(q, i, t, t')` of the test matrix. -/
def rowEquiv (q s c : ℕ) : Fin q × Fin s × Fin c × Fin c ≃ Fin (q * (s * (c * c))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

/-- **The compressed tests on the flagged candidates**: at the row `(q, i, t, t')` and the column `j`, the entry
`(c_i^* W_q c_j − c_i^* c_j)(t, t')`. -/
def testArr {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) :
    Matrix (Fin (q * ((sel₁ G).length * (c * c)))) (Fin (sel₁ G).length) K :=
  Matrix.of fun r j =>
    let x := (rowEquiv q (sel₁ G).length c).symm r
    Wt x.1 ((sel₁ G).get x.2.1) ((sel₁ G).get j) x.2.2.1 x.2.2.2 -
      G ((sel₁ G).get x.2.1) ((sel₁ G).get j) x.2.2.1 x.2.2.2

open scoped Classical in
/-- The unflagged columns of the test matrix, in increasing order. -/
def kerSel {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) : List (Fin (sel₁ G).length) :=
  (List.finRange _).filter fun k => ¬ Flagged (testArr G Wt) k

/-- **The kernel vectors** of the unflagged columns of the test matrix (the matrix `K`). -/
def kvec {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) :
    Fin (kerSel G Wt).length → Fin (sel₁ G).length → K :=
  fun k => kerVec (testArr G Wt) ((kerSel G Wt).get k)

/-- **The trace Gram of the kernel family**, `Γ = K^* G K`. -/
def gam {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) :
    Matrix (Fin (kerSel G Wt).length) (Fin (kerSel G Wt).length) K :=
  Matrix.of fun k l => ∑ j, ∑ j', conj (kvec G Wt k j) * kvec G Wt l j' *
    gtr G ((sel₁ G).get j) ((sel₁ G).get j')

/-- The right side `K^* G e_α` of the projection of the candidate `α`. -/
def rhs {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (α : Fin n) :
    Fin (kerSel G Wt).length → K :=
  fun k => ∑ j, conj (kvec G Wt k j) * gtr G ((sel₁ G).get j) α

/-- **The coordinates of the projected candidate `α` over the kernel family**: `λ_α = Γ⁻¹ K^* G e_α`. -/
def lam {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (α : Fin n) :
    Fin (kerSel G Wt).length → K :=
  (gam conj G Wt)⁻¹ *ᵥ rhs conj G Wt α

/-- **The coefficients of the projected candidate `α` over the flagged candidates**: `(λ_α K)_j`. -/
def coef {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (α : Fin n) :
    Fin (sel₁ G).length → K :=
  fun j => ∑ k, lam conj G Wt α k * kvec G Wt k j

/-- **The trace Gram of the projected candidates.** -/
def hgram {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun α β => ∑ j, ∑ j', conj (coef conj G Wt α j) * coef conj G Wt β j' *
    gtr G ((sel₁ G).get j) ((sel₁ G).get j')

/-- **The family of the node**: the flagged projected candidates. -/
def sel₂ {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) : List (Fin n) :=
  flagSel (hgram conj G Wt)

/-- **The blocks of an operator on the family of the node**: for the operator with candidate blocks `Ot`,
`∑_{j, j'} conj(coef_{s j}) coef_{s' j'} Ot_{j j'}`. -/
def outBlocks {n q : ℕ} (G : Blocks K c n) (Wt : Fin q → Blocks K c n) (Ot : Blocks K c n) :
    Blocks K c (sel₂ conj G Wt).length :=
  fun s s' t t' => ∑ j, ∑ j', conj (coef conj G Wt ((sel₂ conj G Wt).get s) j) *
    coef conj G Wt ((sel₂ conj G Wt).get s') j' * Ot ((sel₁ G).get j) ((sel₁ G).get j') t t'

end SymPlGH.Evaluation.Odd.Record.JoinCore
