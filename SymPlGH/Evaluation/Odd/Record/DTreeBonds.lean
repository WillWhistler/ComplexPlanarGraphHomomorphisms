module

public import SymPlGH.Evaluation.Odd.Record.DTree
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Control.Applicative
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.DSimpPercent

/-!
# Trees of bounded tensors with bonds along their leaves

Lemmas 12.8 and 12.9 (the tree rule: the ports have the bounded multiplicity spaces with the two boundary block
indices, and each child fills a consecutive interval of the contour), Theorem 15.20 and Lemma 15.23.

A tree of bounded tensors (`DTree`) is contracted against a chain of bounded matrices along its leaves, one matrix per
leaf and leaf index (`prodL`). The bond value of a subtree at an input index is the sum over its leaf indices of its
value times the product of the matrices of its leaves (`semB`): a matrix between the two bonds at the ends of the
interval of its leaves. Since the leaves of the children of a node fill consecutive intervals, the bond value of a
node is the sum over the indices of its children of its coefficient times the product of the bond values of its
children, in order (`semBL_cons`, `semBL_nil`); the bond value of a leaf is its matrix (`semB_leaf`).

* `codeSet`, `sum_codeSet_append`, `prodL`, `prodL_append`.
* `semB`, `semBL`, `semB_leaf`, `semB_node`, `semBL_nil`, `semBL_cons`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

namespace DTree

/-! ## Lists of codes below given dimensions -/

/-- **The lists of codes below the given dimensions**, entry by entry. -/
def codeSet : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | d :: ds => ((Finset.range d) ×ˢ codeSet ds).image fun p => p.1 :: p.2

/-- Prepending is injective on pairs. -/
theorem codeSet_cons_injective :
    Function.Injective fun p : ℕ × List ℕ => p.1 :: p.2 := by
  rintro ⟨a, l⟩ ⟨b, m⟩ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

/-- A sum over the codes of `d :: ds` splits into the first code and the rest. -/
theorem sum_codeSet_cons {M : Type} [AddCommMonoid M] (d : ℕ) (ds : List ℕ) (f : List ℕ → M) :
    ∑ ls ∈ codeSet (d :: ds), f ls = ∑ j ∈ Finset.range d, ∑ ls ∈ codeSet ds, f (j :: ls) := by
  rw [codeSet, Finset.sum_image fun p _ q _ h => codeSet_cons_injective h, Finset.sum_product]

/-- A sum over the codes of the empty list is the value at `[]`. -/
theorem sum_codeSet_nil {M : Type} [AddCommMonoid M] (f : List ℕ → M) :
    ∑ ls ∈ codeSet [], f ls = f [] := by
  simp [codeSet]

/-- The codes of `ds` have the length of `ds`. -/
theorem length_of_mem_codeSet : ∀ (ds : List ℕ) {ls : List ℕ}, ls ∈ codeSet ds → ls.length = ds.length
  | [], ls, h => by simp [codeSet] at h; simp [h]
  | d :: ds, ls, h => by
    simp only [codeSet, Finset.mem_image, Finset.mem_product, Finset.mem_range] at h
    obtain ⟨⟨j, l⟩, ⟨-, hl⟩, rfl⟩ := h
    simp [length_of_mem_codeSet ds hl]

/-- **Sums over the codes of a concatenation** split into sums over the two parts. -/
theorem sum_codeSet_append {M : Type} [AddCommMonoid M] :
    ∀ (ds₁ ds₂ : List ℕ) (f : List ℕ → M),
      ∑ ls ∈ codeSet (ds₁ ++ ds₂), f ls = ∑ ls₁ ∈ codeSet ds₁, ∑ ls₂ ∈ codeSet ds₂, f (ls₁ ++ ls₂)
  | [], ds₂, f => by rw [List.nil_append, sum_codeSet_nil]; rfl
  | d :: ds₁, ds₂, f => by
    rw [List.cons_append, sum_codeSet_cons, sum_codeSet_cons]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_codeSet_append ds₁ ds₂ (fun ls => f (j :: ls))]
    rfl

/-! ## Products of leaf matrices -/

variable {K : Type} [CommRing K] {β : Type} [Fintype β] [DecidableEq β]

/-- **The product of the leaf matrices** of the codes `ls`, the leaves numbered from `p` on, from left to right. -/
def prodL (M : ℕ → ℕ → Matrix β β K) : ℕ → List ℕ → Matrix β β K
  | _, [] => 1
  | p, j :: ls => M p j * prodL M (p + 1) ls

/-- The product along `ls₁ ++ ls₂` from `p` is the product along `ls₁` from `p` times the product
    along `ls₂` from `p + |ls₁|`. -/
theorem prodL_append (M : ℕ → ℕ → Matrix β β K) :
    ∀ (p : ℕ) (ls₁ ls₂ : List ℕ), prodL M p (ls₁ ++ ls₂) = prodL M p ls₁ * prodL M (p + ls₁.length) ls₂
  | p, [], ls₂ => by simp [prodL]
  | p, j :: ls₁, ls₂ => by
    rw [List.cons_append, prodL, prodL, prodL_append M (p + 1) ls₁ ls₂, Matrix.mul_assoc, List.length_cons,
      show p + 1 + ls₁.length = p + (ls₁.length + 1) by omega]

/-! ## The bond value of a tree -/

variable (A : DAlphabet K) (M : ℕ → ℕ → Matrix β β K)

/-- **The bond value of a tree** at the input index `e`, its root edge of dimension `d` and its leaves numbered from
`p` on: the sum over the leaf codes of the value of the tree times the product of the leaf matrices. -/
def semB (d : ℕ) (T : DTree A.node) (p e : ℕ) : Matrix β β K :=
  ∑ ls ∈ codeSet (leafDims A d T), sem A T e ls • prodL M p ls

/-- **The bond value of a node from its first children**: the partial list `pre` of the indices of the children
before `cs`, the leaves of `cs` numbered from `p` on. -/
def semBL (k : A.node) (e : ℕ) (pre : List ℕ) (ts : List A.edge) (cs : List (DTree A.node)) (p : ℕ) :
    Matrix β β K :=
  ∑ ls ∈ codeSet (leafDimsL A ts cs), semL A k e pre ts cs ls • prodL M p ls

/-- **The bond value of a leaf** is its matrix at the input index, below the dimension of its edge. -/
theorem semB_leaf (d p e : ℕ) : semB A M d leaf p e = if e < d then M p e else 0 := by
  rw [semB, leafDims, sum_codeSet_cons]
  simp only [sum_codeSet_nil, sem, prodL, Matrix.mul_one, List.cons.injEq, and_true, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_range]

/-- The bond value of a node is that of its children from the empty list of indices. -/
theorem semB_node (d : ℕ) (k : A.node) (cs : List (DTree A.node)) (p e : ℕ) :
    semB A M d (node k cs) p e = semBL A M k e [] (A.outputs k) cs p := rfl

/-- **After the last child** the bond value is the coefficient times the identity. -/
theorem semBL_nil (k : A.node) (e : ℕ) (pre : List ℕ) (p : ℕ) :
    semBL A M k e pre [] [] p = A.coeff k e pre • (1 : Matrix β β K) := by
  rw [semBL, leafDimsL, sum_codeSet_nil, semL, prodL]
  simp

/-- **The next child**: the sum over its index of its bond value times the bond value of the remaining children,
whose leaves follow its leaves. -/
theorem semBL_cons (k : A.node) (e : ℕ) (pre : List ℕ) (t : A.edge) (ts : List A.edge) (c : DTree A.node)
    (cs : List (DTree A.node)) (p : ℕ) (hc : WF A c) :
    semBL A M k e pre (t :: ts) (c :: cs) p =
      ∑ j ∈ Finset.range (A.dim t), semB A M (A.dim t) c p j * semBL A M k e (pre ++ [j]) ts cs (p + c.leaves) := by
  have key : ∀ ls₁ ∈ codeSet (leafDims A (A.dim t) c), ∀ ls₂ : List ℕ,
      semL A k e pre (t :: ts) (c :: cs) (ls₁ ++ ls₂) • prodL M p (ls₁ ++ ls₂) =
        ∑ j ∈ Finset.range (A.dim t), (sem A c j ls₁ • prodL M p ls₁) *
          (semL A k e (pre ++ [j]) ts cs ls₂ • prodL M (p + c.leaves) ls₂) := by
    intro ls₁ h₁ ls₂
    have hlen : ls₁.length = c.leaves := by
      rw [length_of_mem_codeSet _ h₁, length_leafDims A _ c hc]
    rw [semL, List.take_left' hlen, List.drop_left' hlen, prodL_append, hlen, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  rw [semBL, leafDimsL, sum_codeSet_append (M := Matrix β β K)]
  rw [Finset.sum_congr rfl fun ls₁ h₁ => Finset.sum_congr rfl fun ls₂ _ => key ls₁ h₁ ls₂]
  simp only [semB, semBL, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext ls₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

end DTree

end SymPlGH.Evaluation.Odd.Record
