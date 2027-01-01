module

public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.WordPerm

/-!
# Products of block spinors on a concatenated word

See Section 15.

The Koszul exponent of a list of positions (`invSum`) counts the pairs out of order. On a
concatenation whose first part lies before the second it is the sum of the two exponents
(`invSum_append`). Hence the coordinate of a product of block spinors on `U₁ ++ U₂`, the blocks of
`U₂` shifted by `|U₁|`, is the product of the two coordinates (`blockProductC_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-- **The Koszul exponent of an order of positions** for the parities `par`. -/
def invSum (par : ℕ → ZMod 2) (order : List ℕ) : ZMod 2 :=
  ∑ a : Fin order.length, ∑ b : Fin order.length,
    if a < b ∧ order[b] < order[a] then par order[a] * par order[b] else 0

/-- The inversion sum of the empty order is `0`. -/
theorem invSum_nil (par : ℕ → ZMod 2) : invSum par [] = 0 := by simp [invSum]

/-- The inversion sum of `x :: o` adds the parity products of `x` with the smaller entries of `o`. -/
theorem invSum_cons (par : ℕ → ZMod 2) (x : ℕ) (o : List ℕ) :
    invSum par (x :: o) = (o.map fun y => if y < x then par x * par y else 0).sum + invSum par o := by
  unfold invSum
  simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, List.getElem_cons_zero,
    List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, false_and, ↓reduceIte,
    zero_add, Fin.succ_pos, true_and, Fin.succ_lt_succ_iff, Fin.not_lt_zero]
  have h : ∑ i : Fin o.length, (if o[i.val] < x then par x * par o[i.val] else 0) =
      (o.map fun y => if y < x then par x * par y else 0).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [h]

/-- The inversion sum depends only on the parities at the entries of the order. -/
theorem invSum_congr {par par' : ℕ → ZMod 2} (o : List ℕ) (h : ∀ q ∈ o, par q = par' q) :
    invSum par o = invSum par' o := by
  unfold invSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fin.getElem_fin]
  rw [h o[a.val] (List.getElem_mem _), h o[b.val] (List.getElem_mem _)]

/-- The blocks of the second word shifted past the first. -/
def shiftBlocks {m : ℕ} (n : ℕ) (b : List (Fin m × List ℕ)) : List (Fin m × List ℕ) :=
  b.map fun kp => (kp.1, kp.2.map (· + n))

/-- Reading a concatenation at a position of the first part reads the first part there. -/
theorem getD_append_left (i₁ i₂ : List ℕ) (q : ℕ) (hq : q < i₁.length) :
    (i₁ ++ i₂).getD q 0 = i₁.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]

/-- Reading a concatenation at position `q + |i₁|` reads the second part at `q`. -/
theorem getD_append_right (i₁ i₂ : List ℕ) (q : ℕ) :
    (i₁ ++ i₂).getD (q + i₁.length) 0 = i₂.getD q 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left _ _)]

/-- The complex product of block spinors as a signed product of the block coefficients. -/
theorem blockProductC_eq {p m : ℕ} (parity : Fin p → ℕ → ZMod 2) (coeff : Fin m → List ℕ → ℂ)
    (word : List (Fin p)) (blocks : List (Fin m × List ℕ)) (idx : List ℕ) :
    blockProductC parity coeff word blocks idx =
      sgn ℂ (invSum (fun q => if h : q < word.length then parity word[q] (idx.getD q 0) else 0)
        (blocks.flatMap Prod.snd)) *
      (blocks.map fun block => coeff block.1 (block.2.map fun q => idx.getD q 0)).prod := rfl

end SymPlGH.Evaluation.Odd.Record
