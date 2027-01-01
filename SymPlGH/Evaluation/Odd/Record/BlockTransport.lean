module

public import SymPlGH.Evaluation.Odd.Record.BlockProductAppend

/-!
# Site transports of products of block spinors

Lemma 13.27 (the passage unitary `W_g` acts on the site of each letter
before an inserted state), Theorem 15.20 (the density is the product of block
densities, ordered by the super flip).

A coordinate function of a word that is a product of block coordinates with the Koszul sign
(`blkProd`, the form of `blockProductC` with one coordinate function for each block) stays such a
product under a matrix acting on the index at one position (`siteTr`): the block containing the
position takes the matrix at its own local position, and the parity profile changes at that
position only (`blkProd_siteTr`). Under the matrices at the first `L` positions (`siteTrSeq`), each
block takes the matrices at its positions before `L` (`blkProd_siteTrSeq`), its positions being
increasing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

/-- **A product of block coordinates with the Koszul sign**, for the parity profile `P` (the parity
of the index `i` at the position `q` is `P q i`). -/
def blkProd (P : ℕ → ℕ → ZMod 2) (bl : List ((List ℕ → ℂ) × List ℕ)) (idx : List ℕ) : ℂ :=
  sgn ℂ (invSum (fun q => P q (idx.getD q 0)) (bl.flatMap Prod.snd)) *
    (bl.map fun b => b.1 (b.2.map fun q => idx.getD q 0)).prod

/-- The parity profile of a word of pieces. -/
def wordProfile {p : ℕ} (parity : Fin p → ℕ → ZMod 2) (word : List (Fin p)) : ℕ → ℕ → ZMod 2 :=
  fun q i => if h : q < word.length then parity word[q] i else 0

/-- The complex product of block spinors is the block product. -/
theorem blockProductC_eq_blkProd {p m : ℕ} (parity : Fin p → ℕ → ZMod 2) (coeff : Fin m → List ℕ → ℂ)
    (word : List (Fin p)) (blocks : List (Fin m × List ℕ)) (idx : List ℕ) :
    blockProductC parity coeff word blocks idx =
      blkProd (wordProfile parity word) (blocks.map fun b => (coeff b.1, b.2)) idx := by
  rw [blockProductC_eq, blkProd, List.map_map]
  congr 2
  simp only [List.flatMap_map]
  rfl

/-! ## One position -/

/-- Setting a list at `q` does not change its entries elsewhere. -/
theorem getD_set_ne (idx : List ℕ) (q x j : ℕ) (h : x ≠ q) : (idx.set q j).getD x 0 = idx.getD x 0 := by
  simp [List.getD_eq_getElem?_getD, Ne.symm h]

/-- Setting a list at `q` puts `j` there. -/
theorem getD_set_self (idx : List ℕ) (q j : ℕ) (h : q < idx.length) : (idx.set q j).getD q 0 = j := by
  simp [List.getD_eq_getElem?_getD, h]

/-! ## The first positions -/

end SymPlGH.Evaluation.Odd.Record
