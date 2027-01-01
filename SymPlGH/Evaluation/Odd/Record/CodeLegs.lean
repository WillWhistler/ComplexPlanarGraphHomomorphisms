module

public import SymPlGH.Evaluation.Odd.Record.Compiler

/-!
# Code legs of a record datum

Lemma 13.27 (the entire list is read using one variable at each slot,
without supplying `π_g` as a new coupon; the product for all slots is zero for an impossible list
and the single projection for the specified permutation otherwise) and Lemma 17.24 (numerical tables: on
the free legs code COPY, symmetric exchanges and counit are used, a pin being the merge into a specified
exterior slot; every central character reads the whole value), Lemma 15.19.

`RecordCodeLegs R laws q`: beside a record datum with its laws, code letters of finitely many sorts
(`CodeSort`), each leg valued in `Fin q`, carrying the labels of the record terms. A label is read
on a block of legs, a word of code letters:

* a slot permutation `g` on the block `resBlock g` of the word `resWord` (injective); the
  labelled resolution `res` is `Π_g` on the block of `g` and zero on blocks of no permutation
  (`res_block`, `res_off`); one leg valued in a code of `g` is the case of a word of length one,
  one leg per slot valued in its image is the case of Lemma 13.27 rule 3;
* a reader slot `i` of the letter `a` on the block `rdBlock a i` of the word `rdWord a`
  (injective); the labelled reader `rd a` is `Θ_i` on the block of `i` and zero on other blocks
  (`rd_block`, `rd_off`).

The copy and the counit of a code leg are the coordinate tensors `copyLeg`, `counitLeg`; the
crossing of a code leg past a letter or a leg transports its value unchanged
(`c(e_j ⊗ y) = y ⊗ e_j`), a reindexing of coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation}

/-- **The code legs of a record datum.** Code letters of finitely many sorts, each leg valued in
`Fin q` (values from `codeSize s` on are not used by the datum). -/
structure RecordCodeLegs (R : RecordDatum L) (laws : R.Laws) (q : ℕ) where
  CodeSort : Type
  [codeSortFintype : Fintype CodeSort]
  [codeSortDecEq : DecidableEq CodeSort]
  codeSize : CodeSort → ℕ
  codeSize_le : ∀ s, codeSize s ≤ q
  /-- The number of points of the code `s`: the dimension of its point line. -/
  ptsOf : CodeSort → ℕ
  ptsOf_le : ∀ s, ptsOf s ≤ q
  /-- The code letters of the legs of a resolution: one per slot (Lemma 13.27 rule 3), or one. -/
  resWord : List CodeSort
  /-- The block of legs of a slot permutation (its slot images, or one code). -/
  resBlock : R.Perms → Fin resWord.length → Fin q
  resBlock_injective : Function.Injective resBlock
  resBlock_lt : ∀ g i, (resBlock g i).val < codeSize (resWord.get i)
  /-- The labelled resolution: `Π_g` on the block of `g`. -/
  res : (Fin resWord.length → Fin q) → Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K
  res_block : ∀ g, res (resBlock g) = R.resolution g
  /-- On a block of no slot permutation the labelled resolution vanishes. -/
  res_off : ∀ t, (∀ g, resBlock g ≠ t) → res t = 0
  /-- The code letters of the legs of a reader of the letter `a`. -/
  rdWord : Fin R.letters → List CodeSort
  /-- The block of legs of a reader slot. -/
  rdBlock : ∀ a, Fin (R.readerCount a) → Fin (rdWord a).length → Fin q
  rdBlock_injective : ∀ a, Function.Injective (rdBlock a)
  rdBlock_lt : ∀ a i j, (rdBlock a i j).val < codeSize ((rdWord a).get j)
  /-- The labelled reader: `Θ_i` on the block of `i`. -/
  rd : ∀ a, (Fin (rdWord a).length → Fin q) →
    Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K
  rd_block : ∀ a i, rd a (rdBlock a i) = R.wordReader a i
  /-- On a block of no reader slot the labelled reader vanishes. -/
  rd_off : ∀ a t, (∀ i, rdBlock a i ≠ t) → rd a t = 0

end SymPlGH.Evaluation.Odd.Record
