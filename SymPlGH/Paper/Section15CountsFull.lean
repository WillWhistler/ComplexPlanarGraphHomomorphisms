module

public import SymPlGH.Paper.Section15CountsFrames

/-!
# Lemma 15.69 (Step 6: the counts), every clause at every cell

At every cell of every support pair of a two-power cyclic presentation of finite type with conjugation roots, with the
codes of the cell at the four sorts on the whole bundles and their cross laws (`cellsJ_crossLaws`):

* `RNatCell.pieces_b_bundle_full`: **Lemma 15.69**: the first count `Σ_a |tr ς_a|² = d ct` over every orthonormal basis
  of the labels of the bundle of the centre; the Gram matrix of the slices of the piece labels is `d` times a
  projection; both partial traces of every piece are `d` times its two end projections, realisable central
  projections; and a further cut by a summand agrees with the piece on every summand that it meets.

Paper: Lemma 15.69.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open PlanarCounting.Statement SymPlGH.Statement
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Lemma 15.69** (Step 6: the counts), at every cell, at its codes on the whole bundles with their cross laws
(`cellsJ_crossLaws`): (1) for every orthonormal basis `(e_a)` of the labels of the bundle of the centre, the slices
`ς_a` by which `e_a` acts on the wire `V` (on either fused letter, and transposed on the dual leg), the centre acting
through its own product, satisfy `Σ_a |tr ς_a|² = d ct`, `ct = |Γ₀| |S| |T| / (d |Γ|)`; (2) the Gram matrix of the
slices of the piece labels is `d` times a projection; (3) both partial traces of every piece are `d` times realisable
central projections, its two end projections; (4) a further cut by a summand agrees with the piece on every simple
summand that it meets. -/
theorem RNatCell.pieces_b_bundle_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      type_of% (RNatCell.pieces_b_bundle_core cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
          (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
          (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell)) ∧
      type_of% (SymPlGH.Assembly.Final.cellsJLegs_gram C hs finite roots pair S cell
          (cellsJ_crossLaws C hs finite roots pair S cell)) ∧
      type_of% (cellsJFrameCounts_realised C hs finite roots pair S cell) ∧
      type_of% (@pieces_b_furtherCut _ _ _ _ _ C hs finite roots pair _ _ S cell
          (cellsJ_crossLaws C hs finite roots pair S cell)) :=
  fun C hs finite roots pair _ _ S cell =>
    ⟨(lemma_15_69 C hs finite roots pair S cell).1, (lemma_15_69 C hs finite roots pair S cell).2.1,
      cellsJFrameCounts_realised C hs finite roots pair S cell, (lemma_15_69 C hs finite roots pair S cell).2.2.2⟩

end SymPlGH.Paper.Section15
