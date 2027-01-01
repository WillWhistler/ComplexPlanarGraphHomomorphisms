module

public import SymPlGH.Paper.Section15CountsFull
public import SymPlGH.Paper.Section15PiecesEndRealisable
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveCell
public import SymPlGH.Paper.Section15CentreSummandNonempty
public import SymPlGH.Paper.Section15Lemma1571Cell

/-!
# Lemma 15.69 (Step 6: the counts), the partial traces at the pieces of the printed family

* `RNatCell.lemma_15_69_full`: **Lemma 15.69** at every cell: the clauses of `RNatCell.pieces_b_bundle_full`, and
  clause 3 at the pieces `pieceProj` of the family of Lemma 15.67(a) over the algebra `𝒩` of numberings, at every
  place and every numbering: both partial traces of a piece are `d` times its two end projections, and these are
  realisable central projections of `𝒩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Assembly.OuterJoin SymPlGH.Paper.Section15
  SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.69 (Step 6: the counts)**, in full, at every cell of every support pair of a two-power cyclic
presentation of period `2 ^ s`, `1 < s`, of finite type with conjugation roots: the clauses of
`RNatCell.pieces_b_bundle_full` (the first count `Σ_a |tr ς_a|² = d ct`, the Gram of the slices of the piece labels
`d` times a projection, and a further cut by a summand agreeing with the piece on every summand that it meets); and,
at every place and every numbering of the family of Lemma 15.67(a), for every piece `Θ_x` (`pieceProj`): the closure of
`Θ_x` from the right is `d L_{sp′}` and its closure from the left (through the passage of the doubled wire) is
`d L_{sp}`, `d` the residual dimension (`hostDB`) and `sp′`, `sp` the left and right end projections of the piece, and
both end projections are realisable central projections of `𝒩`. -/
theorem RNatCell.lemma_15_69_full :
    type_of% @RNatCell.pieces_b_bundle_full ∧
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (x : Cs.X pieceSort),
      ptrR (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
          Rs x) =
        (cell.hostDB : ℂ) • leftMulR (frobRegAlg Rs)
          (leftEndProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs
            (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
              Rs x)) ∧
      ptrL (Rs.carrierPass (doubledCarrier cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
            cell.d.conjMirror cell.lxfer hpc) *
          pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
            Rs x *
          (Rs.carrierPass (doubledCarrier cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
            cell.d.conjMirror cell.lxfer hpc))ᴴ) =
        (cell.hostDB : ℂ) • leftMulR (frobRegAlg Rs)
          (rightEndProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
            Rs (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
              hpc Rs x)) ∧
      RealisableCentralProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
        hpc (two_lt_two_pow hs) Rs
        (leftEndProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs
          (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
            Rs x)) ∧
      RealisableCentralProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
        hpc (two_lt_two_pow hs) Rs
        (rightEndProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc Rs
          (pieceProj cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer hpc
            Rs x)) := by
  refine ⟨@RNatCell.pieces_b_bundle_full, ?_⟩
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs x
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact ⟨ptrR_pieceProj_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs x,
    ptrL_pieceProj_cell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
      (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
      (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs x,
    leftEndProj_realisable cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
      hpc (two_lt_two_pow hs) Rs x,
    rightEndProj_realisable cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive cell.d.conjMirror cell.lxfer
      hpc (two_lt_two_pow hs) Rs x⟩

end SymPlGH.Paper.Section15Steps
