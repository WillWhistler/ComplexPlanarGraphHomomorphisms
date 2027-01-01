module

public import SymPlGH.Assembly.CellsJEndMomentData
public import SymPlGH.Util.KernelParts
public import SymPlGH.Assembly.CellsJRightInclusionRows
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutMarginalIso
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The first unit insertions are scaled-isometric images of the whole marginal at every cell (Lemma 15.17)

Lemma 15.17 (the first position map at the end cut, the normalized marginal),
Lemma 15.17.

At every cell and pair `j` the whole marginal `f = λ_j Mᴴ` has `fᴴ f = k` with `k = n |Y| / (d_B s_T s_F)` the
eigenvalue of the end cut (`marginal_gram_endScale`: the position map is the free input `e_Z ρ⁻¹ ((ι ⊗ ι) ⊗ η)` with
the Gram `|S| |T| e_Z`, and `|λ_j|² |S| |T| = k`). With the copied-pin reading of the first inclusion against `V`
(the first conjunct of `hrow`), every first unit insertion `Eᴴ (v ⊗ η)` is `f z` with `fᴴ f z = k z`
(`rangeIso_of_gram`): the premise `hrange` of `cellsJEndMomentData_of` (`cellsJEnd_hrange`; with the readings
`cellsJRightInclusionRows`, `cellsJEnd_hrangeOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Assembly.OuterJoin

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Evaluation.Parity
open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.KZs Notation.JDc Notation.MDc Notation.HJn Notation.ZC_ηC

set_option hygiene false in
local notation "fC" a:max => (kcast% ((MDc a)ᴴ) : Matrix (HJn a) (ZC) ℂ)

set_option hygiene false in
local notation "gC" a:max => (kcast% ((RNatCell.cellJZCutPushRD cell (JDc).Dm (JDc).n
  (JDc).h (JDc).hs (JDc).hE (k := (cellsJWholeDiag C hs finite roots pair S cell).1 a)
  (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a)))ᴴ) : Matrix (HJn a) (ZC) ℂ)

/-- Rescaling a factorisation through an adjoint: `A = V Fᴴ` gives `A = ((conj c)⁻¹ V) (c F)ᴴ` for `c ≠ 0`. -/
theorem cellsJ_rescale_adj {m n o : Type*} [Fintype n] (A : Matrix m o ℂ) (V : Matrix m n ℂ) (F : Matrix o n ℂ)
    (c : ℂ) (hc : c ≠ 0) (h : A = V * Fᴴ) : A = ((star c)⁻¹ • V) * (c • F)ᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (star_ne_zero.mpr hc), one_smul]
  exact h

set_option maxHeartbeats 1600000 in
/-- **The first unit insertions are scaled-isometric images of the whole marginal at every cell**
(Lemma 15.17): the premise `hrange` of `cellsJEndMomentData_of`, from the copied-pin readings of
the two inclusions against one `V` (`hrow`). -/
theorem cellsJEnd_hrange
    (hrow : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ∃ V : Matrix _ (ZC) ℂ,
          (ComplexRecordData.unitInSecond (ηC))ᴴ * RNatCell.cellRowE cell (DtD (RNatSort.comp a)).emb (HWc a) =
            V * (fC a)ᴴ ∧
          (ComplexRecordData.unitInFirst (ηC))ᴴ * RNatCell.cellRowE cell (DtD (RNatSort.comp a)).emb (HWc a) =
            V * (gC a)ᴴ) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2) (v : _ → ℂ), ∃ z : (KZs).H → ℂ,
      (cellsJEndF C hs finite roots pair S cell L j)ᴴ *ᵥ (cellsJEndF C hs finite roots pair S cell L j *ᵥ z) =
          cellsJEndK C hs finite roots pair S cell • z ∧
        cellsJEndF C hs finite roots pair S cell L j *ᵥ z =
          (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ
            fun p => v p.1 * RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell) p.2 := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j v
  have hr₀ := @hrow q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  have h1 := hr₀.choose_spec.1
  have hk : (cellsJWholeDiag C hs finite roots pair S cell).1 j =
      (cell.jCutWordCode (JDc).Dm (JDc).n (JDc).h (JDc).hs).code.P.rank := by
    kernel_exact congrFun (cellsJWholeDiag_kc C hs finite roots pair S cell) j
  have g := RNatCell.marginal_gram_endScale (Dw := cell.jFineCut.endCutPassW cell.jEndScale)
    (Dc := cell.jFineCut.cEndCutPass cell.jEndScale) cell (JDc).Dm (JDc).n (JDc).h (JDc).hs (JDc).hE
    (k := (cellsJWholeDiag C hs finite roots pair S cell).1 j)
    (kcast% ((cellsJWholeDiag C hs finite roots pair S cell).2.1 j)) (kcast% hk)
    (by kernel_exact cell.jEndCutPass_reads) (kcast% cell.jFineCut.vacuum_endCutPass_maps)
  have hlam : cellsJCentreMarginalScale C hs finite roots pair S cell L j ≠ 0 :=
    div_ne_zero (right_ne_zero_of_mul_eq_one (cell.jCutWordCode (JDc).Dm (JDc).n (JDc).h (JDc).hs).hab)
      (right_ne_zero_of_mul_eq_one (RNatCell.zWordCode cell).hab)
  have hz := rangeIso_of_gram
    (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))
    (ComplexRecordData.unitInSecond (ηC))
    ((star (cellsJCentreMarginalScale C hs finite roots pair S cell L j))⁻¹ • hr₀.choose)
    (cellsJEndF C hs finite roots pair S cell L j) (k := cellsJEndK C hs finite roots pair S cell)
    (by kernel_exact cellsJ_rescale_adj _ _ (fC j) (cellsJCentreMarginalScale C hs finite roots pair S cell L j)
          hlam h1)
    (by kernel_exact g) v
  exact kex% hz.choose hz.choose_spec.1 (hz.choose_spec.2.trans (congrArg (fun w =>
    (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ w)
      (mulVec_unitInSecond (ηC) v)))

/-- **The first unit insertions are scaled-isometric images of the whole marginal at every cell**, with the copied-pin
readings of the inclusions (`cellsJRightInclusionRows`): the premise `hrange` of `cellsJEndMomentData_of`. -/
theorem cellsJEnd_hrangeOf :
    type_of% (@cellsJEnd_hrange (fun {q P Rp D s} => kcast% (@cellsJRightInclusionRows q P Rp D s))) :=
  @cellsJEnd_hrange (fun {q P Rp D s} => kcast% (@cellsJRightInclusionRows q P Rp D s))

end SymPlGH.Assembly.OuterJoin
