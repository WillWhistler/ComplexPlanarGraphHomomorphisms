module

public import SymPlGH.Assembly.CellsJCentreMarginalLeaf
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Assembly.CellsJCentrePlainZero
public import SymPlGH.Assembly.CellsJOneColumnEndMoment
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndScale
public import SymPlGH.Evaluation.Odd.Record.FineCutHostCard
public import SymPlGH.Evaluation.Odd.Codes.OpenedVecConj
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The data of the end-cut moment at every cell (Lemma 15.17)

See Lemma 15.17.

At every cell and pair `j`, with the comparison codes on the sub-codes of the whole bundle:

* `cellsJEndF`: the whole marginal `f = λ_j Mᴴ`, `M` the push-forward of the comparison code to the centre on the cut
  range and `λ_j` the scale of the normalized first marginal (`cellsJCentreMarginalScale`);
* `cellsJEndA`: the passed centre slices on the first physical wire, `A_z = Σ_w emb_(w z) A_w` for the action
  `cellsJCentreAct` of the centre on the head letter, so the centre acts on the pair by `A_z ⊗ 1`;
* `cellsJEndK`: the eigenvalue `k = n T / (b s)` of the whole marginal, `n` the count of grades of the comparison
  code on the cut range, `T = |Y|` the dimension of the host carrier of the fine cut, `b = d_B` and `s = s_T s_F`;
* `cellsJEndMomentData_of`: the leaf `hfk` of `cellsJOneColumn_of_endMoment`. The marginal is the plain first
  marginal (`cellsJCentrePlain0`, `cellsJCentrePlain1_of`, `placeSlice_centreHostAction`); `k` is real and nonzero
  (`endScale_star`, `endScale_ne_zero`, `card_cHost_pos`); the total trace moment `Σ_z |tr A_z|² = d_B k` on the
  first fused letter carries over to the second, where the centre acts along a unitary (`moment_conjAct`); the
  normalization `k b s = n T` of `cellEndMoment_hcut` holds by construction (`cellsJEndK_mul`).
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
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.cSc SymPlGH.Notation.Lp Notation.cwD Notation.ActC
  SymPlGH.Notation.KJ Notation.QJ Notation.KZs Notation.FH_2 Notation.JDc Notation.MDc Notation.MDk Notation.ZAc

/-- **The whole marginal at every cell** (Lemma 15.17): `f = λ_j Mᴴ`. -/
def cellsJEndF : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2), Matrix (KJ j).H (KZs).H ℂ :=
  fun C hs finite roots pair _ _ S cell L j =>
    cellsJCentreMarginalScale C hs finite roots pair S cell L j • (MDk j)ᴴ

/-- **The passed centre slices on the first physical wire at every cell** (Lemma 15.17): `A_z`. -/
def cellsJEndA : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2) (z : (KZs).H), Matrix (Fin q) (Fin q) ℂ :=
  fun C hs finite roots pair _ _ S cell L j z =>
    openedVec (K := KZs) (DtD RNatSort.centre).emb (cellsJCentreAct C hs finite roots pair S cell L j) z

/-- **The eigenvalue of the whole marginal at every cell**: `k = n T / (b s)`. -/
def cellsJEndK : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite), ℂ :=
  fun C hs finite roots pair _ _ S cell =>
    endScale (JDc).n (Fintype.card cell.jFineCut.cHost.Y) cell.hostDB
      (cellVacScale cell.M cell.d true * cellVacScale cell.M cell.d false)

/-- **The marginal of the passed centre slices is the whole marginal** (Lemma 15.17): `A_z ⊗ 1 = Σ_h f_hz Q_h`,
from the plain first marginal on both fused letters. -/
theorem cellsJEnd_marg : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2) (z : (KZs).H),
    cellsJEndA C hs finite roots pair S cell L j z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      colAct (fun h => QJ j h) (cellsJEndF C hs finite roots pair S cell L j) z := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j z
  have hp : ∀ j : Fin 2, placeSlice (ZAc j) z = ∑ h : (KJ j).H,
      (cellsJCentreMarginalScale C hs finite roots pair S cell L j * star ((MDk j) z h)) • QJ j h :=
    Fin.forall_fin_two.mpr ⟨kcast% (@cellsJCentrePlain0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z),
      kcast% (@cellsJCentrePlain1_of @cellsJCentrePlain0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L z)⟩
  kernel_exact (ResolvedChargedData.placeSlice_centreHostAction DtD L (cellsJCentreAct C hs finite roots pair S cell L)
    j z).symm.trans (hp j)

set_option maxHeartbeats 1600000 in
/-- **The data of the end-cut moment at every cell**: the leaf `hfk` of
`cellsJOneColumn_of_endMoment`, with `f`, `k` and `A` the whole marginal, its eigenvalue and the passed centre slices,
from the naturality of `f fᴴ` on the first passage (`hS`), the scaled-isometric range of the first unit insertions
(`hrange`) and the total trace moment on the first fused letter (`hcut0`); on the second the centre acts along the
unitary of the grade of `l(R, 1)`, which keeps the moment (`moment_conjAct`). -/
theorem cellsJEndMomentData_of
    (hS : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2),
      CellsJFirstPassSq DtD L j (cellsJEndF C hs finite roots pair S cell L j))
    (hrange : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD) (j : Fin 2) (v : _ → ℂ), ∃ z : (KZs).H → ℂ,
      (cellsJEndF C hs finite roots pair S cell L j)ᴴ *ᵥ (cellsJEndF C hs finite roots pair S cell L j *ᵥ z) =
          cellsJEndK C hs finite roots pair S cell • z ∧
        cellsJEndF C hs finite roots pair S cell L j *ᵥ z =
          (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ
            fun p => v p.1 * RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell) p.2)
    (hcut0 : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          ∀ (L : CrossLaws DtD),
        ∑ z, star (cellsJEndA C hs finite roots pair S cell L 0 z).trace *
            (cellsJEndA C hs finite roots pair S cell L 0 z).trace =
          (cell.hostDB : ℂ) * cellsJEndK C hs finite roots pair S cell) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
        ∃ (f : Matrix (KJ j).H (KZs).H ℂ) (k : ℂ) (A : (KZs).H → Matrix (Fin q) (Fin q) ℂ),
          (∀ z, A z ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) = colAct (fun h => QJ j h) f z) ∧
          k ≠ 0 ∧ star k = k ∧
          CellsJFirstPassSq DtD L j f ∧
          (∀ v : _ → ℂ, ∃ z : (KZs).H → ℂ, fᴴ *ᵥ (f *ᵥ z) = k • z ∧
            f *ᵥ z = (RNatCell.cellRowE cell (openedCodeOpening DtD L (RNatSort.comp j)).emb (HWc j))ᴴ *ᵥ
              fun p => v p.1 * RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell) p.2) ∧
          ∑ z, star (A z).trace * (A z).trace = (cell.hostDB : ℂ) * k := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j
  have hb := RNatCell.hostDB_pos cell
  have hsc : 0 < cellVacScale cell.M cell.d true * cellVacScale cell.M cell.d false :=
    Nat.mul_pos (cellVacScale_pos cell.M cell.d true) (cellVacScale_pos cell.M cell.d false)
  have hn : 0 < (JDc).n := kcast% (cellsJCutLawInputs_of C hs finite roots pair S cell).gram.choose_spec.1
  have h1 := moment_conjAct (K := KZs) (DtD RNatSort.centre).emb
    (RNatCell.rightHeadSrc (D := D) (period := 2 ^ s)) (srcMat_unitary cell.M _)
    (cellsJCentreAct C hs finite roots pair S cell L 0)
  have hcut : ∀ j : Fin 2, ∑ z, star (cellsJEndA C hs finite roots pair S cell L j z).trace *
      (cellsJEndA C hs finite roots pair S cell L j z).trace =
        (cell.hostDB : ℂ) * cellsJEndK C hs finite roots pair S cell :=
    Fin.forall_fin_two.mpr ⟨kcast% (@hcut0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L),
      kcast% (ktrans% h1 (@hcut0 q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L))⟩
  exact kex% (cellsJEndF C hs finite roots pair S cell L j) (cellsJEndK C hs finite roots pair S cell)
    (cellsJEndA C hs finite roots pair S cell L j)
    (@cellsJEnd_marg q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j)
    (endScale_ne_zero hn
      (SymPlGH.Evaluation.Odd.Fine.FineCut.card_cHost_pos cell.jFineCut) hb hsc) (endScale_star _ _ _ _)
    (@hS q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j)
      (@hrange q P Rp D s C hs finite roots pair ι₁ ι₂ S cell L j) (hcut j)

/-- **The normalization of the eigenvalue at every cell**: `k b s = n T` for `k = cellsJEndK`, the input
`hk` of `cellEndMoment_hcut`. -/
theorem cellsJEndK_mul :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
      cellsJEndK C hs finite roots pair S cell *
          ((cell.hostDB : ℂ) * ((cellVacScale cell.M cell.d true : ℂ) * (cellVacScale cell.M cell.d false : ℂ))) =
        (cell.jCutLawInputsOf.n : ℂ) * Fintype.card cell.jFineCut.cHost.Y := by
  intro q P Rp D s C hs finite roots pair ι₁ ι₂ S cell
  have h := endScale_mul (n := cell.jCutLawInputsOf.n) (T := Fintype.card cell.jFineCut.cHost.Y)
    (RNatCell.hostDB_pos cell)
    (Nat.mul_pos (cellVacScale_pos cell.M cell.d true) (cellVacScale_pos cell.M cell.d false))
  push_cast at h
  kernel_exact h

end SymPlGH.Assembly.OuterJoin
