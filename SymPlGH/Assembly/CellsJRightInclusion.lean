module

public import SymPlGH.Assembly.CellsJCentrePassG
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegForm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceZero
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Assembly.Notation

/-!
# The two inclusions of the centre at the fused letters of every cell (Lemma 15.17)

Section 15 (the two position maps at the end cut, natural for the carriers), Lemma 15.17.

At each fused letter `a` of a cell the two inclusions of the centre are the push-forwards of the comparison code on the
cut range along the two position maps, read on the sub-code of the whole bundle: `fᴴ = cellJZCutPushD`,
`gᴴ = cellJZCutPushRD`, with `Z` the coordinates of the code of the centre and `r` its half-passage through the left
carrier of the last kept grade. Both are natural for the passage of the comparison code through the first letter of the
pair (`cellJZCutPushD_passW`, `cellJZCutPushRD_passW`; at the letter `0` through `pairFirst_zero_passN`). With the
copied-pin readings `(unitInSecond η)ᴴ E = V fᴴ`, `(unitInFirst η)ᴴ E = V gᴴ` (one `V`, `hrow`) and the common product
with the transfer `T₀ f = g` (`hprod`), they give the inputs `hinc0`, `hinc1` of `cellsJRightWeights_idem`
(`cellsJRightInclusion_zero`, `cellsJRightInclusion_one`).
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
open SymPlGH.Even.Record (pointReaders PassReaderNatural)
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker
open SymPlGH.Evaluation.Odd (OddSupportPair)

set_option quotPrecheck false
open scoped Notation.SCc Notation.DtD Notation.HWc Notation.JDc Notation.MDc_MRc_etc SymPlGH.Notation.KJ Notation.HJn
  Notation.ZC_ηC Notation.PassFN

/-- A passage naturality moves along an equation of the source passages. -/
theorem matrixPassNatural_source_eq {U V Y : Type} [Fintype U] [Fintype V] [Fintype Y] [DecidableEq Y]
    {s s' : Matrix (Y × U) (U × Y) ℂ} {t : Matrix (Y × V) (V × Y) ℂ} {M : Matrix V U ℂ} (e : s' = s)
    (h : MatrixPassNatural s t M) : MatrixPassNatural s' t M := e ▸ h

/-- **The two push-forwards are natural for the half-passage of the comparison code through the left carrier of the
last kept grade** (Lemma 15.17), in the form of the new codes of the cell. -/
theorem cellsJRightInclusion_pass {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (L : CrossLaws DtD) (a : Fin 2) :
    MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp a))
        rC (fC a)ᴴ ∧
      MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp a))
        rC (gC a)ᴴ := by
  have hf : MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass
      (RNatSort.comp a)) rC (typed% (Matrix (ZC) (HJn a) ℂ) (MDc a)) := by
    kernel_exact crossApp% (@RNatCell.cellJZCutPushD_passW)
      q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
      ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) (Charged.KeptGrade.last (2 ^ s))
  have hg : MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass
      (RNatSort.comp a)) rC (typed% (Matrix (ZC) (HJn a) ℂ) (MRc a)) := by
    kernel_exact crossApp% (@RNatCell.cellJZCutPushRD_passW)
      q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S C finite
      (inferInstance : Nonempty pair.rightSupport) (inferInstance : Nonempty pair.leftSupport) cell (JDc).Dm (JDc).n
      (JDc).h (JDc).hs (JDc).hE ((cellsJWholeDiag C hs finite roots pair S cell).1 a)
      ((cellsJWholeDiag C hs finite roots pair S cell).2.1 a) (Charged.KeptGrade.last (2 ^ s))
  have ef : (fC a)ᴴ = typed% (Matrix (ZC) (HJn a) ℂ) (MDc a) := by
    kernel_exact Matrix.conjTranspose_conjTranspose (MDc a)
  have eg : (gC a)ᴴ = typed% (Matrix (ZC) (HJn a) ℂ) (MRc a) := by
    kernel_exact Matrix.conjTranspose_conjTranspose (MRc a)
  refine ⟨?_, ?_⟩
  · kernel_exact Eq.mpr (congrArg (MatrixPassNatural
      (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp a)) rC) ef) hf
  · kernel_exact Eq.mpr (congrArg (MatrixPassNatural
      (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp a)) rC) eg) hg

/-- **The two inclusions of the centre at the fused letter `0` of every cell** (Lemma 15.17): the
input `hinc0` of `cellsJRightWeights_idem`, from the copied-pin readings of the two inclusions
against one `V` (`hrow`) and their common product with the transfer (`hprod`). -/
theorem cellsJRightInclusion_zero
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
            V * (gC a)ᴴ)
    (hprod : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ∃ (n : Matrix (ZC) ((ZC) × (ZC)) ℂ) (T₀ : Matrix (HJn a) (HJn a) ℂ),
          HMul.hMul (α := Matrix (HJn a) (HJn a) ℂ) (β := Matrix (HJn a) (ZC) ℂ) T₀ (fC a) = gC a ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (fC a ⊗ₖ fC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (fC a) n ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (gC a ⊗ₖ gC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (gC a) n) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
          (f g : Matrix (HJn 0) Z ℂ)
          (V : Matrix _ Z ℂ) (n : Matrix Z (Z × Z) ℂ) (T₀ : Matrix (HJn 0) (HJn 0) ℂ),
          MatrixPassNatural (PassFN 0 (Sum.inr (RNatSort.comp 0))) r fᴴ ∧
          MatrixPassNatural (PassFN 0 (Sum.inr (RNatSort.comp 0))) r gᴴ ∧
          (ComplexRecordData.unitInSecond (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 0)).emb (HWc 0) = V * fᴴ ∧
          (ComplexRecordData.unitInFirst (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 0)).emb (HWc 0) = V * gᴴ ∧
          T₀ * f = g ∧ (KJ 0).m * (f ⊗ₖ f) = f * n ∧ (KJ 0).m * (g ⊗ₖ g) = g * n := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L
  have hp := cellsJRightInclusion_pass C hs finite roots pair S cell L 0
  have e := RNatCell.pairFirst_zero_passN (openedNewCodes DtD L) (RNatSort.comp 0)
  take_chain [V, h1, h2] := hrow C hs finite roots pair S cell L 0
  take_chain [n, T₀, hT, mf, mg] := hprod C hs finite roots pair S cell L 0
  exact kex% (ZC) inferInstance inferInstance rC (fC 0) (gC 0) V n T₀
    (matrixPassNatural_source_eq e hp.1)
    (matrixPassNatural_source_eq e hp.2) h1 h2 hT mf mg

/-- **The two inclusions of the centre at the fused letter `1` of every cell** (Lemma 15.17): the
input `hinc1` of `cellsJRightWeights_idem`. -/
theorem cellsJRightInclusion_one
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
            V * (gC a)ᴴ)
    (hprod : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (a : Fin 2),
        ∃ (n : Matrix (ZC) ((ZC) × (ZC)) ℂ) (T₀ : Matrix (HJn a) (HJn a) ℂ),
          HMul.hMul (α := Matrix (HJn a) (HJn a) ℂ) (β := Matrix (HJn a) (ZC) ℂ) T₀ (fC a) = gC a ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (fC a ⊗ₖ fC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (fC a) n ∧
            HMul.hMul (α := Matrix (HJn a) (HJn a × HJn a) ℂ) (β := Matrix (HJn a × HJn a) ((ZC) × (ZC)) ℂ)
              (KJ a).m (gC a ⊗ₖ gC a) =
              HMul.hMul (α := Matrix (HJn a) (ZC) ℂ) (β := Matrix (ZC) ((ZC) × (ZC)) ℂ) (gC a) n) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD),
        ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
          (f g : Matrix (HJn 1) Z ℂ)
          (V : Matrix _ Z ℂ) (n : Matrix Z (Z × Z) ℂ) (T₀ : Matrix (HJn 1) (HJn 1) ℂ),
          MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp 1))
            r fᴴ ∧
          MatrixPassNatural (((openedNewCodes DtD L).passW (Charged.KeptGrade.last (2 ^ s))).pass (RNatSort.comp 1))
            r gᴴ ∧
          (ComplexRecordData.unitInSecond (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 1)).emb (HWc 1) = V * fᴴ ∧
          (ComplexRecordData.unitInFirst (RNatCell.pairStateBlock cell (RNatCell.hostWireUnit cell)))ᴴ *
            RNatCell.cellRowE cell (DtD (RNatSort.comp 1)).emb (HWc 1) = V * gᴴ ∧
          T₀ * f = g ∧ (KJ 1).m * (f ⊗ₖ f) = f * n ∧ (KJ 1).m * (g ⊗ₖ g) = g * n := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L
  have hp := cellsJRightInclusion_pass C hs finite roots pair S cell L 1
  take_chain [V, h1, h2] := hrow C hs finite roots pair S cell L 1
  take_chain [n, T₀, hT, mf, mg] := hprod C hs finite roots pair S cell L 1
  exact kex% (ZC) inferInstance inferInstance rC (fC 1) (gC 1) V n T₀ hp.1 hp.2 h1 h2 hT mf mg

end SymPlGH.Assembly.OuterJoin
