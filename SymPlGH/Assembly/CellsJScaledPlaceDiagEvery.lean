module

public import SymPlGH.Assembly.CellsJScaledPlaceDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutCodesAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutScale
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Assembly.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The place actions of the scaled legs on the sub-codes of the whole bundle at every cell (Lemma 15.17)

Lemma 15.17 (the opened comparison code is the whole bundle; the text acts at its matching
corner), Sections 13 and 15.

The sub-code of a comparison code on an isometry `v` into its range acts through the legs as the code does, read
through `v` and rescaled by `κ` (`RNatCell.jScaledPlaceActionsAt_compress`): when the code acts by places through `c`
times the legs and the range is closed under the product, contains the unit and is closed under the star, the sub-code
acts by places through `κ c` times the legs. A sub-code whose range is the whole range of the code (`Dm Dmᴴ = P`)
satisfies the three closure conditions, by the support of the product and the unit of the code
(`RNatCell.CellDiagData.closedMul_of_range`, `closedUnit_of_range`, `closedStar_of_range`). So at every cell, with the
sub-code data of the whole bundle, the place actions of the comparison codes on the cut range at the scale `jCutScale`
give those of the sub-codes at `κ · jCutScale` (`cellsJScaledPlaceDiag`). The scale `κ` is nonzero, being the value of
a nonzero element of the field.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option quotPrecheck false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd Word
open scoped Kronecker

/-- A value of a nonzero element of the field is nonzero. -/
theorem inField_ne_zero {K : Type} [Field K] {e : K →+* ℂ} {a b : ℂ} (ha : ∃ t : K, t ≠ 0 ∧ e t = a) (hab : a = b) :
    b ≠ 0 := by
  obtain ⟨t, ht, rfl⟩ := ha
  rw [← hab]
  exact (map_ne_zero e).mpr ht

/-- **The cup of a code lies in its range**: `P cupᵀ = cupᵀ`, from the support of the product on its right input. -/
theorem frobCode_P_mul_cupMat_transpose (K : FrobCode) :
    (K.P * K.cupMatᵀ : Matrix K.H K.H ℂ) = K.cupMatᵀ := by
  ext a i
  have e : (((1 : Matrix K.H K.H ℂ) ⊗ₖ K.P) * (K.mᴴ * K.η) : Matrix (K.H × K.H) Unit ℂ) (i, a) () =
      (K.mᴴ * K.η : Matrix (K.H × K.H) Unit ℂ) (i, a) () := by
    rw [← Matrix.mul_assoc, K.one_kronecker_P_mul_conjTranspose_m]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at e
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at e
  rw [Matrix.mul_apply]
  simpa only [Matrix.transpose_apply, FrobCode.cupMat, Matrix.of_apply, FrobCode.cup] using e

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

section Whole

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {Y : RNatCell S C finite}

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u}
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {k : ℕ}

/-- **A range of the code closed under its star is closed in the coordinates of the range.** -/
theorem CellDiagData.vR_starClosed (Dd : CellDiagData Y K Pw k)
    (hst : Dd.Dm * Dd.Dmᴴ * (K.code.cupMatᵀ * Dd.Dm.map star) = K.code.cupMatᵀ * Dd.Dm.map star) :
    Dd.vR * Dd.vRᴴ * (K.codeR.cupMatᵀ * Dd.vR.map star) = K.codeR.cupMatᵀ * Dd.vR.map star := by
  have hcup : K.codeR.cupMat = (star (1 : ℂ) * (1 : ℂ)⁻¹) •
      (K.rangeIsoᴴ * K.code.cupMat * K.rangeIso.map star) :=
    FrobCode.cupMat_keptCompress (K := K.code) (K' := K.codeR) K.rangeIso 1 (by rw [one_smul]; rfl)
      (by rw [inv_one, one_smul]; rfl) ((congrArg (· * K.code.η) K.rangeIso_range).trans K.code.supp.unitSupport)
  rw [star_one, one_mul, inv_one, one_smul] at hcup
  have hmap : ∀ {A B C : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ),
      (M * N).map star = M.map star * N.map star := fun M N => Matrix.map_mul (f := starRingEnd ℂ)
  have hv : Dd.v = K.rangeIsoᴴ * Dd.Dm := rfl
  have hR : K.codeR.cupMatᵀ * Dd.vR.map star = K.rangeIsoᴴ * (K.code.cupMatᵀ * Dd.Dm.map star) := by
    rw [hcup]
    show (K.rangeIsoᴴ * K.code.cupMat * K.rangeIso.map star)ᵀ * Dd.v.map star = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, show (K.rangeIso.map star)ᵀ = K.rangeIsoᴴ from rfl,
      show (K.rangeIsoᴴ)ᵀ = K.rangeIso.map star from rfl, Matrix.mul_assoc, Matrix.mul_assoc, ← hmap, Dd.w_v]
  rw [hR]
  show Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * (K.code.cupMatᵀ * Dd.Dm.map star)) =
    K.rangeIsoᴴ * (K.code.cupMatᵀ * Dd.Dm.map star)
  calc Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * (K.code.cupMatᵀ * Dd.Dm.map star))
      = Dd.v * (Dd.vᴴ * K.rangeIsoᴴ) * (K.code.cupMatᵀ * Dd.Dm.map star) := by simp only [Matrix.mul_assoc]
    _ = K.rangeIsoᴴ * (Dd.Dm * Dd.Dmᴴ * (K.code.cupMatᵀ * Dd.Dm.map star)) := by
        rw [Dd.v_adj_w, hv]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hst]

/-- **The whole range is closed under the product of the code**: if `Dm Dmᴴ = P`, by the support of the product. -/
theorem CellDiagData.closedMul_of_range (Dd : CellDiagData Y K Pw k) (hP : Dd.Dm * Dd.Dmᴴ = K.code.P) :
    Dd.Dm * Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm) = K.code.m * (Dd.Dm ⊗ₖ Dd.Dm) := by
  rw [hP, K.code.supp.output]

/-- **The whole range contains the unit of the code**: if `Dm Dmᴴ = P`, by the support of the unit. -/
theorem CellDiagData.closedUnit_of_range (Dd : CellDiagData Y K Pw k) (hP : Dd.Dm * Dd.Dmᴴ = K.code.P) :
    Dd.Dm * Dd.Dmᴴ * K.code.η = K.code.η := by
  rw [hP, K.code.supp.unitSupport]

/-- **The whole range is closed under the star of the code**: if `Dm Dmᴴ = P`, since the cup lies in the range. -/
theorem CellDiagData.closedStar_of_range (Dd : CellDiagData Y K Pw k) (hP : Dd.Dm * Dd.Dmᴴ = K.code.P) :
    Dd.Dm * Dd.Dmᴴ * (K.code.cupMatᵀ * Dd.Dm.map star) = K.code.cupMatᵀ * Dd.Dm.map star := by
  rw [hP, ← Matrix.mul_assoc, frobCode_P_mul_cupMat_transpose K.code]

end Whole

variable (Y : RNatCell S C finite)

set_option maxHeartbeats 1000000 in
/-- **The comparison codes on sub-codes act by places through `κ c` times the legs of the chart**
(Lemma 15.17): if the comparison codes act by places through `c` times the legs of the chart of the host letters, and
the sub-code data of both comparison codes have the scale `κ ≠ 0` and ranges closed under the product of the code
(`hcl`), containing its unit (`hηQ`) and closed under its star (`hst`), then the sub-codes act by places through `κ c`
times the legs. -/
theorem jScaledPlaceActionsAt_compress (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) (κ : ℂ) (hκ0 : κ ≠ 0)
    (hκ : ∀ j, (Dd j).κ = κ) (Lc : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
    (hw : Y.JLegsWords (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (c : ℂ)
    (hC : ∀ j, ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lc).family.code
      (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction (cellCodes Y (Y.sortsLeft hper sc)) Lc
        (fun j x => c • Y.cellLegsAct (cellCodes Y (Y.sortsLeft hper sc)) Y.jHostChartW hw j x) j))
    (hcl : ∀ j, (Dd j).Dm * (Dd j).Dmᴴ * (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm) =
      (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm))
    (hηQ : ∀ j, (Dd j).Dm * (Dd j).Dmᴴ * (sc (.comp j)).K.code.η = (sc (.comp j)).K.code.η)
    (hst : ∀ j, (Dd j).Dm * (Dd j).Dmᴴ * ((sc (.comp j)).K.code.cupMatᵀ * (Dd j).Dm.map star) =
      (sc (.comp j)).K.code.cupMatᵀ * (Dd j).Dm.map star) :
    ∀ j, ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.code
      (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L
        (fun j x => (κ * c) • Y.cellLegsAct (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) Y.jHostChartW hw j x) j) := by
  intro j
  have keepW : ∀ g, MatrixPassNatural ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).passW g)
      ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).passW g) ((Dd j).v * (Dd j).vᴴ) := fun g =>
    compress_keep (sc (.comp j)).K.rangeIso (Dd j).Dm (sc (.comp j)).K.code.P (sc (.comp j)).K.rangeIso_range
      (Dd j).hPD _ ((Dd j).passKeep _)
  have hS := pairFirst_block_compress Y.M L Lc (RNatSort.comp j) (Dd j).v (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) j
  have hk := pairFirst_keep Y.M Lc (RNatSort.comp j) ((Dd j).v * (Dd j).vᴴ) (fun _ _ => rfl) keepW j
  have hQv : (Dd j).v * (Dd j).vᴴ * (Dd j).v = (Dd j).v := by rw [Matrix.mul_assoc, (Dd j).v_iso, Matrix.mul_one]
  refine FrobCode.placeAction_keptCompress (K := (sc (.comp j)).K.codeR) (K' := cellDiagCode (Dd j)) (Dd j).vR κ hκ0
    ((cellDiagCode_mR (Dd j)).trans (by rw [hκ j]; rfl)) ((cellDiagCode_ηR (Dd j)).trans (by rw [hκ j]; rfl))
    ((Dd j).vR_closed (hcl j)) ((Dd j).vR_unit (hηQ j)) ((Dd j).vR_starClosed (hst j)) (hC j) (fun x => ?_)
  refine ((openedCodeOpening _ L (RNatSort.comp j)).pointAction_slice j _ x).trans ?_
  refine (refPassedPartition_compress_blocks (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb (Dd j).v _ _ _ hS hk hQv
    x).trans ?_
  have hm : ∀ h, middleAction (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb
      (fun w => (κ * c) • Y.cellLegsAct (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) Y.jHostChartW hw j w) h =
      κ • middleAction (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb
        (fun w => c • Y.cellLegsAct (cellCodes Y (Y.sortsLeft hper sc)) Y.jHostChartW hw j w) h := fun h => by
    unfold middleAction
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine congrArg (fun t => t • _) ?_
    ring
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_comm]
  congr 1
  refine (congrArg (fun M => refPassedPartition _ id M h) (funext hm)).trans ?_
  refine (refPassedPartition_smul _ κ (fun h => middleAction (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb
    (fun w => c • Y.cellLegsAct (cellCodes Y (Y.sortsLeft hper sc)) Y.jHostChartW hw j w) h) h).trans ?_
  congr 1

end RNatCell

open scoped Notation.SCc_BaseC_etc

set_option hygiene false in
local notation "DdC" => (hD C hs finite roots pair S cell).2.1

open scoped Notation.HWc_cSc

/-- **The sub-codes of the whole bundle act by places through `κ` times the scaled legs at every
cell** (Lemma 15.17): at every cell, if the comparison codes on the cut range act by places through
the legs of the chart of
the host letters scaled by `jCutScale` (`hC`), and the sub-code data of both comparison codes have the whole range of
the code (`hP`: `Dm Dmᴴ = P`, as for the whole bundle), then at every cross law of the old codes on the sub-codes these
act by places through `κ · jCutScale` times the legs, `κ` the common real scale of the sub-code data. -/
theorem cellsJScaledPlaceDiag (hJ : CellsJCutCompData)
    (hD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (kc j))
              (_ : ∀ s' j (b b' : (BaseC s').code.H),
                passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
                  ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) =
                ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) *
                  passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b'),
              Σ' (κ : ℂ) (_ : star κ = κ), ∀ j, (Dd j).κ = κ)
    (hwD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords DtD)
    (hLb :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            CrossLaws BaseC)
    (hC :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (j : Fin 2),
            ((openedNewCodes BaseC (hLb C hs finite roots pair S cell)).family.code
              (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction BaseC (hLb C hs finite roots pair S cell)
                (fun j x => cSc • cell.cellLegsAct BaseC cell.jHostChartW HWc j x) j))
    (hP :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (j : Fin 2),
            (DdC j).Dm * (DdC j).Dmᴴ = (SCc (.comp j)).K.code.P) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
          (L : CrossLaws DtD) (j : Fin 2),
          ((openedNewCodes DtD L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
            (openedPointAction DtD L (fun j x => ((hD C hs finite roots pair S cell).2.2.2.1 * cSc) •
              cell.cellLegsAct DtD cell.jHostChartW HWc j x) j) := by
  intro q P Rp D s C hs finite roots pair _ _ S cell L
  have hκ0 := inField_ne_zero ((DdC) 0).κ_field ((hD C hs finite roots pair S cell).2.2.2.2.2 0)
  have a := RNatCell.jScaledPlaceActionsAt_compress cell (two_lt_two_pow hs) SCc (hD C hs finite roots pair S cell).1
    (DdC) (hD C hs finite roots pair S cell).2.2.2.1 hκ0 (hD C hs finite roots pair S cell).2.2.2.2.2
    (hLb C hs finite roots pair S cell) L HWc cSc (hC C hs finite roots pair S cell)
    (fun j => ((DdC) j).closedMul_of_range (hP C hs finite roots pair S cell j))
    (fun j => ((DdC) j).closedUnit_of_range (hP C hs finite roots pair S cell j))
    (fun j => ((DdC) j).closedStar_of_range (hP C hs finite roots pair S cell j))
  exact a

end SymPlGH.Evaluation.Odd.Record
