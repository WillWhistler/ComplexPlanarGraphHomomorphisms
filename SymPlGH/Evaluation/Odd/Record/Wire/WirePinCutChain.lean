module

public import SymPlGH.Evaluation.Odd.Record.MergeChainPins
public import SymPlGH.Evaluation.Odd.Structure.ShoreWirePinCut

/-!
# The coevaluations of `V Vᵛ` cut at the D points are the pinned sorted tail merge (Section 15)

Lemma 15.16 (the pins of the points of positive rank in a word of `V` and `Vᵛ`), Lemmas 15.16 and 15.17.

At the matrices `M` of the left shore, with `V = L1` and the outer opening `O`:

* `wireCut`: the coevaluation `a · coev` of `V Vᵛ` cut in the middle by the merged projection `m_xᴴ (1 ⊗ E_π) m_x` on
  the reference pair `π`, read as a map of the old reference;
* `wireCut_eq`: **when the cut coevaluation is the pinned merge** (the outer form of `midCut_merge`), it is
  `a √(|S| |T| / q) (1 ⊗ wirePin) m_x`;
* `wireCutChain_sortedTailMerge`: **the chain of the cut coevaluations at the pairs outside `P`, beside two words, is
  `(a √(|S| |T| / q))^p (1 ⊗ ((Q ⊗ 1) ⊗ 1)) sortedTailMerge cD`** with `Q` the power of the wire pin on the functions
  on the pairs outside `P` (at the cell, `dPinPow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

namespace OddSupportPair.ShoreMatrices

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR))

/-- The reference point pair of the outer codes, as the points of one pair. -/
abbrev refPin : Fin 1 → (outerCodeFamily _ _ M.hL M.hR).X false × (outerCodeFamily _ _ M.hL M.hR).X true :=
  fun _ => (charts.left.referenceClass, charts.right.referenceClass)

/-- **The coevaluation of `V Vᵛ` cut in the middle by the merged projection on the reference pair at `x`**, read as a
map of the old reference. -/
def wireCut (a : ℂ) (x : PositionPair (outerCodeFamily _ _ M.hL M.hR) O) :
    Matrix (Fin O.k × (Fin q × Fin q)) (Fin O.k) ℂ :=
  (Fine.ltensorMat ((outerCodeFamily _ _ M.hL M.hR).compPass M.L1 O.sort O.res.ι)
      (((mergeCoordOn _ O 1 (fun _ => x))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          Matrix.single (M.refPin)
            (M.refPin) (1 : ℂ)) *
        mergeCoordOn _ O 1 (fun _ => x)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (a • Fine.coevDiag (Fin q)))).submatrix id (fun t => (t, ()))

/-- **The cut coevaluation is a multiple of the wire pin after the merge**, when it is the pinned merge. -/
theorem wireCut_eq (a : ℂ) (x : PositionPair (outerCodeFamily _ _ M.hL M.hR) O)
    (hout : Fine.ltensorMat ((outerCodeFamily _ _ M.hL M.hR).compPass M.L1 O.sort O.res.ι)
        (((mergeCoordOn _ O 1 (fun _ => x))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
            Matrix.single (M.refPin)
              (M.refPin) (1 : ℂ)) *
          mergeCoordOn _ O 1 (fun _ => x)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (a • Fine.coevDiag (Fin q))) =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Fine.blockPin (fun g => passageBlock (Codes.slotPairsPass M.L1 1)
          (M.refPin) g) (a • Fine.coevDiag (Fin q))) *
        mergeCoordOn _ O 1 (fun _ => x)).submatrix id Prod.fst) :
    M.wireCut O a x = ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        ((a * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) •
          M.wirePin.submatrix id (fun g : Fin 1 → _ => g 0))) * mergeCoordOn _ O 1 (fun _ => x) := by
  rw [← M.blockPin_wirePin a]
  exact Fine.midCut_merge_cut _ _ _ _ _ hout

/-- **The chain of the cut coevaluations at the pairs outside `P` is the pinned sorted tail merge** (Section 15),
`(a √(|S| |T| / q))^p (1 ⊗ ((Q ⊗ 1) ⊗ 1)) sortedTailMerge cD`. -/
theorem wireCutChain_sortedTailMerge (a : ℂ) {J : Type} [Fintype J] [DecidableEq J] (Pd : J → Prop)
    [DecidablePred Pd] {Wd Wt Yt : Type} [Fintype Wd] [DecidableEq Wd] [Fintype Wt] [DecidableEq Wt]
    [Fintype Yt] [DecidableEq Yt]
    (hout : ∀ x : PositionPair (outerCodeFamily _ _ M.hL M.hR) O,
      Fine.ltensorMat ((outerCodeFamily _ _ M.hL M.hR).compPass M.L1 O.sort O.res.ι)
        (((mergeCoordOn _ O 1 (fun _ => x))ᴴ * ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
            Matrix.single (M.refPin)
              (M.refPin) (1 : ℂ)) *
          mergeCoordOn _ O 1 (fun _ => x)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (a • Fine.coevDiag (Fin q))) =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Fine.blockPin (fun g => passageBlock (Codes.slotPairsPass M.L1 1)
          (M.refPin) g) (a • Fine.coevDiag (Fin q))) *
        mergeCoordOn _ O 1 (fun _ => x)).submatrix id Prod.fst)
    (ε : Wd ≃ powTy (Fin q × Fin q) (Fintype.card {j // ¬ Pd j}))
    (cD : {j // ¬ Pd j} → PositionPair (outerCodeFamily _ _ M.hL M.hR) O) :
    (((Fine.midPinChain (M.wireCut O a) (Fintype.card {j // ¬ Pd j})
        (cD ∘ (Fintype.equivFin {j // ¬ Pd j}).symm)).submatrix (Prod.map id ε) id) ⊗ₖ
        (1 : Matrix (Wt × Yt) (Wt × Yt) ℂ)).submatrix
        (fun r : Fin O.k × ((Wd × Wt) × Yt) => ((r.1, r.2.1.1), (r.2.1.2, r.2.2))) id =
      (a * ((Real.sqrt ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) : ℝ) : ℂ)) ^
          Fintype.card {j // ¬ Pd j} •
        (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((((kronPow M.wirePin (Fintype.card {j // ¬ Pd j})).submatrix ε
          ((pinPowEquiv _ (Fintype.card {j // ¬ Pd j})).trans (Codes.sortedTailEquiv _ Pd)).symm) ⊗ₖ
            (1 : Matrix Wt Wt ℂ)) ⊗ₖ (1 : Matrix Yt Yt ℂ))) * Codes.sortedTailMerge _ O Pd Wt Yt cD) :=
  cutChain_sortedTailMerge _ O Pd (M.wireCut O a) M.wirePin _ (fun x => M.wireCut_eq O a x (hout x)) ε cD

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
