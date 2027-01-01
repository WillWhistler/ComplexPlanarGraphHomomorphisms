module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Tail
public import SymPlGH.Paper.Section15BundlesLegMates
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich

/-!
# Lemma 15.76 (T3): the passages at the old places beside a string, summed, through the presentation

The paragraph *The projection rule with the larger numbering* of Lemma 15.67 beside a string of legs `T`: the
presentation `J_T = J ⊗ 1_T` of `𝒩 ⊗ T` over the adjoined frame carries the passages at the old places of a bundle
through `T_A T`, summed, to the passage of the bundle through `𝒩` followed by that through `T`.

* `bundlePassB_append_juxt`: the bundle passes `T_A T` as `T_A`, then `T` (Lemma 15.57);
* `oldPlaceThetaPassT_eq_tail`: the passage at an old place through `T_A T` is that through `T_A`, followed by the
  passage of the bundle through `T`;
* `stringThetaCompress_holds`: **`StringThetaCompress`**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemma 15.57; Lemma 15.72(iii); Section 15.11, (L1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.FrameChainRange (thetaPassOf adjoinedThetaPass)
open SymPlGH.Evaluation.Odd.Codes.FrameChain (newCellWord)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)
  {k : ℕ} {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
  (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "sA" => adjoinedSortOf M xfer roots conj keep positive d lxfer Wc Cs O

set_option quotPrecheck false in
set_option hygiene false in
local notation "TA" => adjoinedLegs M xfer roots conj keep positive d lxfer Wc Cs


/-- **The bundle passes `T_A T` as `T_A`, then `T`** (Lemma 15.57), read through the splitting of the string. -/
theorem bundlePassB_append_juxt
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T₁ T : List Bool) :
    bundlePassB M xfer roots conj keep positive d B (T₁ ++ T) =
      (juxtPass (bundlePassB M xfer roots conj keep positive d B T₁) (bundlePassB M xfer roots conj keep positive d B T)).submatrix
        (Prod.map (strAppendEquiv (q := q) T₁ T) id) (Prod.map id (strAppendEquiv (q := q) T₁ T)) := by
  rw [bundlePassB_append]
  ext ⟨r, l'⟩ ⟨l, u⟩
  rw [bundleAppendPass_apply]
  rfl

/-- The splitting `A ⊗ T_A T ≃ (A ⊗ T_A) ⊗ T` of the presentation `J_T`. -/
abbrev frameLegSplit (T : List Bool) :
    (shoreFamily M).Tup (sA) × strType q (TA ++ T) ≃ ((shoreFamily M).Tup (sA) × strType q (TA)) × strType q T :=
  ((Equiv.refl _).prodCongr (strAppendEquiv (q := q) (TA) T)).trans (Equiv.prodAssoc _ _ _).symm

/-- **The passage at an old place through `T_A T`** is the passage through `T_A`, followed by the passage of the bundle
through `T`. -/
theorem oldPlaceThetaPassT_eq_tail
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T : List Bool) (l r : Fin (O.n + 2)) :
    oldPlaceThetaPassT M xfer roots conj keep positive d lxfer hpc (Cs := Cs) O B T l r =
      (tailPass (oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r)
          (bundlePassB M xfer roots conj keep positive d B T)).submatrix
        (Prod.map (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T) id)
        (Prod.map id (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T)) := by
  unfold oldPlaceThetaPassT oldPlaceThetaPass
  split_ifs with h
  · unfold adjoinedThetaPass
    rw [bundlePassB_append_juxt, thetaPassOf_reindex, thetaPassOf_tail, Matrix.submatrix_submatrix]
    rfl
  · rw [tailPass_zero]
    rfl

set_option maxHeartbeats 1600000 in
/-- **`StringThetaCompress`** (Lemma 15.67, the projection rule with the larger numbering, beside a string of legs):
`(J_Tᴴ ⊗ 1)(Σ_c K_c)(1 ⊗ J_T)` is the passage of the bundle through `𝒩`, followed by that through `T`. -/
theorem stringThetaCompress_holds (T : List Bool) :
    StringThetaCompress M xfer roots conj keep positive d lxfer hpc R O T := by
  intro B
  have hsum : (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPassT M xfer roots conj keep positive d lxfer hpc (Cs := Cs) O B T l r) =
      (tailPass (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r)
          (bundlePassB M xfer roots conj keep positive d B T)).submatrix
        (Prod.map (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T) id)
        (Prod.map id (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T)) := by
    simp only [oldPlaceThetaPassT_eq_tail, tailPass_sum, submatrix_finsum]
  have hJ : stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T =
      ((adjoinedJ M xfer roots conj keep positive d lxfer Wc R O) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
        (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T) (Equiv.refl _) := rfl
  set φ := (frameLegSplit M xfer roots conj keep positive d lxfer hpc O T) with hφ
  have hL : (stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ) =
      ((((adjoinedJ M xfer roots conj keep positive d lxfer Wc R O) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ) ⊗ₖ
        (1 : Matrix B.L B.L ℂ)).submatrix (Equiv.refl _) (φ.prodCongr (Equiv.refl B.L)) := by
    rw [hJ]
    ext ⟨a, b⟩ ⟨c, b'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hR : (1 : Matrix B.L B.L ℂ) ⊗ₖ stringPresentJ M xfer roots conj keep positive d lxfer hpc R O T =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ ((adjoinedJ M xfer roots conj keep positive d lxfer Wc R O) ⊗ₖ
        (1 : Matrix (strType q T) (strType q T) ℂ))).submatrix ((Equiv.refl B.L).prodCongr φ) (Equiv.refl _) := by
    rw [hJ]
    ext ⟨b, a⟩ ⟨b', c⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [hsum, hL, hR]
  have hK : (tailPass (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r)
          (bundlePassB M xfer roots conj keep positive d B T)).submatrix
        (Prod.map φ id) (Prod.map id φ) =
      (tailPass (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer Wc B O l r)
          (bundlePassB M xfer roots conj keep positive d B T)).submatrix
        (φ.prodCongr (Equiv.refl B.L)) ((Equiv.refl B.L).prodCongr φ) := rfl
  rw [hK, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
  rw [tailPass_compress, wholeList_thetaPass_compress, ← liftStrandPass_tail]
  rfl

end SymPlGH.Paper.Section15Steps
