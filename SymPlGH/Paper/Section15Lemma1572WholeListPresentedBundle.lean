module

public import SymPlGH.Paper.Section15Lemma1572WholeListPresentedPass
public import SymPlGH.Paper.Section15Lemma1572WholeListBundleSlots
public import SymPlGH.Paper.Section15StepsBundlesPlacePartLift

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: the parts at the old places of a bundle, summed,
# through the presentation

Paragraph *The projection rule with the larger numbering* of Lemma 15.67, at the joint family of the coarse label
wires and the bundles with products. For a bundle `X̲` and the frame `A` of an outer opening with one pair for each new
point, let `K_c = (1_A ⊗ R̲_{X,T})(Θ_c τᴴ ⊗ 1_T)` be the passage at the old place `c` read on the bundle, with
`Θ_c` the part of `A ⊗ X̲` at `c`, `τ` the passage of `A` through `X̲` and `T` the string of legs of the new points.
Then the presentation `J` of the regular frame carries `Σ_c K_c` to the adjoint of the passage of the regular frame
through the bundle as a carrier of the joint family: `(Jᴴ ⊗ 1) (Σ_c K_c) (1 ⊗ J) = (p_{X̲})ᴴ`.

* `thetaPassOf_reindex`: `K` read in other coordinates of the word;
* `wholeList_thetaPass_compress`: **`(Jᴴ ⊗ 1) (Σ_c K_c) (1 ⊗ J) = (p_{X̲})ᴴ`**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.17, 15.57, 15.59, 15.60, 15.67;
Lemma 15.72(iii).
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

section Reindex

variable {A Tw Tw' Y : Type} [Fintype A] [DecidableEq A] [Fintype Tw] [DecidableEq Tw] [Fintype Tw']
  [DecidableEq Tw'] [Fintype Y] [DecidableEq Y]

/-- **`K_Z` read in other coordinates of the word.** -/
theorem thetaPassOf_reindex (e : Tw' ≃ Tw) (Z : Matrix (A × Y) (Y × A) ℂ) (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    thetaPassOf Z (S.submatrix (Prod.map e id) (Prod.map id e)) =
      (thetaPassOf Z S).submatrix (Prod.map (Prod.map id e) id) (Prod.map id (Prod.map id e)) := by
  unfold thetaPassOf
  have h1 : ((1 : Matrix A A ℂ) ⊗ₖ S.submatrix (Prod.map e id) (Prod.map id e)).submatrix
        (Equiv.prodAssoc A Tw' Y) (Equiv.prodAssoc A Y Tw') =
      (((1 : Matrix A A ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc A Tw Y) (Equiv.prodAssoc A Y Tw)).submatrix
        (Prod.map (Prod.map id e) id) ((Equiv.refl (A × Y)).prodCongr e) := by
    ext ⟨⟨a, w⟩, y⟩ ⟨⟨a', y'⟩, w'⟩
    rfl
  have h2 : (Z ⊗ₖ (1 : Matrix Tw' Tw' ℂ)).submatrix id (Equiv.prodAssoc Y A Tw').symm =
      ((Z ⊗ₖ (1 : Matrix Tw Tw ℂ)).submatrix id (Equiv.prodAssoc Y A Tw).symm).submatrix
        ((Equiv.refl (A × Y)).prodCongr e) (Prod.map id (Prod.map id e)) := by
    ext ⟨⟨a, y⟩, w⟩ ⟨y', ⟨a', w'⟩⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [h1, h2, Matrix.submatrix_mul_equiv]

end Reindex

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  {k : ℕ} {Cs : (jointFamily lxfer W).Coords} (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M))

/-- **The passage at an old place, read on the bundle**: `K_c = (1_A ⊗ R̲_{X,T})(Θ_c τᴴ ⊗ 1_T)` at the old slots
`𝔩, 𝔯` of the frame `A` with the pairs of the new points, `T` their string of legs, and `0` at a pair of slots that
is not a place. -/
noncomputable def oldPlaceThetaPass (l r : Fin (O.n + 2)) :
    Matrix (((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)) × B.L)
      (B.L × ((shoreFamily M).Tup (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O) ×
        strType q (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))) ℂ :=
  if h : O.sort l = false ∧ O.sort r = true then
    adjoinedThetaPass
      (bundleTheta (adjoinedSort (shoreFamily M) O (Fintype.card (Σ t, Cs.X (Sum.inr t))))
        (oldSlot O (Σ t, Cs.X (Sum.inr t)) l) (oldSlot O (Σ t, Cs.X (Sum.inr t)) r)
        ((adjoinedSort_oldSlot O (Σ t, Cs.X (Sum.inr t)) l).trans h.1)
        ((adjoinedSort_oldSlot O (Σ t, Cs.X (Sum.inr t)) r).trans h.2)
        (partBim M xfer roots conj keep positive d B))
      ((shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B)
        (adjoinedSortOf M xfer roots conj keep positive d lxfer W Cs O))
      (bundlePassB M xfer roots conj keep positive d B (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs))
  else 0

/-- **(4) The passages at the old places of a bundle, summed, through the presentation** (paragraph *The projection
rule with the larger numbering* of Lemma 15.67): `(Jᴴ ⊗ 1) (Σ_c K_c) (1 ⊗ J) = (p_{X̲})ᴴ`, `p_{X̲}` the passage of the
regular frame of the joint family through the bundle. -/
theorem wholeList_thetaPass_compress :
    ((adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)) *
        (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
          oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) *
        ((1 : Matrix B.L B.L ℂ) ⊗ₖ adjoinedJ M xfer roots conj keep positive d lxfer W R O) =
      (R.carrierPass (bundleJointCarrier lxfer W B))ᴴ := by
  set J := Σ t, Cs.X (Sum.inr t) with hJ
  set A := adjoinedSort (shoreFamily M) O (Fintype.card J) with hA
  set e := adjoinedLegsEquiv M xfer roots conj keep positive d lxfer W Cs with he
  set τ := (shoreFamily M).framePassage (partCarrier M xfer roots conj keep positive d B) A with hτ
  set Sm := bundlePassB M xfer roots conj keep positive d B (adjoinedLegs M xfer roots conj keep positive d lxfer W Cs)
    with hSm
  -- the total part `Θ`
  set Θ : Matrix ((shoreFamily M).Tup A × B.L) ((shoreFamily M).Tup A × B.L) ℂ :=
    ∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
      (if h : O.sort l = false ∧ O.sort r = true then
        bundleTheta A (oldSlot O J l) (oldSlot O J r) ((adjoinedSort_oldSlot O J l).trans h.1)
          ((adjoinedSort_oldSlot O J r).trans h.2) (partBim M xfer roots conj keep positive d B) else 0) with hΘ
  have hsumK : (∑ l ∈ Finset.univ.filter (fun l => O.sort l = false),
      ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
        oldPlaceThetaPass M xfer roots conj keep positive d lxfer W B O l r) = adjoinedThetaPass Θ τ Sm := by
    rw [hΘ, FrameChainRange.adjoinedThetaPass_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [FrameChainRange.adjoinedThetaPass_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold oldPlaceThetaPass
    split_ifs with h
    · rfl
    · unfold adjoinedThetaPass thetaPassOf
      simp
  have hsum := theta_adjoined_compress_sum O J Cs.newEnum (partBim M xfer roots conj keep positive d B)
    (fun l h => (adjoinedSort_oldSlot O J l).trans h) (fun r h => (adjoinedSort_oldSlot O J r).trans h)
  have hsum' : ((adjoinedIota (shoreFamily M) O J Cs.newEnum)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * Θ *
      (adjoinedIota (shoreFamily M) O J Cs.newEnum ⊗ₖ (1 : Matrix B.L B.L ℂ)) = 1 := by
    rw [← hsum, hΘ, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> first | rfl | simp
  have hmain := FrameChainRange.presented_thetaPass_compress (shoreFamily M) (bundleFamily lxfer W)
    (bundleMixed lxfer W) Cs O (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer W)
    (bundleCellWord M xfer roots conj keep positive d W) (bundleCellEquiv M xfer roots conj keep positive d W)
    (bundleCodeCarrier M xfer roots conj keep positive d B) (slotWordPass M xfer roots conj keep positive d B) R
    (bundleEmb_iso M xfer roots conj keep positive d lxfer W) (bundleJointCarrier lxfer W B) (fun s => rfl)
    (jointSlot_natural M xfer roots conj keep positive d B lxfer W)
    (slotWordPass_empty M xfer roots conj keep positive d B)
    (slotWordPass_tensor M xfer roots conj keep positive d B)
    (slotWordPass_halfBraid M xfer roots conj keep positive d B) Θ hsum'
  rw [hsumK]
  rw [← hmain]
  -- reindex the word between its coordinates and its string of legs
  have hS : (slotWordPass M xfer roots conj keep positive d B (newCellWord (shoreFamily M) (bundleFamily lxfer W)
      (bundleMixed lxfer W) Cs (bundleCellWord M xfer roots conj keep positive d W)))ᴴ =
      Sm.submatrix (Prod.map e id) (Prod.map id e) := by
    rw [conjTranspose_submatrix, conjTranspose_conjTranspose]
  rw [hS]
  unfold adjoinedThetaPass
  rw [thetaPassOf_reindex]
  set PJ := presentJ (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
    (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
    (bundleCellEquiv M xfer roots conj keep positive d W) R with hPJ
  set Kt := thetaPassOf (Θ * τᴴ) Sm with hKt
  set E1 := ((Equiv.refl ((shoreFamily M).Tup A)).prodCongr e).prodCongr (Equiv.refl B.L) with hE1
  set E2 := (Equiv.refl B.L).prodCongr ((Equiv.refl ((shoreFamily M).Tup A)).prodCongr e) with hE2
  have hP : (adjoinedJ M xfer roots conj keep positive d lxfer W R O)ᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ) =
      (PJᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)).submatrix id E1.symm := by
    unfold adjoinedJ
    ext ⟨a, b⟩ ⟨⟨c, w⟩, b'⟩
    rfl
  have hQ : (1 : Matrix B.L B.L ℂ) ⊗ₖ adjoinedJ M xfer roots conj keep positive d lxfer W R O =
      ((1 : Matrix B.L B.L ℂ) ⊗ₖ PJ).submatrix E2.symm id := by
    unfold adjoinedJ
    ext ⟨b, ⟨c, w⟩⟩ ⟨b', a⟩
    rfl
  have hK : Kt = (Kt.submatrix E1 E2).submatrix E1.symm E2.symm := by
    rw [Matrix.submatrix_submatrix]
    simp
  change _ = (PJᴴ ⊗ₖ (1 : Matrix B.L B.L ℂ)) * Kt.submatrix E1 E2 * ((1 : Matrix B.L B.L ℂ) ⊗ₖ PJ)
  rw [hP, hQ, hK, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  simp

end SymPlGH.Paper.Section15Steps
