module

public import SymPlGH.Paper.Section15Lemma1572WholeListAssembly
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionRealisable
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionBundle
public import SymPlGH.Paper.Section15NumberingRealisable
public import SymPlGH.Paper.Section15AdjoinedRestriction

/-!
# Lemma 15.72(iii): every realisable central projection lies in `𝒞`

A central projection `z` of the algebra `𝒩` of numberings of the joint family of Lemma 15.67(a) is **realisable** when
`ι L_z ι^*` is a realisable map of the full lists of the family (a nonzero multiple of a gadget value at the charts of
the placement of the family). Presented over the adjoined frame `A` beside the string of legs `T` of the new points,
`E = J L_z J^*` is a realisable idempotent of `A ⊗ T` commuting with the two actions; by (L4) at every old place
(`oldPlaceThetaPass_sum_natural`) and the compression of the passages at the old places to the passage of `𝒩` through
the bundle (`wholeList_thetaPass_compress`), the passage of `𝒩` through every numbered bundle is natural for `L_z`.

* `realisableCentralProj_inNumberedC_of_length`: **every realisable central projection lies in `𝒞`**, at a length of
  the adjoined frame of the form `k + 1`.

Paper: Lemma 15.72(iii) (`𝒞` contains every realisable central projection); Lemma 15.p.5c (the projection rule with
the larger numbering); Lemma 15.67.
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

/-- **Every realisable central projection lies in `𝒞`** (Lemma 15.72(iii); Lemma 15.p.5c), at a length of the adjoined
frame of the form `k + 1`, given that the passages at the places commute with the regular projection of the adjoined
frame: for a self-adjoint central idempotent `z` of `𝒩` with `L_z` a realisable map of `𝒩`, the two actions of `z`
agree on the lift, at every place, of every object of grade zero. -/
theorem realisableCentralProj_inNumberedC_of_length_of
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {k' : ℕ}
    (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) (z : Fin k → ℂ)
    (hz : RegAlgCentral (frobRegAlg R) z) (hzz : regAlgProd (frobRegAlg R) z z = z)
    (hzs : regAlgStar (frobRegAlg R) z = z)
    (hfull : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z))
    (hQp : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
      PlacePassesCommute M xfer roots conj keep positive d B
        (adjoinedSortOf M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs)
        (adjoinedRegProj M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O)) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z := by
  refine (inNumberedC_iff M xfer roots conj keep positive d lxfer _ R O z).2 ⟨hz, fun B => ?_⟩
  have hL : (leftMulR (frobRegAlg R) z)ᴴ = leftMulR (frobRegAlg R) z := by
    rw [frobRegAlg_leftMulR_adj R z, hzs]
  have hK := adjoinedProj_oldPlaceThetaPass_natural M xfer roots conj keep positive d lxfer hpc hper R O B h hfull hzz
    (hQp B)
  exact passNatural_of_compressed _ (adjoinedJ M xfer roots conj keep positive d lxfer _ R O) _ _
    (adjoinedJ_iso M xfer roots conj keep positive d lxfer _ R O) hL
    (wholeList_thetaPass_compress M xfer roots conj keep positive d lxfer _ B R O) hK

/-- **Every realisable central projection lies in `𝒞`** (Lemma 15.72(iii); Lemma 15.p.5c), at a length of the adjoined
frame of the form `k + 1`: for a self-adjoint central idempotent `z` of `𝒩` with `L_z` a realisable map of `𝒩`, the two
actions of `z` agree on the lift, at every place, of every object of grade zero. -/
theorem realisableCentralProj_inNumberedC_of_length
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {k' : ℕ}
    (h : O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1) (z : Fin k → ℂ)
    (hz : RegAlgCentral (frobRegAlg R) z) (hzz : regAlgProd (frobRegAlg R) z z = z)
    (hzs : regAlgStar (frobRegAlg R) z = z)
    (hfull : NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z)) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z :=
  realisableCentralProj_inNumberedC_of_length_of M xfer roots conj keep positive d lxfer hpc hper R O h z hz hzz hzs
    hfull fun B => adjoinedRestriction_pass_comm M xfer roots conj keep positive d lxfer hpc hper R O B

/-- **The adjoined frame has at least three numbers** as soon as one bundle of the family is not empty: the unit of that
bundle is not zero (its product with the unit is the identity), so its coordinate set is not empty
(`card X = ‖η‖²`, the coordinate rule). -/
theorem adjoinedLength_of_nonempty {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc} (hne : ∃ t, Nonempty (W t).B.L)
    (Cs : (jointFamily lxfer W).Coords) (O : OuterOpening (shoreFamily M)) :
    ∃ k', O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) = k' + 1 := by
  obtain ⟨t, ⟨x⟩⟩ := hne
  have hc : (Fintype.card (Cs.X (Sum.inr t)) : ℂ) = ((W t).code.ηᴴ * (W t).code.η) () () := Cs.card_eq (Sum.inr t)
  have hη : (W t).code.η ≠ 0 := by
    intro h0
    have hu := (W t).code.frob.leftUnit
    rw [h0] at hu
    have e := congrFun (congrFun hu x) x
    have hP : (W t).code.P = 1 := rfl
    simp [SymPlGH.CopyPartition.insertLeftUnit, Matrix.mul_apply, hP] at e
  have hpos : 0 < Fintype.card (Cs.X (Sum.inr t)) := by
    by_contra hz
    have h0 : Fintype.card (Cs.X (Sum.inr t)) = 0 := by omega
    rw [h0, Nat.cast_zero] at hc
    apply hη
    have hm : (W t).code.ηᴴ * (W t).code.η = 0 := by
      ext ⟨⟩ ⟨⟩; exact hc.symm
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hm
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp hpos
  have hS : 0 < Fintype.card (Σ t, Cs.X (Sum.inr t)) := Fintype.card_pos_iff.mpr ⟨⟨t, y⟩⟩
  exact ⟨O.n + 2 * Fintype.card (Σ t, Cs.X (Sum.inr t)) - 1, by omega⟩

/-- **A realisable central projection** of `𝒩` (Lemma 15.72(iii)): a self-adjoint central idempotent `z` with `L_z`
a realisable map of `𝒩` (Lemma 13.restriction): `ι L_z ι^*` is the restriction to the numbering of a realisable map of
the full lists of the family commuting with the two actions of the list algebra. -/
def RealisableCentralProj {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (z : Fin k → ℂ) : Prop :=
  RegAlgCentral (frobRegAlg R) z ∧ regAlgProd (frobRegAlg R) z z = z ∧ regAlgStar (frobRegAlg R) z = z ∧
    NumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (leftMulR (frobRegAlg R) z)

/-- **The unit of `𝒩` is a realisable central projection**: the notion is inhabited. -/
theorem realisableCentralProj_one
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) :
    RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R (frobRegAlg R).unit := by
  have hmu := frobRegAlg_mul_unit R
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RegAlgCentral
    rw [leftMulR_unit', rightMulR_unit' _ hmu]
  · rw [regAlgProd_eq_leftMulR, leftMulR_unit', Matrix.one_mulVec]
  · unfold regAlgStar
    rw [leftMulR_unit', Matrix.conjTranspose_one, Matrix.one_mulVec]
  · rw [leftMulR_unit']
    exact numberingRealisable_one M xfer roots conj keep positive d lxfer hpc hper R

/-- **Every realisable central projection lies in `𝒞`** (Lemma 15.72(iii)), given one nonempty bundle of the family. -/
theorem realisableCentralProj_inNumberedC_of_nonempty_of
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z)
    (hQp : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
      PlacePassesCommute M xfer roots conj keep positive d B
        (adjoinedSortOf M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs)
        (adjoinedRegProj M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O)) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z := by
  obtain ⟨k', h⟩ := adjoinedLength_of_nonempty M xfer roots conj keep positive d lxfer hpc hne Cs O
  exact realisableCentralProj_inNumberedC_of_length_of M xfer roots conj keep positive d lxfer hpc hper R O h z
    hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hQp

/-- **Every realisable central projection lies in `𝒞`** (Lemma 15.72(iii)), given one nonempty bundle of the family. -/
theorem realisableCentralProj_inNumberedC_of_nonempty
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {z : Fin k → ℂ}
    (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :
    InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z :=
  realisableCentralProj_inNumberedC_of_nonempty_of M xfer roots conj keep positive d lxfer hpc hper hne R O hz
    fun B => adjoinedRestriction_pass_comm M xfer roots conj keep positive d lxfer hpc hper R O B

/-- **The cuts under a realisable central projection** (Lemma 15.72(iii)), given one nonempty bundle of the family:
the minimal projections of `𝒞` below `k` are finitely many orthogonal central projections with the sum `k`, each in
`𝒞`, and every element of `𝒞` is a scalar on each of them. -/
theorem numbered_cuts_under_realisable_of_nonempty_of
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hk : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk)
    (hQp : ∀ B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) hpc,
      PlacePassesCommute M xfer roots conj keep positive d B
        (adjoinedSortOf M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs O)
        (adjoinedLegs M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) Cs)
        (adjoinedRegProj M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O)) :
    ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
      kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
      (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O z → ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e) :=
  numbered_cuts_under M xfer roots conj keep positive d lxfer _ R O
    (realisableCentralProj_inNumberedC_of_nonempty_of M xfer roots conj keep positive d lxfer hpc hper hne R O hk hQp)
    hk.2.2.1 hk.2.1

/-- **The cuts under a realisable central projection** (Lemma 15.72(iii)), given one nonempty bundle of the family:
the minimal projections of `𝒞` below `k` are finitely many orthogonal central projections with the sum `k`, each in
`𝒞`, and every element of `𝒞` is a scalar on each of them. -/
theorem numbered_cuts_under_realisable_of_nonempty
    (hne : ∃ t, Nonempty (partCFamily M xfer roots conj keep positive d hpc t).B.L)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) (O : OuterOpening (shoreFamily M)) {kk : Fin k → ℂ}
    (hk : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R kk) :
    ∃ S : Finset (Fin k → ℂ), (∀ e, e ∈ S ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O kk e) ∧
      kk = ∑ e ∈ S, e ∧ (∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → regAlgProd (frobRegAlg R) e e' = 0) ∧
      (∀ e ∈ S, ∀ z, InNumberedC M xfer roots conj keep positive d lxfer
        (partCFamily M xfer roots conj keep positive d hpc) R O z → ∃ c : ℂ, regAlgProd (frobRegAlg R) e z = c • e) :=
  numbered_cuts_under_realisable_of_nonempty_of M xfer roots conj keep positive d lxfer hpc hper hne R O hk
    fun B => adjoinedRestriction_pass_comm M xfer roots conj keep positive d lxfer hpc hper R O B

end SymPlGH.Paper.Section15Steps
