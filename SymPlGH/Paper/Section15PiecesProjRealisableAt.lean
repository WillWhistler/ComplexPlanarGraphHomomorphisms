module

public import SymPlGH.Paper.Section15PiecesProjRealisable

/-!
# The projections of the labels of a bundle acting on any string of legs are realisable

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, let `ρ` be a dagger action of the code of a sort `s`
on a string of legs `T` (the wire `V Vᵛ` for `J′`), natural for the passages of every code of the family through `T`,
and realisable from the code beside `T` to `T` up to a nonzero scalar. Then the projection `Θ_x` of every numbered
label `x` on `𝒩 ⊗ T` is realisable in the sense of Lemma 13.restriction (`openedProj_realisable_at`): it is the
restriction of the averaged projection built with lists, a realisable map of the full lists beside `T` commuting with
`p ⊗ 1` and with both actions of the list algebra. This is the argument of `labelProj_realisable` with the string `T` in
the place of `Vᵛ V`.

For a bundle of the family, an action on `T` whose adjoint coaction is, up to a nonzero scalar, a member at the
normalized chart of the bundle beside `T` is realisable from the code beside `T` (`bundleAct_realisable_at`; Lemma 15.68,
by the paid scale of the product of the bundle).

Paper: Lemma 15.17(a); Lemma 15.68; Lemma 15.57; Lemma 13.19; Lemma 13.restriction.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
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
  (T : List Bool)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "VT" => jointLegCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) T

/-! ### An action of a bundle on a string of legs, realisable from the code -/

/-- **An action of a bundle of the family on a string of legs is realisable from its code beside the string**, up to
a nonzero scalar, when a nonzero multiple of its adjoint coaction is a member at the normalized chart of the bundle
beside the string (Lemma 15.68): read at the chart of the code of the placement by the paid scale of the product. -/
theorem bundleAct_realisable_at (u : PartCIndex)
    (υ : Matrix (strType q T) ((partCFamily M xfer roots conj keep positive d hpc u).B.L × strType q T) ℂ)
    (hN : ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : (partCFamily M xfer roots conj keep positive d hpc u).B.L × strType q T) y =>
          (placeSlice υ cy.1)ᴴ cy.2 y : Matrix _ (strType q T) ℂ) ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (shores (wordChartPinWord (Ls T).k fun i => ((Ls T).side i, (Ls T).current i)))
          (Fin.append (shores (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc u).B.X.word)))
            (shores (wordChartPinWord (Ls T).k fun i => ((Ls T).side i, (Ls T).current i))))
          (currents (wordChartPinWord (Ls T).k fun i => ((Ls T).side i, (Ls T).current i)))
          (Fin.append
            (currents (bundleAmb M (wordLen (partCFamily M xfer roots conj keep positive d hpc u).B.X.word)))
            (currents (wordChartPinWord (Ls T).k fun i => ((Ls T).side i, (Ls T).current i))))
          ((Ls T).chartOn (Ls T).fits_wordChartPinWord)
          (orderedProductChart (bundleChartA M (partCFamily M xfer roots conj keep positive d hpc u).B)
            ((Ls T).chartOn (Ls T).fits_wordChartPinWord))) :
    ∃ c : ℂ, c ≠ 0 ∧
      ((codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr u)).tensor (Ls T)).Realisable (Ls T)
        (c • υ) := by
  obtain ⟨k, hk, hN⟩ := hN
  have hA := local_adjoint C conj keep hN
  have e : (k • (fun (cy : (partCFamily M xfer roots conj keep positive d hpc u).B.L × strType q T) y =>
      (placeSlice υ cy.1)ᴴ cy.2 y : Matrix _ (strType q T) ℂ))ᴴ = star k • υ := by
    rw [Matrix.conjTranspose_smul]
    congr 1
    ext o ⟨l, i⟩
    simp [placeSlice, Matrix.conjTranspose_apply]
  rw [e] at hA
  have fT := (Ls T).fits_wordChartPinWord
  have hυ : ((bundleNormWC M xfer roots conj keep positive d
      (partCFamily M xfer roots conj keep positive d hpc u).B).tensor (Ls T)).Realisable (Ls T) (star k • υ) := by
    refine WordChart.realisable_of_bank ((bundleNormWC_fits M xfer roots conj keep positive d
      (partCFamily M xfer roots conj keep positive d hpc u).B).tensor fT) fT ?_
    rw [WordChart.chartOn_tensor (bundleNormWC_fits M xfer roots conj keep positive d
        (partCFamily M xfer roots conj keep positive d hpc u).B) fT,
      shores_tensor, currents_tensor, bundleNormWC_chartOn]
    exact hA
  have hb' := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper u
  set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep u with hb
  have h := (hb'.tensor (legString_wire (M := M) C positive T)).comp hυ
  refine ⟨star k * bs, mul_ne_zero (star_ne_zero.mpr hk)
    ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep _), h.of_eq ?_⟩
  have e2 : (bs • (1 : Matrix ((Fp).code (Sum.inr u)).H ((Fp).code (Sum.inr u)).H ℂ)) ⊗ₖ
      (1 : Matrix (strType q T) (strType q T) ℂ) = bs • (1 : Matrix _ _ ℂ) := by
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  rw [e2, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm bs (star k)]

/-! ### The passages through the string -/

/-- **The passage of every code of the family through a string of legs is a member at its chart.** -/
theorem legPass_realisable_at (t : Bool ⊕ PartCIndex) :
    ((codeWC M xfer roots conj keep positive d lxfer hpc hper t).tensor (Ls T)).Realisable
      ((Ls T).tensor (codeWC M xfer roots conj keep positive d lxfer hpc hper t)) ((VT).pass t) := by
  rcases t with s | u
  · have h := strCarrier_pass_mem_side M xfer C positive s T
    have e1 : (Cr).codeChart (Sum.inl s) =
        (outerCodeChart S.charts s : Matrix _ ((Fp).code (Sum.inl s)).H ℂ) := by
      kernel_exact Matrix.mul_one (outerCodeChart S.charts s)
    show _ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores ((Cr).amb (Sum.inl s))) (Ls T).side)
      (Fin.append (Ls T).side (shores ((Cr).amb (Sum.inl s))))
      (Fin.append (currents ((Cr).amb (Sum.inl s))) (Ls T).current)
      (Fin.append (Ls T).current (currents ((Cr).amb (Sum.inl s))))
      (orderedProductChart ((Cr).codeChart (Sum.inl s)) (Ls T).chart)
      (orderedProductChart (Ls T).chart ((Cr).codeChart (Sum.inl s)))
    rw [e1]
    kernel_exact h
  · set Bu := (partCFamily M xfer roots conj keep positive d hpc u).B
    set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep u with hbs
    have hX := bundleString_realisable M xfer roots conj keep positive d Bu lxfer T
    have hb := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper u
    have hLs := legString_wire (M := M) C positive T
    have h := ((hb.tensor hLs).comp hX).comp (hLs.tensor (hb.adjoint C conj keep))
    have hr : star bs = bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_real C conj keep u
    have h2' := h.of_eq (kron_scale_sandwich _ bs hr)
    obtain ⟨t0, ht0⟩ := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_sq C conj keep u
    have hne : bs * bs ≠ 0 := mul_ne_zero
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep u)
    have h2 := (FramedCyclicPresentation.localPalette D period).mem_of_smul_mem_field hne h2' ht0
    kernel_exact h2

variable (Cs : (Fp).Coords)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => Cs.framePass (VT)

/-- **The passage of the frame word through a string of legs is realisable** (Lemma 13.19: the cable of the passages
of the codes). -/
theorem framePass_leg_realisable_at :
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls T)).Realisable
      ((Ls T).tensor (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs)) cP := by
  have h := (Cr).cable_mem ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full
    xfer roots C conj keep) (local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep)
    (Ls T).iso (legString_wire (M := M) C positive T) (VT)
    (fun t => legPass_realisable_at M xfer roots conj keep positive d lxfer hpc hper T t) Cs.frameWord
  kernel_exact h

/-! ### The projections of the labels -/

variable {s : Bool ⊕ PartCIndex} {ρ : Matrix (strType q T) (((Fp).code s).H × strType q T) ℂ}

/-- **The opened projection of a label built with lists is realisable**, up to a nonzero scalar. -/
theorem listOpenedProj_realisable_at
    (hυ : ∃ c : ℂ, c ≠ 0 ∧
      ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor (Ls T)).Realisable (Ls T) (c • ρ))
    (x : Cs.X s) : ∃ c : ℂ, c ≠ 0 ∧
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls T)).Realisable
        ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls T))
        (c • Cs.listOpenedProj s ρ x) := by
  obtain ⟨c, hc, hυ⟩ := hυ
  have hF := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hLs := legString_wire (M := M) C positive T
  have hβ := (fullMerge_realisable M xfer roots conj keep positive d lxfer hpc hper Cs s x).adjoint C conj keep
  have t1 := hβ.tensor hLs
  have t2 := WordChart.Realisable.assocR hF (codeWC_wire M xfer roots conj keep positive d lxfer hpc hper s) hLs
  have t3 := hF.tensor hυ
  refine ⟨c, hc, ((t1.comp t2).comp t3).of_eq ?_⟩
  rw [FrobCodeFamily.Coords.listOpenedProj_eq_comp, Matrix.kronecker_smul, Matrix.smul_mul]
  simp only [FrobCodeFamily.Coords.fullMerge, Matrix.mul_assoc]

variable {Cs} {k : ℕ} (R : Cs.FrameResolution k)

local notation "Str" => strType q T

/-- **The label projection built with lists and averaged over both actions** (Lemma 13.restriction), on a string of
legs. -/
def listLabelRepAt (ρ : Matrix (strType q T) (((Fp).code s).H × strType q T) ℂ) (x : Cs.X s) :
    Matrix (Cs.frameCode.H × Str) (Cs.frameCode.H × Str) ℂ :=
  fullRepOp Cs.fullMul cP (Cs.listOpenedProj s ρ x)

/-- **The averaged label projection restricts to the label projection.** -/
theorem listLabelRepAt_restrict (hρ : ((Fp).code s).PlaceAction ρ)
    (nat : ∀ t, SymPlGH.Even.Record.PassReaderNatural ((VT).pass t) ((Fp).T t s) (placeSlice ρ)) (x : Cs.X s) :
    (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * listLabelRepAt M xfer roots conj keep positive d lxfer hpc T ρ x *
      (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) = R.openedProj s ρ x := by
  have hLP := SymPlGH.Paper.Section15.labelProjections_of R hρ (VT) nat
  set V := VT
  have hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Cs.listOpenedProj s ρ x =
      R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    have e := R.openedProj_eq_restrict s ρ x
    have k1 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * R.openedProj s ρ x *
          (R.ι ⊗ₖ (1 : Matrix Str Str ℂ))ᴴ) =
        R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    have k2 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) *
        Cs.listOpenedProj s ρ x) = (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Cs.listOpenedProj s ρ x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
    rw [← k2, ← e]
    exact k1
  have hJL : ∀ a, (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    intro a
    have h := hLP.2.2.2.1 x (Pi.single a 1)
    have e : leftMulM R.toSlotFrame.mul (Pi.single a 1) = basisLeftMul (Cs.compMul R.ι) a := by
      ext i b
      simp [leftMulM, basisLeftMul, Pi.single_apply]
      rfl
    rw [e] at h
    exact h
  have hJR : ∀ a, R.openedProj s ρ x * basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a =
      basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a * R.openedProj s ρ x :=
    comm_basisRightAct_of_through (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x' y'' y => R.carrierPass_mul V y' v x' y y'') (hLP.2.2.2.2 x)
  exact fullRepOp_restrict Cs.fullMul R.iso (fullMul_compress M xfer roots conj keep positive d lxfer hpc R)
    R.toResolvedFrame.special (R.framePass_range V) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2 hMJ hJL hJR

/-- **The projection of a numbered label on `𝒩 ⊗ T` is realisable** (Lemma 15.17(a), Lemma 13.restriction), for a
dagger action of the code on the string of legs `T`, natural for the passages of every code through `T`, and
realisable from the code beside `T` up to a nonzero scalar. -/
theorem openedProj_realisable_at (hρ : ((Fp).code s).PlaceAction ρ)
    (nat : ∀ t, SymPlGH.Even.Record.PassReaderNatural ((VT).pass t) ((Fp).T t s) (placeSlice ρ))
    (hυ : ∃ c : ℂ, c ≠ 0 ∧
      ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor (Ls T)).Realisable (Ls T) (c • ρ))
    (x : Cs.X s) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (VT) (VT) (Ls T) (Ls T)
      (R.openedProj s ρ x) := by
  have hc := framePass_leg_realisable_at M xfer roots conj keep positive d lxfer hpc hper T Cs
  set V := VT
  set F := listLabelRepAt M xfer roots conj keep positive d lxfer hpc T ρ x with hF
  have hassoc := assoc_apply_of_laws Cs.fullMul_laws
  have hfrob := frobenius_apply_of_laws Cs.fullMul_laws
  have cu := (V.cable_unitary Cs.frameWord).1
  have cu' := (V.cable_unitary Cs.frameWord).2
  have pm : ∀ (y' : Str) (v x' y'' : Cs.frameCode.H) (y : Str),
      ∑ t, cP (y', v) (t, y) * Cs.fullMul t (x', y'') =
        ∑ y₁, ∑ s, ∑ t, cP (y₁, s) (y'', y) * cP (y', t) (x', y₁) * Cs.fullMul v (t, s) :=
    fun y' v x' y'' y => passNatural_successive_apply (Cs.framePass_fullMul _) y' v x' y y''
  have hproj : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F = F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) :=
    fullRepOp_comm_proj Cs.fullMul R.fullMul_mul_range_kronecker_one _
  have hres := listLabelRepAt_restrict M xfer roots conj keep positive d lxfer hpc T R hρ nat x
  obtain ⟨c, hc0, hE⟩ := listOpenedProj_realisable_at M xfer roots conj keep positive d lxfer hpc hper T Cs hυ x
  refine ⟨F, hproj.symm, ?_, ⟨c, hc0, ?_⟩, ?_, ?_⟩
  · have kP : (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have kPP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, isoProj_idem R.iso]
    rw [← hres, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F
        = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F) := by
          rw [← Matrix.mul_assoc, kPP]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) := by
          rw [Matrix.mul_assoc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) F, ← hproj]
      _ = _ := by rw [← kP]; simp only [Matrix.mul_assoc]; rfl
  · rw [hF, listLabelRepAt, ← fullRepOp_smul]
    exact fullRepOp_realisable C conj keep (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      (legString_wire (M := M) C positive T) (fullMul_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs))
      hc hE
  · exact comm_leftMulM_of_basis Cs.fullMul fun a => fullRepOp_comm_left Cs.fullMul hassoc hfrob _ a
  · intro z
    exact comm_rightAct_of_basis Cs.fullMul cP
      (fun a => fullRepOp_comm_right Cs.fullMul hassoc hfrob cu cu' (fun y' v x' y'' y => pm y' v x' y'' y) _ a) z

end SymPlGH.Paper.Section15Steps
