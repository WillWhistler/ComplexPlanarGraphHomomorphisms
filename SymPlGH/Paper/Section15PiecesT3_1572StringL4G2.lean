module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Frame
public import SymPlGH.Paper.Section15Lemma1572AdjoinedProjectionRealisable

/-!
# Lemma 15.76 (T3): the lift of a realisable map beside a string of legs is realisable

The paragraph *The projection rule with the larger numbering* of Lemma 15.67 (Lemma 15.72(iii)), beside a string of
legs `T`: for a map `G` of the full lists beside `T` that is realisable up to a nonzero scale, the lift
`(i ⊗ 1) G (i ⊗ 1)ᴴ` is realisable up to a nonzero scale on the string of legs `T_A T` of the adjoined frame. The
presentation `i`, times the scale of the products of the new codes, is realisable from the frame word to the list wire
of the adjoined frame beside the cell word of the new points (Lemma 15.17); beside the string `T` it is the
presentation beside the identity of `T`, and the sandwich is read on the string of legs `T_A T`.

* `stringPresentRealisable_holds`: the target `StringPresentRealisable` for every string of legs `T`.

Paper: Lemma 15.76 (T3); Lemma 15.67 (the projection rule with the larger numbering); Lemmas 13.28, 15.17, 15.72(iii).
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
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Opened
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker ComplexOrder Notation.Lp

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


set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => newCellWord (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs
  (bundleCellWord M xfer roots conj keep positive d Wc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Pf" => presentFrame (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O
  (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc)
  (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dd" => shorePaletteFrameData M xfer roots conj keep positive

set_option quotPrecheck false in
set_option hygiene false in
local notation "NS" => FrameChain.newSorts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs

/-- **The presentation of the frame word over the adjoined frame, times the scale of the products of the new codes,
is realisable** from the frame word to the list wire of the adjoined frame beside the cell word of the new points
(Lemma 15.17; Lemma 15.72(iii)). -/
theorem presentFrame_scaled_realisable :
    ∃ b : ℂ, b ≠ 0 ∧ (frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
      (((shoreKindCharts M).listChart (sA)).tensor (legLetterChart M (CW))) (b • Pf) := by
  have adj : (Lp).AdjointClosed := fun h => local_adjoint C conj keep h
  have ew : CodeRanges.EmptyWire D period :=
    local_emptyWire (xfer := xfer) (roots := roots) (charts := S.charts) C conj keep
  have hP := shorePaletteFrameData_slotPasses M xfer roots conj keep positive
  have hL := (Cr).listEmb_bank_scaled (bundleEmb M xfer roots conj keep positive d lxfer Wc)
    (amb := fun t => bundleAmb M (wordLen ((Wc) t).B.X.word))
    (ambChart := fun t => bundleAmbChart M (wordLen ((Wc) t).B.X.word))
    (fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep t) ew
    (fun t => bundleEmb_scaled_mem M xfer roots conj keep positive d lxfer hpc hper C t) (NS)
  have hR := regroupMat_bank_of (Dd) (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d Wc)
    (bundleCellEquiv M xfer roots conj keep positive d Wc) (fun t => bundleAmbChart_iso M _) adj hP
    (shorePalette_hNew M xfer roots conj keep positive d Wc) (NS)
  have hiso := regroupAmbChart_iso (amb := fun t => bundleAmb M (wordLen ((Wc) t).B.X.word))
    (I := fun t => (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d Wc t))
    (ambChart := fun t => bundleAmbChart M (wordLen ((Wc) t).B.X.word)) (fun t => bundleAmbChart_iso M _) (NS)
  have hN := (Lp).currentCodeMapBank_series (by convert hiso <;> rfl) hL hR
  rw [Matrix.mul_smul] at hN
  have hI := (Cr).adjoinedPresent_bank_scaled (Dd) (bundleLetterCarrier M)
    (bundleCellWord M xfer roots conj keep positive d Wc) Cs O adj ew
    ((bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges_full xfer roots C conj keep) hP
    (shorePalette_hOld M xfer roots conj keep positive d hpc lxfer hper)
    (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc) _ hN
  set b := ((NS).map fun t => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep
    t).prod with hbdef
  have hb : b ≠ 0 := by
    rw [hbdef]
    exact List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun t _ ht => (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep t ht)
  refine ⟨b, hb, ?_⟩
  rw [← shorePalChart_eq M xfer roots conj keep positive, ← cableListChart_eq M]
  exact hI

/-- **The lift of a realisable map beside a string of legs is realisable at the adjoined frame** (Lemma 15.72(iii),
Lemma 13.28): a nonzero multiple of `(i ⊗ 1) G (i ⊗ 1)ᴴ` is realisable on the string of legs `T_A T`. -/
theorem stringPresentRealisable_holds (T : List Bool) :
    StringPresentRealisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs) O T := by
  intro Gm ⟨c, hc, hX⟩
  obtain ⟨b, hb, hI⟩ := presentFrame_scaled_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs) O
  have wT := legString_wire (M := M) C positive T
  have wTA := legString_wire (M := M) C positive (TA)
  have wL := kindList_one_realisable M xfer (sA)
  have hIT := hI.tensor wT
  have hIa := hIT.adjoint C conj keep
  have hBig := (hIa.comp hX).comp hIT
  -- from the string of legs `T_A T` to the cell word beside `T`
  have in1 := wL.tensor (legString_split_realisable M positive (TA) T)
  have in2 := WordChart.Realisable.assocL wL wTA wT
  have in3 := (wL.tensor (legString_toLetter M positive (CW))).tensor wT
  -- back
  have out1 := (wL.tensor (legLetterChart_toString M positive (CW))).tensor wT
  have out2 := WordChart.Realisable.assocR wL wTA wT
  have out3 := wL.tensor (legString_join_realisable M positive (TA) T)
  have total := ((((in1.comp in2).comp in3).comp hBig).comp out1).comp out2 |>.comp out3
  have hs : b * c * star b ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) (star_ne_zero.mpr hb)
  refine ⟨b * c * star b, hs, total.of_eq ?_⟩
  have eIn : (((1 : Matrix ((shoreFamily M).Tup (sA)) ((shoreFamily M).Tup (sA)) ℂ) ⊗ₖ
        coordRelabel (wordLegsEquiv q (CW))) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
      (coordRelabel (Equiv.prodAssoc _ _ _) *
        ((1 : Matrix ((shoreFamily M).Tup (sA)) ((shoreFamily M).Tup (sA)) ℂ) ⊗ₖ
          coordRelabel (strAppendEquiv (q := q) (TA) T).symm)) =
      coordRelabel (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T).symm := by
    rw [one_kron_coordRelabel, coordRelabel_kron_one, one_kron_coordRelabel, coordRelabel_mul_coordRelabel,
      coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl
  have eOut : ((1 : Matrix ((shoreFamily M).Tup (sA)) ((shoreFamily M).Tup (sA)) ℂ) ⊗ₖ
        coordRelabel (strAppendEquiv (q := q) (TA) T)) *
      (coordRelabel (Equiv.prodAssoc _ _ _).symm *
        (((1 : Matrix ((shoreFamily M).Tup (sA)) ((shoreFamily M).Tup (sA)) ℂ) ⊗ₖ
          coordRelabel (wordLegsEquiv q (CW)).symm) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))) =
      coordRelabel (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T) := by
    simp only [one_kron_coordRelabel, coordRelabel_kron_one, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl
  have eBig : ((b • Pf) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
      ((c • Gm) * ((b • Pf) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ) =
      (b * c * star b) • adjoinedLift (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O
        (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc)
        (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc) Gm := by
    unfold adjoinedLift
    simp only [Matrix.smul_kronecker, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1
    ring
  calc _ = coordRelabel (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T) *
        (((b • Pf) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
          ((c • Gm) * ((b • Pf) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ)) *
        coordRelabel (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T).symm := by
        rw [← eIn, ← eOut]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [coordRelabel_mul_mul_coordRelabel, Equiv.symm_symm, eBig, stringPresentLift]
        rfl

end SymPlGH.Paper.Section15Steps
