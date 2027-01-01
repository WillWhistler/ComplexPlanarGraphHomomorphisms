module

public import SymPlGH.Paper.Section15StepsNumberingsSum
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergePoints
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRealize
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Evaluation.Frames.FrameRestrict

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: the parts at the old places, read on the old
# regular range, and their sum

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. Over the frame `A` of an outer opening `O`
with the pairs `J` adjoined, the projection `Θ_c` of the part of `A ⊗ X̲` at a place `c = (𝔩, 𝔯)` of old slots, read
on the coordinates `ι′ = O.res.ι ⊗ 1` of the old regular range (`adjoinedIota`), is the sum over the merges of the
copies of the projection `Θ_c` of the numberings of `O` (Lemma 15.60); so these compressed parts add up to `1`.

* `bundleTheta_eq_slotInd`: `Θ_c = Σ_{a,b} R_{[a at 𝔩][b at 𝔯]} ⊗ l(e_{(a,b)})`, the labels read as points;
* `rawAdjoinedMerge_adjoint_mulVec_frameProd`: the adjoint raw merges are multiplicative on vectors;
* `adjoinedIota_listRight_place`: `ι′ᴴ R_{p_c} ι′ = Σ_m m (R_{b,𝔯} R_{a,𝔩}) mᴴ`;
* `theta_adjoined_compress`: **`(ι′ᴴ ⊗ 1) Θ_c (ι′ ⊗ 1) = mergedMap m (Θ^{num}_c)`**;
* `theta_adjoined_sum`, `theta_adjoined_compress_sum`: **these add up to `1` over the old places**;
* `theta_adjoined_range`: `(ι′ι′ᴴ ⊗ 1) Θ_c (ι′ι′ᴴ ⊗ 1) = (ι′ ⊗ 1) mergedMap m (Θ^{num}_c) (ι′ ⊗ 1)ᴴ`;
* `present_oldReg_fix`: **the presentation of the frame word through the coordinates of a resolution lies in the old
  regular range**, `(ι′ι′ᴴ ⊗ 1) i_R J_w = i_R J_w`.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.17, 15.60.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (mergedMap mergedMap_sum mergedMap_kron slotPoint)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The part at a place, with the labels read as points -/

section Points

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {L : Type} [Fintype L] [DecidableEq L]

theorem slotPoint_eq_slotInd (i : Fin N) (s : Bool) (hs : sort i = s) (a : F.X (sort i)) :
    slotPoint F sort i a = fun t => if (⟨sort i, t i⟩ : F.Pt) = ⟨s, cast (congrArg F.X hs) a⟩ then 1 else 0 := by
  subst hs
  funext t
  simp only [slotPoint, cast_eq]
  by_cases h : t i = a
  · simp [h]
  · rw [if_neg h, if_neg]
    intro e
    exact h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

/-- The indicator of the tuples with the label `c` at the number `i`, on any frame. -/
abbrev ptInd (i : Fin N) (c : F.Pt) : F.Tup sort → ℂ := fun t => if (⟨sort i, t i⟩ : F.Pt) = c then 1 else 0

/-- **The part at a place with the labels read as points**: `Θ_c = Σ_{a,b} R_{[a at 𝔩][b at 𝔯]} ⊗ l(e_{(a,b)})`. -/
theorem bundleTheta_eq_ptInd (l r : Fin N) (hl : sort l = false) (hr : sort r = true)
    (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L) :
    bundleTheta sort l r hl hr B = ∑ a : F.X false, ∑ b : F.X true,
      listRight F sort (F.frameProd sort (ptInd sort l ⟨false, a⟩) (ptInd sort r ⟨true, b⟩)) ⊗ₖ
        B.l (bundlePoint a b) := by
  unfold bundleTheta
  refine Fintype.sum_equiv (Equiv.cast (congrArg F.X hl)) _ _ fun a => ?_
  refine Fintype.sum_equiv (Equiv.cast (congrArg F.X hr)) _ _ fun b => ?_
  simp only [Equiv.cast_apply]
  rw [place, listGamma, listGamma, slotPoint_eq_slotInd sort l false hl, slotPoint_eq_slotInd sort r true hr]

end Points

/-! ### The adjoint raw merges on products -/

section Merges

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (e : J ≃ Fin (Fintype.card J))

/-- **The adjoint raw merges are multiplicative on vectors.** -/
theorem rawAdjoinedMerge_adjoint_mulVec_frameProd (c : J → PositionPair F O)
    (v w : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ) :
    (rawAdjoinedMerge F O J e c)ᴴ *ᵥ F.frameProd _ v w =
      F.frameProd O.sort ((rawAdjoinedMerge F O J e c)ᴴ *ᵥ v) ((rawAdjoinedMerge F O J e c)ᴴ *ᵥ w) := by
  rw [F.frameProd_eq_mulVec, F.frameProd_eq_mulVec, Matrix.mulVec_mulVec, rawAdjoinedMerge_adjoint_mul_frameMul,
    ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]

end Merges

/-! ### The compression of the part at an old place -/

section Compress

variable {F : CodeFamily Bool} (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (e : J ≃ Fin (Fintype.card J)) {L : Type} [Fintype L] [DecidableEq L]
  (B : BimoduleWire (F.frameMul bundleSort) (F.frameUnit bundleSort) L)

/-- An old slot of the frame with the pairs `J`. -/
abbrev oldSlot (l : Fin (O.n + 2)) : Fin (O.n + 2 * Fintype.card J + 2) := ⟨l.val, by omega⟩

theorem adjoinedSort_oldSlot (l : Fin (O.n + 2)) : adjoinedSort F O (Fintype.card J) (oldSlot O J l) = O.sort l := by
  rw [adjoinedSort_apply, dif_pos l.isLt]

/-- **`ι′ᴴ R_{p_c} ι′ = Σ_m m (R_{b,𝔯} R_{a,𝔩}) mᴴ`** for the place `c` of the old slots `𝔩, 𝔯` at the labels `a, b`. -/
theorem adjoinedIota_listRight_place (l r : Fin (O.n + 2)) (a : F.X false) (b : F.X true) :
    (adjoinedIota F O J e)ᴴ * listRight F (adjoinedSort F O (Fintype.card J))
        (F.frameProd _ (ptInd _ (oldSlot O J l) ⟨false, a⟩) (ptInd _ (oldSlot O J r) ⟨true, b⟩)) *
        adjoinedIota F O J e =
      ∑ c, mergeCoord F O J e c * (O.res.slotRight ⟨true, b⟩ r * O.res.slotRight ⟨false, a⟩ l) *
        (mergeCoord F O J e c)ᴴ := by
  rw [listRight, adjoinedIota_rightMulM_merges F O J e _
    (F.frameProd O.sort (slotInd (sort := O.sort) l ⟨false, a⟩) (slotInd (sort := O.sort) r ⟨true, b⟩))]
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 2
    change O.res.ιᴴ * listRight F O.sort (F.frameProd O.sort _ _) * O.res.ι = _
    rw [listRight_mul]
    simp only [Matrix.mul_assoc]
    rw [← ι_mul_slotRight O.res ⟨false, a⟩ l]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc O.res.ιᴴ, ← ι_mul_slotRight O.res ⟨true, b⟩ r, ← Matrix.mul_assoc, O.res.iso,
      Matrix.one_mul]
  · intro c
    rw [rawAdjoinedMerge_adjoint_mulVec_frameProd]
    exact congrArg₂ _ (rawAdjoinedMerge_adjoint_mulVec_point F O J e c l.val l.isLt ⟨false, a⟩)
      (rawAdjoinedMerge_adjoint_mulVec_point F O J e c r.val r.isLt ⟨true, b⟩)

/-- **The part of `A ⊗ X̲` at an old place, read on the old regular range, is the sum over the merges of the copies of
the part of `𝒩 ⊗ X̲` at that place for the numberings of `O`**: `(ι′ᴴ ⊗ 1) Θ_c (ι′ ⊗ 1) = mergedMap m (Θ^{num}_c)`. -/
theorem theta_adjoined_compress (l r : Fin (O.n + 2))
    (hl : adjoinedSort F O (Fintype.card J) (oldSlot O J l) = false)
    (hr : adjoinedSort F O (Fintype.card J) (oldSlot O J r) = true) :
    ((adjoinedIota F O J e)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) *
        bundleTheta (adjoinedSort F O (Fintype.card J)) (oldSlot O J l) (oldSlot O J r) hl hr B *
        (adjoinedIota F O J e ⊗ₖ (1 : Matrix L L ℂ)) =
      mergedMap (mergeCoord F O J e) (numTheta O.res B l r) := by
  rw [bundleTheta_eq_ptInd, numTheta, mergedMap_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mergedMap_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mergedMap_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    adjoinedIota_listRight_place]

/-- **For the numberings of `O` the copies of the parts at the places add up to `1`.** -/
theorem theta_adjoined_sum :
    ∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
      mergedMap (mergeCoord F O J e) (numTheta O.res B l r) = 1 := by
  simp only [← mergedMap_sum]
  rw [numTheta_sum O.res B (F.card_pt_of_full O.sort O.full), Codes.mergedMap]
  have h : ∀ c, (mergeCoord F O J e c ⊗ₖ (1 : Matrix L L ℂ)) * 1 * (mergeCoord F O J e c ⊗ₖ (1 : Matrix L L ℂ))ᴴ =
      (mergeCoord F O J e c * (mergeCoord F O J e c)ᴴ) ⊗ₖ (1 : Matrix L L ℂ) := fun c => by
    rw [Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [h]
  rw [← Codes.finsetSum_kron, mergeCoord_sum, Matrix.one_kronecker_one]

/-- **The compressed parts at the old places add up to `1`.** -/
theorem theta_adjoined_compress_sum
    (hl : ∀ l : Fin (O.n + 2), O.sort l = false → adjoinedSort F O (Fintype.card J) (oldSlot O J l) = false)
    (hr : ∀ r : Fin (O.n + 2), O.sort r = true → adjoinedSort F O (Fintype.card J) (oldSlot O J r) = true) :
    ∑ l ∈ Finset.univ.filter (fun l => O.sort l = false), ∑ r ∈ Finset.univ.filter (fun r => O.sort r = true),
      (if h : O.sort l = false ∧ O.sort r = true then
        ((adjoinedIota F O J e)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) *
          bundleTheta (adjoinedSort F O (Fintype.card J)) (oldSlot O J l) (oldSlot O J r) (hl l h.1) (hr r h.2) B *
          (adjoinedIota F O J e ⊗ₖ (1 : Matrix L L ℂ)) else 0) = 1 := by
  rw [← theta_adjoined_sum O J e B]
  refine Finset.sum_congr rfl fun l hl' => Finset.sum_congr rfl fun r hr' => ?_
  have h : O.sort l = false ∧ O.sort r = true := ⟨(Finset.mem_filter.mp hl').2, (Finset.mem_filter.mp hr').2⟩
  rw [dif_pos h, theta_adjoined_compress]

/-- **The part at an old place cut to the old regular range** is the merged copy of the part of the numberings:
`(ι′ι′ᴴ ⊗ 1) Θ_c (ι′ι′ᴴ ⊗ 1) = (ι′ ⊗ 1) mergedMap m (Θ^{num}_c) (ι′ ⊗ 1)ᴴ`. -/
theorem theta_adjoined_range (l r : Fin (O.n + 2))
    (hl : adjoinedSort F O (Fintype.card J) (oldSlot O J l) = false)
    (hr : adjoinedSort F O (Fintype.card J) (oldSlot O J r) = true) :
    ((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix L L ℂ)) *
        bundleTheta (adjoinedSort F O (Fintype.card J)) (oldSlot O J l) (oldSlot O J r) hl hr B *
        ((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix L L ℂ)) =
      (adjoinedIota F O J e ⊗ₖ (1 : Matrix L L ℂ)) * mergedMap (mergeCoord F O J e) (numTheta O.res B l r) *
        (adjoinedIota F O J e ⊗ₖ (1 : Matrix L L ℂ))ᴴ := by
  rw [← theta_adjoined_compress O J e B l r hl hr, conjTranspose_kronecker, conjTranspose_one]
  have e1 : (adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix L L ℂ) =
      (adjoinedIota F O J e ⊗ₖ (1 : Matrix L L ℂ)) * ((adjoinedIota F O J e)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [e1]
  simp only [Matrix.mul_assoc]

end Compress

/-! ### The passage of the frame with the pairs keeps the old regular range -/

section Passage

variable {F : CodeFamily Bool} (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (e : J ≃ Fin (Fintype.card J)) {Y : Type} [Fintype Y] [DecidableEq Y]

theorem adjoinedIota_range_eq_On :
    adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ =
      adjoinedIotaOn F O (Fintype.card J) * (adjoinedIotaOn F O (Fintype.card J))ᴴ := by
  rw [adjoinedIota_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- **The passage of the frame with the pairs through a carrier keeps the old regular range** (Lemma 15.17,
`fusedCable_adjoinedRange` read on the sectors): `P_A (ι′ι′ᴴ ⊗ 1) = (1 ⊗ ι′ι′ᴴ) P_A`. -/
theorem framePassage_adjoinedRange (P : F.Carrier Y) :
    F.framePassage P (adjoinedSort F O (Fintype.card J)) *
        ((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ)) *
        F.framePassage P (adjoinedSort F O (Fintype.card J)) := by
  have h := F.framePassage_restrict P (n := O.n + 2 * Fintype.card J) (adjoinedSort F O (Fintype.card J))
    (fusedAdjoinedIota F O (Fintype.card J) * (fusedAdjoinedIota F O (Fintype.card J))ᴴ)
    (fusedCable_adjoinedRange F O P (Fintype.card J))
  have e1 : (F.sectorMat (adjoinedSort F O (Fintype.card J)))ᴴ *
      (fusedAdjoinedIota F O (Fintype.card J) * (fusedAdjoinedIota F O (Fintype.card J))ᴴ) *
      F.sectorMat (adjoinedSort F O (Fintype.card J)) =
      adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ := by
    rw [adjoinedIota_range_eq_On, fusedAdjoinedIota, Matrix.conjTranspose_mul]
    simp only [← Matrix.mul_assoc]
    rw [F.sectorMat_iso, Matrix.one_mul, Matrix.mul_assoc _ _ (F.sectorMat _), F.sectorMat_iso, Matrix.mul_one]
  rw [e1] at h
  exact h

/-- **The parts at the old places, summed and read on the old regular range, disappear from the passage**: if the
compressed parts add up to `1` and the passage keeps the old regular range, then
`(ι′ᴴ ⊗ 1) (Σ_c Θ_c) τ^* (1 ⊗ ι′) = (ι′ᴴ ⊗ 1) τ^* (1 ⊗ ι′)`. -/
theorem sum_theta_passage_compress {A K : Type} [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K]
    (ι : Matrix A K ℂ) (τ : Matrix (Y × A) (A × Y) ℂ) (Θ : Matrix (A × Y) (A × Y) ℂ)
    (hsum : (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = 1)
    (hτ : τ * ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * τ) (hι : ιᴴ * ι = 1) :
    (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * τᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) =
      (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * τᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) := by
  have hP : (ι * ιᴴ)ᴴ = ι * ιᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hτ' : τᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) = ((ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * τᴴ := by
    have h := congrArg Matrix.conjTranspose hτ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP] at h
    exact h.symm
  have hι1 : (1 : Matrix Y Y ℂ) ⊗ₖ ι = ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hsplit : (ι * ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) = (ι ⊗ₖ (1 : Matrix Y Y ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  calc (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * τᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)
      = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * (τᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (ι * ιᴴ))) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ ι) := by
        conv_lhs => rw [hι1]
        simp only [Matrix.mul_assoc]
    _ = ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ * (ι ⊗ₖ (1 : Matrix Y Y ℂ))) * (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * τᴴ *
          ((1 : Matrix Y Y ℂ) ⊗ₖ ι) := by
        rw [hτ', hsplit]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hsum, Matrix.one_mul]

end Passage

/-! ### The presentation lies in the old regular range -/

namespace FrameChainRange

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrameChain

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : Codes.FrobCodeFamily τ)
  (M : Codes.FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → SymPlGH.Decision.Spaces.Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The presentation of the frame word through the coordinates of a resolution lies in the old regular range**
(Lemma 15.17): `(ι′ι′ᴴ ⊗ 1) i_R J_w = i_R J_w`. -/
theorem present_oldReg_fix {k' : ℕ} (R'' : C.FrameResolution k') :
    ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum * (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
      (adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'') =
    adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R'' := by
  rw [← Matrix.mul_assoc, adjoinedPresent_oldReg, Matrix.mul_assoc, oldRegDiag_mul_Jw]

end FrameChainRange

end SymPlGH.Paper.Section15Steps
