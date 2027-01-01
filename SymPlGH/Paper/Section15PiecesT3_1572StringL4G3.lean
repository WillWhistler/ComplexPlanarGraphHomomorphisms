module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Frame
public import SymPlGH.Paper.Section15PiecesT2_1572T2cPass
public import SymPlGH.Paper.Section15StepsBundlesUnitPass
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws
public import SymPlGH.Paper.Section15Lemma1572BundlePairActions
public import SymPlGH.Paper.Section15BundlesHostStrings

/-!
# Lemma 15.76 (T3): the lift beside a string of legs commutes with the two actions of the adjoined frame

The paragraph *The projection rule with the larger numbering* of Lemma 15.67 (Lemma 15.72(iii)), beside a string of
legs `T`: for a map `G` of the full lists beside `T` such that `G` and `Gᴴ` commute with the left multiplications
`L_x ⊗ 1` and with the right actions through `T` as a carrier of the joint family, and `G` commutes with `ι ιᴴ ⊗ 1`,
the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ`, read on `A ⊗ T_A T`, commutes with the two actions of the list algebra of the adjoined
frame `A`.

* `frameActsSetY V`: the left multiplications beside `Y`, the right actions through a carrier `V` of `Y` and the
  regular projection beside `Y`; an idempotent commuting with them is a full-power representative
  (`fullPowerRep_of_frameActsY`), and the set is carried along new coordinates of the carrier
  (`frameActsY_reindex`);
* `adjoinedLift_comm_leftMulM_acts`, `adjoinedLift_comm_rightThrough_acts`: **the lift of a map commuting with these
  operators, with its adjoint, commutes with the left multiplications and with the right actions through a word**
  (Lemma 13.28: the maps need not be idempotents);
* `jointLegWord_relPassYOld`, `jointLegWord_relPassY`: the string `T`, read on the coordinates of its word, passes the
  old codes as the word does, and the relative units of the bundles pass it as the pairs do (Lemma 15.58(vi), by
  `(L2)`);
* `framePassage_adjoinedLegs_append`: the passage of the lists through `T_A T` is the passage through the cell word of
  the new points and the word of `T`;
* `stringPresentActs_holds`: **the target `StringPresentActs` holds for every string of legs `T`**.

Paper: Lemma 15.76 (T3); Lemma 15.67 (the projection rule with the larger numbering); Lemmas 15.58, 15.72(iii),
13.28.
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

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The operators beside a carrier -/

section ActsY

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) {k' : ℕ} (R'' : C.FrameResolution k')
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **The operators that a full-power representative beside a carrier commutes with**: the left multiplications of
the full product beside `Y`, the right multiplications through the carrier `V` of `Y`, and the regular projection
beside `Y`. -/
def frameActsSetY (V : (F.toFrob.sum G M).Carrier Y) : Set (Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :=
  {s | (∃ x, s = leftMulM C.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ)) ∨
    (∃ z, s = (C.framePass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul z) * C.framePass V) ∨
    s = (R''.ι * R''.ιᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)}

/-- **An idempotent commuting with `frameActsSetY V` is a full-power representative** of its restriction. -/
theorem fullPowerRep_of_frameActsY (V : (F.toFrob.sum G M).Carrier Y) {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}
    (hG : Gm * Gm = Gm) (hc : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gm) :
    Record.FullPowerRep C.fullMul (C.framePass V) R''.ι
      ((R''.ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm * (R''.ι ⊗ₖ (1 : Matrix Y Y ℂ))) Gm :=
  ⟨hG, fun x => hc _ (Or.inl ⟨x, rfl⟩), fun z => hc _ (Or.inr (Or.inl ⟨z, rfl⟩)), hc _ (Or.inr (Or.inr rfl)), rfl⟩

/-- A passage read on new coordinates of the carried wire conjugates alike. -/
theorem reindexCarrierPassage_conj {H : Type} [Fintype H] [DecidableEq H] (e : Y' ≃ Y)
    (c : Matrix (Y × H) (H × Y) ℂ) (X : Matrix H H ℂ) :
    (reindexCarrierPassage e c)ᴴ * ((1 : Matrix Y' Y' ℂ) ⊗ₖ X) * reindexCarrierPassage e c =
      (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ X) * c).submatrix ((Equiv.refl H).prodCongr e) ((Equiv.refl H).prodCongr e) := by
  simp only [reindexCarrierPassage, conjTranspose_submatrix, one_kronecker_submatrix_equiv X e,
    submatrix_mul_equiv]

/-- **The operators beside a carrier are carried along new coordinates of the carrier.** -/
theorem frameActsY_reindex (V : (F.toFrob.sum G M).Carrier Y) (e : Y' ≃ Y)
    {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ} (h : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gm) :
    ∀ s ∈ frameActsSetY F G M C R'' (V.ofEquiv e),
      Commute s (Gm.submatrix ((Equiv.refl _).prodCongr e) ((Equiv.refl _).prodCongr e)) := by
  rintro s (⟨x, rfl⟩ | ⟨z, rfl⟩ | rfl)
  · have hx := h _ (Or.inl ⟨x, rfl⟩)
    show _ * _ = _ * _
    rw [kronecker_one_submatrix_equiv (leftMulM C.fullMul x) e, submatrix_mul_equiv, submatrix_mul_equiv]
    rw [hx.eq]
  · have hz := h _ (Or.inr (Or.inl ⟨z, rfl⟩))
    show _ * _ = _ * _
    rw [C.framePass_ofEquiv e V, reindexCarrierPassage_conj, submatrix_mul_equiv, submatrix_mul_equiv]
    rw [hz.eq]
  · have hp := h _ (Or.inr (Or.inr rfl))
    show _ * _ = _ * _
    rw [kronecker_one_submatrix_equiv (R''.ι * R''.ιᴴ) e, submatrix_mul_equiv, submatrix_mul_equiv]
    rw [hp.eq]

end ActsY

/-! ### The lift of a map commuting with the operators beside a carrier -/

section LiftActs

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The lift of a map commuting, with its adjoint, with the operators beside a carrier commutes with every left
multiplication of the adjoined frame**, when the relative units relate the pairs at every new code. -/
theorem adjoinedLift_comm_leftMulM_acts {Y : Type} [Fintype Y] [DecidableEq Y] (V : (F.toFrob.sum G M).Carrier Y)
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}
    (hF : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gm) (hF' : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gmᴴ)
    (hRL : RelLeftOn F G emb lw eI rel fun _ => True) (hRC : RelCross F G Pcar emb lw eI rel)
    (hRM : RelMix F G M rel) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * adjoinedLift F G M C O Pcar emb lw eI Gm =
      adjoinedLift F G M C O Pcar emb lw eI Gm *
        ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  refine of_idem_commutant (𝒮 := frameActsSetY F G M C R'' V)
    (fun Gm => ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (adjoinedTailConst F O (Nat.add_zero _).symm v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * adjoinedLift F G M C O Pcar emb lw eI Gm =
      adjoinedLift F G M C O Pcar emb lw eI Gm *
        ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (adjoinedTailConst F O (Nat.add_zero _).symm v) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)))
    ?_ ?_ ?_ ?_ hF hF'
  · simp only [adjoinedLift_zero, Matrix.mul_zero, Matrix.zero_mul]
  · intro a b ha hb
    simp only [adjoinedLift_add, Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro c a ha
    simp only [adjoinedLift_smul, Matrix.mul_smul, Matrix.smul_mul, ha]
  · intro Gi hG hc
    exact adjoinedLift_comm_adjoinedTailConst F G M C O Pcar emb lw eI rel R'' hemb
      (fullPowerRep_of_frameActsY F G M C R'' V hG hc) hRL hRC hRM (Nat.add_zero _).symm (fun _ _ => trivial) v

/-- **The lift of a map commuting, with its adjoint, with the operators beside a carrier `V` of a word `Wl` commutes
with every right action of the adjoined frame through the cell word and `Wl`**, when `V` passes the old codes as the
word does and the relative units relate the pairs passing `V` to the pairs passing the word. -/
theorem adjoinedLift_comm_rightThrough_acts (Wl : Word L) (V : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl Wl))
    (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hm : RelMixOpened F G M Pcar emb lw eI)
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel fun _ => True)
    (hYo : RelPassYOld F G M Pcar Wl V) (hY : RelPassY F G M Pcar rel Wl V)
    {Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ}
    (hF : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gm) (hF' : ∀ s ∈ frameActsSetY F G M C R'' V, Commute s Gmᴴ)
    (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        rightThrough F G M C O Pcar lw Wl y =
      rightThrough F G M C O Pcar lw Wl y *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
  obtain ⟨v, rfl⟩ := exists_adjoinedTailConst_zero F O _ y
  refine of_idem_commutant (𝒮 := frameActsSetY F G M C R'' V)
    (fun Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ =>
      (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm * rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O (Nat.add_zero _).symm v) =
        rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O (Nat.add_zero _).symm v) *
          (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm)
    ?_ ?_ ?_ ?_ hF hF'
  · simp only [adjoinedLift_zero, submatrix_zero, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]
  · intro a b ha hb
    simp only [adjoinedLift_add, submatrix_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro c a ha
    simp only [adjoinedLift_smul, submatrix_smul, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, ha]
  · intro Gi hG hc
    exact adjoinedLift_comm_rightThrough_bundle F G M C O Pcar lw Wl emb eI Gi rel hemb hm hPR
      (R'' := R'') (fullPowerRep_of_frameActsY F G M C R'' V hG hc) hYo hY (Nat.add_zero _).symm
      (fun _ _ => trivial) (CodeFamily.Carrier.unitC F) (pairsZeroEquiv F) (unitC_pass_pairs_zero F) v

/-- **The lift of a map read on new coordinates of the wire is the lift read on them.** -/
theorem adjoinedLift_reindex {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (e : Y' ≃ Y)
    (Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ) :
    adjoinedLift F G M C O Pcar emb lw eI (Gm.submatrix ((Equiv.refl _).prodCongr e) ((Equiv.refl _).prodCongr e)) =
      (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix ((Equiv.refl _).prodCongr e)
        ((Equiv.refl _).prodCongr e) := by
  unfold adjoinedLift
  rw [kronecker_one_submatrix_equiv (presentFrame F G M C O Pcar emb lw eI) e, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]

end LiftActs

/-! ### A string of legs read on the coordinates of its word -/

section Bundles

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

include lxfer in
/-- **The relative unit of a bundle passes every string of legs as the pair does** (Lemma 15.58(vi), by `(L2)`):
`R̲_{X,T} (a ⊗ 1) = (1 ⊗ a) c_T`, `a = f̲ u_∅` and `c_T` the passage of the pair through `T`. -/
theorem bundleUnitMap_strPass (t : ι) (T : List Bool) :
    bundlePassB M xfer roots conj keep positive d (W t).B T *
        (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc)) *
        (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort := by
  have h1 := bundlePassB_natural_F0_smul M xfer roots conj keep positive d lxfer hpc
    (unitBundle M xfer roots conj keep positive d hpc) (W t).B (W t).hu (W t).fl (W t).hfl T
  have h2 := bundlePass_liftedVector M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc)
    (unitBundleLift M xfer roots conj keep positive d hpc)
    (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec T
  have e1 : ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ
      (1 : Matrix (strType q T) (strType q T) ℂ) =
      ((W t).fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) *
        (unitBundleLift M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have e2 : (1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
      ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ (W t).fl) *
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ unitBundleLift M xfer roots conj keep positive d hpc) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [e1, e2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_assoc]

/-- **A string of legs as a carrier of the joint family, read on the coordinates of its word.** -/
abbrev jointLegWordCarrier (T : List Bool) :
    (jointFamily lxfer W).Carrier (Fine.wordTy (fun _ : Bool => Fin q) (legWord T)) :=
  (jointLegCarrier lxfer W T).ofEquiv (legWordEquiv q T)

/-- **The string passes the old codes as its word does.** -/
theorem jointLegWord_relPassYOld (T : List Bool) :
    RelPassYOld (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleLetterCarrier M) (legWord T)
      (jointLegWordCarrier M xfer roots conj keep positive d lxfer W T) := by
  intro s
  rw [wordCar_legWord]
  rfl

/-- **The relative units of the bundles pass the string as the pairs pass its word** (Lemma 15.58(vi)). -/
theorem jointLegWord_relPassY (T : List Bool) :
    RelPassY (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleLetterCarrier M)
      (bundleRel M xfer roots conj keep positive d lxfer W) (legWord T)
      (jointLegWordCarrier M xfer roots conj keep positive d lxfer W T) := by
  intro t
  have hK := bundleUnitMap_strPass M xfer roots conj keep positive d lxfer W t T
  have hT : (jointLegWordCarrier M xfer roots conj keep positive d lxfer W T).pass (Sum.inr t) =
      (bundlePassB M xfer roots conj keep positive d (W t).B T).submatrix
        ((legWordEquiv q T).prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr (legWordEquiv q T)) := rfl
  have hS : slotPairPass (Fine.wordCar (bundleLetterCarrier M) (legWord T)) =
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T) bundleSort).submatrix
        ((legWordEquiv q T).prodCongr (pairTupEquiv' (shoreFamily M)).symm)
        ((pairTupEquiv' (shoreFamily M)).symm.prodCongr (legWordEquiv q T)) := by
    rw [slotPairPass_eq_framePassage, wordCar_legWord, framePassage_ofEquiv, submatrix_submatrix]
    rfl
  have hr1 : bundleRel M xfer roots conj keep positive d lxfer W t ⊗ₖ
      (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (legWord T)) (Fine.wordTy (fun _ : Bool => Fin q) (legWord T)) ℂ) =
      (((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix ((Equiv.refl _).prodCongr (legWordEquiv q T))
        ((pairTupEquiv' (shoreFamily M)).symm.prodCongr (legWordEquiv q T)) := by
    ext ⟨h, y⟩ ⟨p, y'⟩
    simp [bundleRel, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hr2 : (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (legWord T))
        (Fine.wordTy (fun _ : Bool => Fin q) (legWord T)) ℂ) ⊗ₖ bundleRel M xfer roots conj keep positive d lxfer W t =
      ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ
          ((W t).fl * unitBundleLift M xfer roots conj keep positive d hpc)).submatrix
        ((legWordEquiv q T).prodCongr (Equiv.refl _))
        ((legWordEquiv q T).prodCongr (pairTupEquiv' (shoreFamily M)).symm) := by
    ext ⟨y, h⟩ ⟨y', p⟩
    simp [bundleRel, Matrix.kroneckerMap_apply, Matrix.one_apply]
  unfold MatrixPassNatural
  rw [hT, hS, hr1, hr2, submatrix_mul_equiv, submatrix_mul_equiv, hK]

end Bundles

/-! ### The two actions of the adjoined frame beside a string of legs -/

section Final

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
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

/-- **The coordinates of `T_A T` split as those of the cell word of the new points and of the word of `T`.** -/
abbrev adjoinedLegsWordEquiv (T : List Bool) :
    strType q (TA ++ T) ≃ Fine.wordTy (fun _ : Bool => Fin q) (CW) × Fine.wordTy (fun _ : Bool => Fin q) (legWord T) :=
  (strAppendEquiv (q := q) (TA) T).trans
    ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer Wc Cs).symm.prodCongr (legWordEquiv q T).symm)

/-- **The passage of the lists through `T_A T` is the passage through the cell word of the new points and the word of
`T`.** -/
theorem framePassage_adjoinedLegs_append (T : List Bool) :
    (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (TA ++ T)) (sA) =
      (cellPassY (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M)
        (bundleCellWord M xfer roots conj keep positive d Wc) (legWord T)).submatrix
        (Prod.map (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T) id)
        (Prod.map id (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T)) := by
  ext ⟨x, A⟩ ⟨C', x'⟩
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (strAppendEquiv (q := q) (TA) T).symm.surjective x
  obtain ⟨⟨x₁', x₂'⟩, rfl⟩ := (strAppendEquiv (q := q) (TA) T).symm.surjective x'
  rw [framePassage_strCarrier_append (shoreKindCharts M) (sA) (TA) T x₁ x₁' x₂ x₂' A C']
  simp only [Matrix.submatrix_apply, Prod.map, id, cellPassY, adjoinedLegsWordEquiv, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  rw [framePassage_tensor_apply]
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 1
  · have h := framePassage_wordLegs (shoreKindCharts M) (sA) (CW)
      ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer Wc Cs).symm x₁)
      ((adjoinedLegsEquiv M xfer roots conj keep positive d lxfer Wc Cs).symm x₁') H C'
    simp only [Equiv.apply_symm_apply] at h
    exact h
  · rw [wordCar_legWord, framePassage_ofEquiv]
    simp [Matrix.submatrix_apply]

/-- **The right action of the adjoined frame on `A ⊗ T_A T` is the right action through the cell word of the new
points and the word of `T`.** -/
theorem adjRight_adjoinedLegs_append (T : List Bool) (η : (shoreFamily M).Tup (sA) → ℂ) :
    adjRight (shoreFamily M) (sA) ((shoreKindCharts M).strCarrier (TA ++ T)) η =
      (rightThrough (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M)
        (bundleCellWord M xfer roots conj keep positive d Wc) (legWord T) η).submatrix
        ((Equiv.refl _).prodCongr (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T))
        ((Equiv.refl _).prodCongr (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T)) := by
  rw [adjRight_eq_conj, framePassage_adjoinedLegs_append, passage_conj_reindex]
  rfl

/-- **The left action of the adjoined frame on `A ⊗ T_A T` is the left multiplication beside the cell word and `T`.** -/
theorem adjLeft_adjoinedLegs_append (T : List Bool) (η : (shoreFamily M).Tup (sA) → ℂ) :
    adjLeft (Y := strType q (TA ++ T)) (shoreFamily M) (sA) η =
      ((leftMulM ((shoreFamily M).frameMul (sA)) η ⊗ₖ
          (1 : Matrix (Fine.wordTy (fun _ : Bool => Fin q) (CW)) (Fine.wordTy (fun _ : Bool => Fin q) (CW)) ℂ)) ⊗ₖ
          (1 : Matrix (strType q T) (strType q T) ℂ)).submatrix
        (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T)
        (frameStrEquiv M xfer roots conj keep positive d lxfer hpc O T) := by
  ext ⟨a, x⟩ ⟨b, x'⟩
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (strAppendEquiv (q := q) (TA) T).symm.surjective x
  obtain ⟨⟨x₁', x₂'⟩, rfl⟩ := (strAppendEquiv (q := q) (TA) T).symm.surjective x'
  simp [frameStrEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

/-- **The lift beside `T`, read on `A ⊗ T_A T`, is the lift beside the word of `T`, reassociated.** -/
theorem stringPresentLift_eq_word (T : List Bool)
    (Gm : Matrix (Cs.frameCode.H × strType q T) (Cs.frameCode.H × strType q T) ℂ) :
    stringPresentLift M xfer roots conj keep positive d lxfer hpc O T Gm =
      ((adjoinedLift (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O (bundleLetterCarrier M)
          (bundleEmb M xfer roots conj keep positive d lxfer Wc) (bundleCellWord M xfer roots conj keep positive d Wc)
          (bundleCellEquiv M xfer roots conj keep positive d Wc)
          (Gm.submatrix ((Equiv.refl _).prodCongr (legWordEquiv q T)) ((Equiv.refl _).prodCongr (legWordEquiv q T)))).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).submatrix
        ((Equiv.refl _).prodCongr (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T))
        ((Equiv.refl _).prodCongr (adjoinedLegsWordEquiv M xfer roots conj keep positive d lxfer hpc T)) := by
  rw [adjoinedLift_reindex, stringPresentLift]
  simp only [submatrix_submatrix]
  congr 1 <;> funext ⟨a, x⟩ <;> simp [frameStrEquiv, adjoinedLegsWordEquiv]

/-- **(G3) The lift of a map beside `T` that commutes with the two actions of the full lists and with the regular
projection commutes with the two actions of the adjoined frame** (Lemma 15.72(iii); Lemma 15.67, the projection rule
with the larger numbering), for every string of legs `T`. -/
theorem stringPresentActs_holds (T : List Bool) :
    StringPresentActs M xfer roots conj keep positive d lxfer hpc R O T := by
  intro Gm hlG hrG hpG hlG' hrG' η
  have hP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ))ᴴ =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
  have hS : ∀ s ∈ frameActsSetY (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
      (jointLegCarrier lxfer Wc T), Commute s Gm := by
    rintro s (⟨x, rfl⟩ | ⟨z, rfl⟩ | rfl)
    · exact hlG x
    · exact hrG z
    · exact hpG.symm
  have hS' : ∀ s ∈ frameActsSetY (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
      (jointLegCarrier lxfer Wc T), Commute s Gmᴴ := by
    rintro s (⟨x, rfl⟩ | ⟨z, rfl⟩ | rfl)
    · exact hlG' x
    · exact hrG' z
    · have h := congrArg Matrix.conjTranspose hpG
      rw [conjTranspose_mul, conjTranspose_mul, hP] at h
      exact h
  have hW := frameActsY_reindex (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
    (jointLegCarrier lxfer Wc T) (legWordEquiv q T) hS
  have hW' : ∀ s ∈ frameActsSetY (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
      (jointLegWordCarrier M xfer roots conj keep positive d lxfer Wc T),
      Commute s (Gm.submatrix ((Equiv.refl _).prodCongr (legWordEquiv q T))
        ((Equiv.refl _).prodCongr (legWordEquiv q T)))ᴴ := by
    rw [conjTranspose_submatrix]
    exact frameActsY_reindex (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs R
      (jointLegCarrier lxfer Wc T) (legWordEquiv q T) hS'
  constructor
  · have hL := adjoinedLift_comm_leftMulM_acts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O
      (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc)
      (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc)
      (bundleRel M xfer roots conj keep positive d lxfer Wc) R (jointLegCarrier lxfer Wc T)
      (bundleEmb_iso M xfer roots conj keep positive d lxfer Wc) hS hS'
      (bundleRel_relLeftOn M xfer roots conj keep positive d lxfer Wc _)
      (bundleRel_relCross M xfer roots conj keep positive d lxfer Wc)
      (bundleRel_relMix M xfer roots conj keep positive d lxfer Wc) η
    rw [adjLeft_adjoinedLegs_append, stringPresentLift, submatrix_mul_equiv, submatrix_mul_equiv, hL]
  · have hRt := adjoinedLift_comm_rightThrough_acts (shoreFamily M) (bundleFamily lxfer Wc) (bundleMixed lxfer Wc) Cs O
      (bundleLetterCarrier M) (bundleEmb M xfer roots conj keep positive d lxfer Wc)
      (bundleCellWord M xfer roots conj keep positive d Wc) (bundleCellEquiv M xfer roots conj keep positive d Wc)
      (bundleRel M xfer roots conj keep positive d lxfer Wc) R (legWord T)
      (jointLegWordCarrier M xfer roots conj keep positive d lxfer Wc T)
      (bundleEmb_iso M xfer roots conj keep positive d lxfer Wc)
      (bundleRel_relMixOpened M xfer roots conj keep positive d lxfer Wc)
      (bundleRel_pairRightCarriedOn M xfer roots conj keep positive d lxfer Wc Cs O _)
      (jointLegWord_relPassYOld M xfer roots conj keep positive d lxfer Wc T)
      (jointLegWord_relPassY M xfer roots conj keep positive d lxfer Wc T) hW hW' η
    rw [adjRight_adjoinedLegs_append, stringPresentLift_eq_word, submatrix_mul_equiv, submatrix_mul_equiv, hRt]

end Final

end SymPlGH.Paper.Section15Steps
