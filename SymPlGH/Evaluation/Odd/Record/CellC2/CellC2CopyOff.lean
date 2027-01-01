module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassageE
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The old cable kills the complement of the lift

The premise `hOff` of the presentation identity at a copy (Section 15): the
old cable at the copy vanishes off the range of the lift, derived from a projection absorbed by the cable and carried
by the old frame passage after the copy. The file also gives the transport rules for identities of tensor products on
the coordinates of pairs of base words, and the matrices of the cut on the columns of the codes (`cellCodesIncl`,
`cellPresentProj`, `cellCutCols`) from which the merge condition on the range of the lift follows.
-/

@[expose] public section



noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY

section OffAlgebra

variable {P K Xc T W : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] [Fintype Xc] [DecidableEq Xc]
  [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]

/-- A matrix absorbing a factorized projection `Lt R` absorbs its idempotent right factor `R`. -/
theorem mul_absorb_of_factor {A B : Type} [Fintype B] (Cp : Matrix A B ℂ) (Tid Lt R : Matrix B B ℂ)
    (hC : Cp * Tid = Cp) (hT : Tid = Lt * R) (hR : R * R = R) : Cp * R = Cp := by
  have h1 : Cp * Lt * R = Cp := by rw [Matrix.mul_assoc, ← hT, hC]
  calc Cp * R = Cp * Lt * R * R := by rw [h1]
    _ = Cp * Lt * R := by rw [Matrix.mul_assoc _ R R, hR]
    _ = Cp := h1

/-- **The presented passage on the range of `Ê` from a cut on the columns of `Λ`**: if `i_R = Λ P₀` carries `Ê` to
`P_R` (C3 at `i_R`) and `(1 ⊗ mh) Pr` is `Zm (mh ⊗ 1)` on the columns of `P_R (Λ ⊗ 1)`, then `(1 ⊗ mh) Pr` is `Zm`
on the columns of `(i_R ⊗ 1) Ê`. -/
theorem presentE_of_cut {A B Kc Kp : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype Kc]
    [Fintype Kp] (Pr : Matrix (Xc × B) (B × Xc) ℂ) (mh : Matrix A B ℂ) (iR : Matrix B Kc ℂ) (Λ : Matrix B Kp ℂ)
    (P0 : Matrix Kp Kc ℂ) (Zm : Matrix (Xc × A) (A × Xc) ℂ) (Eh : Matrix (Kc × Xc) (Kc × Xc) ℂ)
    (PR : Matrix (B × Xc) (B × Xc) ℂ) (he : iR = Λ * P0)
    (hC3 : (iR ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh = PR * (iR ⊗ₖ (1 : Matrix Xc Xc ℂ)))
    (h : ((1 : Matrix Xc Xc ℂ) ⊗ₖ mh) * Pr * (PR * (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      Zm * ((mh ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (PR * (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ))))) :
    ((1 : Matrix Xc Xc ℂ) ⊗ₖ mh) * Pr * ((iR ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) =
      Zm * (((mh * iR) ⊗ₖ (1 : Matrix Xc Xc ℂ)) * Eh) := by
  have k2 : (mh * iR) ⊗ₖ (1 : Matrix Xc Xc ℂ) = (mh ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (iR ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [k2, Matrix.mul_assoc (mh ⊗ₖ (1 : Matrix Xc Xc ℂ)), hC3]
  subst he
  have k1 : (Λ * P0) ⊗ₖ (1 : Matrix Xc Xc ℂ) = (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (P0 ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [k1]
  calc ((1 : Matrix Xc Xc ℂ) ⊗ₖ mh) * Pr * (PR * ((Λ ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (P0 ⊗ₖ (1 : Matrix Xc Xc ℂ))))
      = ((1 : Matrix Xc Xc ℂ) ⊗ₖ mh) * Pr * (PR * (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ))) * (P0 ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = Zm * ((mh ⊗ₖ (1 : Matrix Xc Xc ℂ)) * (PR * (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ)))) *
        (P0 ⊗ₖ (1 : Matrix Xc Xc ℂ)) := by rw [h]
    _ = _ := by simp only [Matrix.mul_assoc]

end OffAlgebra

section Strand

variable {Wt Xc : Type} [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- The coordinates of the pair of base words of `L` and `U`, read through `lB` and `eU`. -/
abbrev copyPairRows (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    Fin Y.O.k × (Xc × Wt) ≃ Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y L) × Fine.wordTy (YB) (copyBase Y U)) :=
  (Equiv.refl (Fin Y.O.k)).prodCongr (lB.symm.prodCongr eU.symm)

/-- The coordinates `copyRowsAt` are those of the pair of base words followed by those of the tensor product. -/
theorem copyRowsAt_eq (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    copyRowsAt Y L U lB eU = (copyPairRows Y L U lB eU).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y L U).symm) :=
  Equiv.ext fun _ => rfl

/-- The transport of a map absorbs the transport of the identity of its source. -/
theorem copyTransport_mul_id {U Wz : Detectors.Alpha.AWords (FObjY)} (p : U ⟶ Wz) :
    copyTransport Y p * copyTransport Y (𝟙 U) = copyTransport Y p := by
  have a := copyTransport_comp Y (𝟙 U) p
  have b := copyTransport_congr_hom Y (f := 𝟙 U ≫ p) (g := p) (Category.id_comp p.hom)
  exact a.symm.trans b

/-- The transport of a map out of `L ⊗ U` absorbs the transport of `1_L ⊗ 1_U`. -/
theorem copyTransport_mul_idTensor (L U : Detectors.Alpha.AWords (FObjY)) {Wz : Detectors.Alpha.AWords (FObjY)}
    (p : L ⊗ U ⟶ Wz) : copyTransport Y p * copyTransport Y (𝟙 L ⊗ₘ 𝟙 U) = copyTransport Y p := by
  have a := MonoidalCategory.id_tensorHom_id L U
  have e1 := copyTransport_congr_hom Y (f := 𝟙 L ⊗ₘ 𝟙 U) (g := 𝟙 (L ⊗ U)) (congrArg InducedCategory.Hom.hom a)
  have e2 := copyTransport_mul_id Y p
  exact (congrArg (fun M => copyTransport Y p * M) e1).trans e2

/-- **The transport of `1_L ⊗ 1_U` on `copyRowsAt`** is the left rule of the transport of `1_U` after the right rule
of the transport of `1_L`, both read on `copyPairRows`. -/
theorem copyTransport_idTensor_rows (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (copyTransport Y (𝟙 L ⊗ₘ 𝟙 U)).submatrix (copyRowsAt Y L U lB eU) (copyRowsAt Y L U lB eU) =
      (Fine.ltensor Y.O.res (PcY) (copyBase Y L) (copyTransport Y (𝟙 U))).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) *
        (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L))).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) := by
  have h1 := copyTransport_realize_tensorHom Y (𝟙 L) (𝟙 U)
  have h4 := congrArg (fun M : Matrix (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y L) × Fine.wordTy (YB) (copyBase Y
      U))) (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y L) × Fine.wordTy (YB) (copyBase Y U))) ℂ => M.submatrix
      (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)) h1
  have h5 := Matrix.submatrix_mul_equiv
    (Fine.ltensor Y.O.res (PcY) (copyBase Y L) (copyTransport Y (𝟙 U)))
    (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L)))
    (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)
  have hA := (congrArg (fun E' : Fin Y.O.k × (Xc × Wt) ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (L ⊗ U)) =>
      (copyTransport Y (𝟙 L ⊗ₘ 𝟙 U)).submatrix E' E') (copyRowsAt_eq Y L U lB eU)).trans
    (submatrix_trans_equiv (copyTransport Y (𝟙 L ⊗ₘ 𝟙 U)) (copyPairRows Y L U lB eU)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y L U).symm))
  exact hA.trans (h4.trans h5.symm)

/-- The right rule of the transport of the identity, read on `copyPairRows`, is idempotent. -/
theorem copyRtensor_id_idem_rows (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L))).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) *
      (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L))).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) =
    (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L))).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) := by
  have h5 := Matrix.submatrix_mul_equiv
    (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L)))
    (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L)))
    (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)
  have e1 := Fine.rtensor_eq_rtensorMat (copyBase Y U) (copyTransport Y (𝟙 L))
  have hid := copyTransport_mul_id Y (𝟙 L)
  have hm := (congrArg₂ (· * ·) e1 e1).trans ((rtensorMat_mul (copyTransport Y (𝟙 L))
    (copyTransport Y (𝟙 L))).symm.trans
    ((congrArg (fun M => rtensorMat M (Fine.wordTy (YB) (copyBase Y U))) hid).trans e1.symm))
  exact h5.trans (congrArg (fun M => M.submatrix (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)) hm)

/-- **The transport of a map out of `L ⊗ U` absorbs the right rule of the transport of `1_L`**, on `copyRowsAt`:
the transported identity of `L ⊗ U` is the left rule of `1_U` after the right rule of `1_L`, and the latter is
idempotent. -/
theorem copyTransport_mul_rtensor_id (L U : Detectors.Alpha.AWords (FObjY)) (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) {Wz : Detectors.Alpha.AWords (FObjY)} (p : L ⊗ U ⟶ Wz)
    {Ir : Type} [Fintype Ir] [DecidableEq Ir] (er : Ir ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y Wz)) :
    (copyTransport Y p).submatrix er (copyRowsAt Y L U lB eU) *
        (Fine.rtensor (copyBase Y U) (copyTransport Y (𝟙 L))).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) =
      (copyTransport Y p).submatrix er (copyRowsAt Y L U lB eU) := by
  have hm := Matrix.submatrix_mul_equiv (copyTransport Y p) (copyTransport Y (𝟙 L ⊗ₘ 𝟙 U)) er
    (copyRowsAt Y L U lB eU) (copyRowsAt Y L U lB eU)
  have hc := copyTransport_mul_idTensor Y L U p
  have hC := hm.trans (congrArg (fun M => M.submatrix er (copyRowsAt Y L U lB eU)) hc)
  have hT := copyTransport_idTensor_rows Y L U lB eU
  have hR := copyRtensor_id_idem_rows Y L U lB eU
  have h := mul_absorb_of_factor _ _ _ _ hC hT hR
  exact h

/-- **The transport of `e ⊗ 1_U` on `copyRowsAt`** is the left rule of the transport of `1_U` after the right rule of
the transport of `e`, both read on `copyPairRows`. -/
theorem copyTransport_cutTensor_rows (L U : Detectors.Alpha.AWords (FObjY)) (e : L ⟶ L)
    (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc) (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (copyTransport Y (e ⊗ₘ 𝟙 U)).submatrix (copyRowsAt Y L U lB eU) (copyRowsAt Y L U lB eU) =
      (Fine.ltensor Y.O.res (PcY) (copyBase Y L) (copyTransport Y (𝟙 U))).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) *
        (Fine.rtensor (copyBase Y U) (copyTransport Y e)).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) := by
  have h1 := copyTransport_realize_tensorHom Y e (𝟙 U)
  have h4 := congrArg (fun M : Matrix (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y L) × Fine.wordTy (YB) (copyBase Y
      U))) (Fin Y.O.k × (Fine.wordTy (YB) (copyBase Y L) × Fine.wordTy (YB) (copyBase Y U))) ℂ => M.submatrix
      (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)) h1
  have h5 := Matrix.submatrix_mul_equiv
    (Fine.ltensor Y.O.res (PcY) (copyBase Y L) (copyTransport Y (𝟙 U)))
    (Fine.rtensor (copyBase Y U) (copyTransport Y e))
    (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)
  have hA := (congrArg (fun E' : Fin Y.O.k × (Xc × Wt) ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (L ⊗ U)) =>
      (copyTransport Y (e ⊗ₘ 𝟙 U)).submatrix E' E') (copyRowsAt_eq Y L U lB eU)).trans
    (submatrix_trans_equiv (copyTransport Y (e ⊗ₘ 𝟙 U)) (copyPairRows Y L U lB eU)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y L U).symm))
  exact hA.trans (h4.trans h5.symm)

/-- The right rule of the transport of an idempotent map, read on `copyPairRows`, is idempotent. -/
theorem copyRtensor_cut_idem_rows (L U : Detectors.Alpha.AWords (FObjY)) (e : L ⟶ L) (he : e ≫ e = e)
    (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc) (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) :
    (Fine.rtensor (copyBase Y U) (copyTransport Y e)).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) *
      (Fine.rtensor (copyBase Y U) (copyTransport Y e)).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) =
    (Fine.rtensor (copyBase Y U) (copyTransport Y e)).submatrix
        (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) := by
  have h5 := Matrix.submatrix_mul_equiv
    (Fine.rtensor (copyBase Y U) (copyTransport Y e))
    (Fine.rtensor (copyBase Y U) (copyTransport Y e))
    (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)
  have e1 := Fine.rtensor_eq_rtensorMat (copyBase Y U) (copyTransport Y e)
  have hid := (copyTransport_comp Y e e).symm
  rw [he] at hid
  have hm := (congrArg₂ (· * ·) e1 e1).trans ((rtensorMat_mul (copyTransport Y e)
    (copyTransport Y e)).symm.trans
    ((congrArg (fun M => rtensorMat M (Fine.wordTy (YB) (copyBase Y U))) hid).trans e1.symm))
  exact h5.trans (congrArg (fun M => M.submatrix (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU)) hm)

/-- **The transport of a map out of `L ⊗ U` absorbing `e ▷ U` absorbs the right rule of the transport of `e`**, on
`copyRowsAt`, for `e` idempotent. -/
theorem copyTransport_mul_rtensor_cut (L U : Detectors.Alpha.AWords (FObjY)) (e : L ⟶ L) (he : e ≫ e = e)
    (lB : Fine.wordTy (YB) (copyBase Y L) ≃ Xc)
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt) {Wz : Detectors.Alpha.AWords (FObjY)} (p : L ⊗ U ⟶ Wz)
    (habs : (e ▷ U) ≫ p = p)
    {Ir : Type} [Fintype Ir] [DecidableEq Ir] (er : Ir ≃ Fin Y.O.k × Fine.wordTy (YB) (copyBase Y Wz)) :
    (copyTransport Y p).submatrix er (copyRowsAt Y L U lB eU) *
        (Fine.rtensor (copyBase Y U) (copyTransport Y e)).submatrix
          (copyPairRows Y L U lB eU) (copyPairRows Y L U lB eU) =
      (copyTransport Y p).submatrix er (copyRowsAt Y L U lB eU) := by
  have hm := Matrix.submatrix_mul_equiv (copyTransport Y p) (copyTransport Y (e ⊗ₘ 𝟙 U)) er
    (copyRowsAt Y L U lB eU) (copyRowsAt Y L U lB eU)
  have hep : (e ⊗ₘ 𝟙 U) ≫ p = p := by rw [MonoidalCategory.tensorHom_id, habs]
  have hc := (copyTransport_comp Y (e ⊗ₘ 𝟙 U) p).symm
  rw [hep] at hc
  have hC := hm.trans (congrArg (fun M => M.submatrix er (copyRowsAt Y L U lB eU)) hc)
  have hT := copyTransport_cutTensor_rows Y L U e lB eU
  have hR := copyRtensor_cut_idem_rows Y L U e he lB eU
  exact mul_absorb_of_factor _ _ _ _ hC hT hR

end Strand

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The transported passage of a strand through the word at the pairs absorbs the transported cut `e'` of its word
beside the word** (`L = L (Ẽ ⊗ 1)`), on the coordinates of the cell, when the passages absorb `e'`. -/
theorem strandLetterPassAt_cutRule (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (e' : Z ⟶ Z) (he : e' ≫ e' = e') (habs : ∀ U, (e' ▷ U) ≫ p U = p U)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandLetterPassAt Y N Sw A Z eZ p c *
      (Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
        (copyTransport Y e')).submatrix
        (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
          (cellCopyEquiv Y N Sw c))
        (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
          (cellCopyEquiv Y N Sw c)) =
      strandLetterPassAt Y N Sw A Z eZ p c := by
  have h0 := copyTransport_mul_rtensor_cut Y Z (copyCellWord Y Sw (newPairs Y N c)) e' he
    eZ (cellCopyEquiv Y N Sw c) (p (copyCellWord Y Sw (newPairs Y N c))) (habs _)
    (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
      (cellCopyEquiv Y N Sw c))
  have hL := strandLetterPassAt_eq_at Y N Sw A Z eZ p c
  exact (congrArg (fun M => M * (Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
        (copyTransport Y e')).submatrix
        (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
          (cellCopyEquiv Y N Sw c))
        (copyPairRows Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
          (cellCopyEquiv Y N Sw c))) hL).trans (h0.trans hL.symm)

/-- **The regrouped isometries of the new codes beside the old frame** (`Λ`), in the coordinates of the
presentation. -/
abbrev cellCodesIncl :
    Matrix ((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
      (Fin Y.O.k × N.G.word (FrameChain.newSorts S.outer N.G N.mixed Cd)) ℂ :=
  ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
    (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (FrameChain.newSorts S.outer N.G N.mixed Cd) *
      FrameChain.listEmb emb (FrameChain.newSorts S.outer N.G N.mixed Cd))).submatrix
    (FrameChain.presentRegroupEquiv S.outer N.G N.mixed Cd Y.O (fun t => (CBaseY) (Sw t))).symm id

/-- **The transported cut of a strand carried to the presented frame** (`P_R`): the merged copies of
`CTY(e)`, passed back through the cell word of the new points. -/
abbrev strandPresentProj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A))
      (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((FrameChain.cellWordPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A))
        ℂ)).submatrix (Equiv.prodAssoc _ _ (Fine.wordTy (YB) ((CBaseY) A))).symm id)ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ) ⊗ₖ
      mergedMap (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum) ((CTY) e)) *
    (FrameChain.cellWordPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A))
        ℂ)).submatrix (Equiv.prodAssoc _ _ (Fine.wordTy (YB) ((CBaseY) A))).symm id

/-- The columns of the cut: `P_R (Λ ⊗ 1)`. -/
abbrev strandCutCols {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A))
      ((Fin Y.O.k × N.G.word (FrameChain.newSorts S.outer N.G N.mixed Cd)) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  strandPresentProj Y N Sw e * (cellCodesIncl Y N Sw eI emb ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A))
      ℂ))

/-- The adjoint of the merge at the copy `c`, beside the lift: `(m_c ⊗ 1)ᴴ ⊗ 1`. -/
abbrev strandMergeAdjBeside (A : Detectors.Alpha.AWords (LObjY)) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A))
      (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ ⊗ₖ
    (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A))
      ℂ)

/-- **The merge condition on the range of the lift from the cut on the columns of the codes**
(Section 15): the premise `hS` of `cellCopy_passageE_of_present` follows, by the projection law of the presentation at
`i_R` and `i_R = Λ presentOld`, from the same identity on the columns of `P_R (Λ ⊗ 1)`, `Λ` the regrouped isometries
of the codes beside the old frame. -/
theorem strandCopy_presentE_of_cut {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (ha : e.hom ∈ (EActY).actual) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ)
    (hCut : (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) A)) Q *
        strandCutCols Y N Sw eI emb e) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c)) *
        (strandMergeAdjBeside Y N Sw A c * strandCutCols Y N Sw eI emb e : Matrix _ _ ℂ)) :
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) A)) Q *
        ((FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R' ⊗ₖ (1 :
            Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * (strandProj Y N R' e))) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c)) *
        ((((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
                FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')
                ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
                A)) ℂ)) * (strandProj Y N R' e)) := by
  have hre := FrameChain.adjoinedPresentReg_eq S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R'
  have hC3 := FrameChain.adjoinedPresentReg_realizeMat (FrameChain.presentRight_of S.outer N.G N.mixed Cd Y.O (PcY)
    emb (fun t => (CBaseY) (Sw t)) eI hm R') (realNat_leftLin Y (g := e) ha)
  have h := presentE_of_cut _ _ _ _ (FrameChain.presentOld S.outer N.G N.mixed Cd Y.O R') _ _
    (strandPresentProj Y N Sw e) hre hC3 hCut
  exact h

/-- **The transported passage of the lift through the word at the pairs absorbs the transported identity of the
lift beside the word** (`L = L (Ê_old ⊗ 1)`), on the coordinates of the cell. -/
theorem cellCopyLetterPass_liftRule (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellCopyLetterPass Y N Sw x c *
      (Fine.rtensor (copyBase Y (copyCellWord Y Sw (newPairs Y N c)))
        (copyTransport Y (𝟙 (copyLiftLetter Y x)))).submatrix
        (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c))
        (copyPairRows Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
          (cellCopyEquiv Y N Sw c)) =
      cellCopyLetterPass Y N Sw x c :=
  strandLetterPassAt_cutRule Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (𝟙 _) (Category.id_comp _)
    (fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp]) c

/-- **The transported projection of the lift carried to the presented frame** (`P_R`): the merged copies of
`CTY(1_X)`, passed back through the cell word of the new points. -/
abbrev cellPresentProj (x : Bool) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandPresentProj Y N Sw (𝟙 (cellLiftLetter Y x))

/-- The columns of the cut: `P_R (Λ ⊗ 1)`. -/
abbrev cellCutCols (x : Bool) :
    Matrix (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((Fin Y.O.k × N.G.word (FrameChain.newSorts S.outer N.G N.mixed Cd)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandCutCols Y N Sw eI emb (𝟙 (cellLiftLetter Y x))

/-- The adjoint of the merge at the copy `c`, beside the lift: `(m_c ⊗ 1)ᴴ ⊗ 1`. -/
abbrev cellMergeAdjBeside (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    Matrix ((Fin Y.O.k × Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (((Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandMergeAdjBeside Y N Sw (cellLiftLetter Y x) c

/-- **The merge condition on the range of the lift from the cut on the columns of the codes**
(Section 15): the premise `hS` of `cellCopy_passageE_of_present` follows, by the projection law of the presentation at
`i_R` and `i_R = Λ presentOld`, from the same identity on the columns of `P_R (Λ ⊗ 1)`, `Λ` the regrouped isometries
of the codes beside the old frame. -/
theorem cellCopy_presentE_of_cut (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hm : FrameChain.RelMixOpened S.outer N.G N.mixed (PcY) emb (fun t => (CBaseY) (Sw t)) eI)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ)
    (hCut : (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x))) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q *
        cellCutCols Y N Sw eI emb x) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c)) *
        (cellMergeAdjBeside Y N Sw x c * cellCutCols Y N Sw eI emb x : Matrix _ _ ℂ)) :
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter
        Y x))) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q *
        ((FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R' ⊗ₖ (1 :
            Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y
            x))) ℂ)) * (cellLiftProj Y N R' x))) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c)) *
        ((((mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ *
                FrameChain.adjoinedPresentReg S.outer N.G N.mixed Cd Y.O (PcY) emb (fun t => (CBaseY) (Sw t)) eI R')
                ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
                (cellLiftLetter Y x))) ℂ)) * (cellLiftProj Y N R' x)) :=
  strandCopy_presentE_of_cut Y N R' Sw eI emb (𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _) (copyLiftLetter Y x)
    (liftBaseEquiv Y x) (copyStrandPassFAdj Y x) c hm Q hCut

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
