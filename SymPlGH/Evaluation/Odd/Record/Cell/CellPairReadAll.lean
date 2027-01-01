module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Fine.PairReadLinear
public import SymPlGH.Evaluation.Odd.Codes.BundleCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading at every point pair of the cell, linear over one slot of each outer code (Lemma 15.17)

Lemma 15.17 (for such a lift `X`, its bundle `X_` is the ordinary Hilbert space underlying `X` as a
bimodule over `A`; in its proof the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)`
with the opened `A`-actions), Lemma 13.19.

The reading of an actual map at the last two slots of the cell (`cellLastRead`) commutes with the left multiplications
and with the right actions through the passages of the frame of those slots (`cellLastRead_left`,
`cellLastRead_right`, from `Fine.PairReads.left`, `Fine.PairReads.right`). The frame of two slots of different sorts is
the COPY algebra `A` of the pairs of outer points (`frameMul_two_literal`). On the pairs of outer points:

* `pairReadAll`: the reading of a map over the alphabet of the cell at every point pair;
* `cellPairPass`: the passage of `A` through the base word of a word, a unitary reference passage;
* `pairReadAll_left`, `pairReadAll_right`: **the reading is linear over `A`**: it commutes with the left
  multiplications `L_t ⊗ 1` and with the right actions `passRightAct (copyReg _) (cellPairPass _) z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-! ### The two-slot frame -/

section TwoSlots

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (sort : Fin 2 → σ)

/-- **On two slots with the literal exchange the left multiplication of the frame by a state is diagonal.** -/
theorem frobeniusLeftAction_frameMul_two
    (hlit : ∀ e i, passageBlock (F.cross (sort 1) (sort 0)) e i = if e = i then 1 else 0)
    (w : Matrix (F.Tup sort) Unit ℂ) :
    frobeniusLeftAction (F.frameMul sort) w = Matrix.diagonal fun τ => w τ () := by
  ext τ τ'
  rw [frobeniusLeftAction_apply, Matrix.diagonal_apply]
  simp only [frameMul_two_literal sort hlit]
  rw [Fintype.sum_eq_single τ]
  · by_cases h : τ' = τ
    · subst h
      simp
    · have h' : ¬ τ = τ' := fun e => h e.symm
      simp [h, h']
  · intro b hb
    simp [hb]

end TwoSlots

/-! ### The reading at the cell is linear over the frame of the last two slots -/

section Cell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped RNatCell.Notation.Rng Notation.EActC RNatCell.Notation.LObj_2 RNatCell.Notation.Alph RNatCell.Notation.YB_3
  RNatCell.Notation.CBase RNatCell.Notation.CR RNatCell.Notation.PB

/-- **The reading at the cell commutes with the left multiplications of the frame of the last two slots.** -/
theorem cellLastRead_left {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W} (hg : g.hom ∈ (EActC).actual)
    (w : Matrix (S.outer.Tup (Fine.lastTwo O.sort)) Unit ℂ) :
    (CR) g * (frobeniusLeftAction (S.outer.frameMul (Fine.lastTwo O.sort)) w ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBase) U)) (Fine.wordTy (YB) ((CBase) U)) ℂ)) =
      (frobeniusLeftAction (S.outer.frameMul (Fine.lastTwo O.sort)) w ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBase) W)) (Fine.wordTy (YB) ((CBase) W)) ℂ)) * (CR) g := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg)
  unfold cellLastRead
  exact Fine.PairReads.left (fun s => (O.full s).le) hne (Fine.pairReads_pairRead hφ) w

/-- **The reading at the cell commutes with the right actions of the frame of the last two slots** through the
passages of the base words. -/
theorem cellLastRead_right {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W} (hg : g.hom ∈ (EActC).actual)
    (w : Matrix (S.outer.Tup (Fine.lastTwo O.sort)) Unit ℂ) :
    (CR) g * ((S.outer.framePassage (wordCar (PB) ((CBase) U)) (Fine.lastTwo O.sort))ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBase) U)) (Fine.wordTy (YB) ((CBase) U)) ℂ) ⊗ₖ
          frobeniusRightAction (S.outer.frameMul (Fine.lastTwo O.sort)) w) *
        S.outer.framePassage (wordCar (PB) ((CBase) U)) (Fine.lastTwo O.sort)) =
      ((S.outer.framePassage (wordCar (PB) ((CBase) W)) (Fine.lastTwo O.sort))ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBase) W)) (Fine.wordTy (YB) ((CBase) W)) ℂ) ⊗ₖ
          frobeniusRightAction (S.outer.frameMul (Fine.lastTwo O.sort)) w) *
        S.outer.framePassage (wordCar (PB) ((CBase) W)) (Fine.lastTwo O.sort)) * (CR) g := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg)
  unfold cellLastRead
  exact Fine.PairReads.right' (fun s => (O.full s).le) hne (Fine.pairReads_pairRead hφ) w

end Cell

/-! ### The reading at every point pair over the COPY algebra of one slot of each outer code -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.CBaseY Notation.CRY

/-- The last two slots of the opening carry the cell. -/
theorem cell_last_two : Fine.lastTwo Y.O.sort = ![false, true] :=
  cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec

/-- The last two slots of the cell are distinct. -/
theorem cellLastTwo_ne : Fine.lastTwo Y.O.sort 0 ≠ Fine.lastTwo Y.O.sort 1 := by
  rw [cell_last_two]
  decide

/-- The pairs of outer points as the tuples of the last two slots. -/
abbrev cellPairEquiv : oneSlotPt S ≃ S.outer.Tup (Fine.lastTwo Y.O.sort) := pairTupEquivAt (cell_last_two Y)

/-- The pairs of outer points with the coordinates of a word, as the tuples of the last two slots with them. -/
abbrev cellPairEquivW (Z : Type) : oneSlotPt S × Z ≃ S.outer.Tup (Fine.lastTwo Y.O.sort) × Z :=
  (cellPairEquiv Y).prodCongr (Equiv.refl Z)

/-- **The reading at every point pair of the last two slots** of a map over the alphabet of the cell. -/
def pairReadAll {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) W)) (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ :=
  ((CRY) g).submatrix (cellPairEquivW Y _) (cellPairEquivW Y _)

/-- **The passage of the one-slot algebra through the base word** of a word over the alphabet of the cell: the
passage of the frame of the last two slots, on the pairs of outer points. -/
def cellPairPassMat (U : Detectors.Alpha.AWords (LObjY)) :
    Matrix (Fine.wordTy (YB) ((CBaseY) U) × oneSlotPt S) (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ :=
  (S.outer.framePassage (wordCar (PBY) ((CBaseY) U)) (Fine.lastTwo Y.O.sort)).submatrix
    ((Equiv.refl _).prodCongr (cellPairEquiv Y)) (cellPairEquivW Y _)

/-- The pair passage matrix of the cell is a coisometry. -/
theorem cellPairPassMat_unitary (U : Detectors.Alpha.AWords (LObjY)) :
    cellPairPassMat Y U * (cellPairPassMat Y U)ᴴ = 1 := by
  have h := (CodeFamily.cablePass_unitary (fun i => (wordCar (PBY) ((CBaseY) U)).pass (Fine.lastTwo Y.O.sort i))
    (fun i => (wordCar (PBY) ((CBaseY) U)).magic (Fine.lastTwo Y.O.sort i))).1
  unfold cellPairPassMat
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  erw [h]
  exact Matrix.submatrix_one_equiv _

/-- The pair passage matrix of the cell is an isometry. -/
theorem cellPairPassMat_unitary' (U : Detectors.Alpha.AWords (LObjY)) :
    (cellPairPassMat Y U)ᴴ * cellPairPassMat Y U = 1 := by
  have h := (CodeFamily.cablePass_unitary (fun i => (wordCar (PBY) ((CBaseY) U)).pass (Fine.lastTwo Y.O.sort i))
    (fun i => (wordCar (PBY) ((CBaseY) U)).magic (Fine.lastTwo Y.O.sort i))).2
  unfold cellPairPassMat
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  erw [h]
  exact Matrix.submatrix_one_equiv _

/-- **The passage of the one-slot algebra through the base word** as a unitary reference passage. -/
def cellPairPass (U : Detectors.Alpha.AWords (LObjY)) :
    RefPassage (oneSlotPt S) (Fine.wordTy (YB) ((CBaseY) U)) ℂ :=
  unitaryPass (cellPairPassMat Y U) (cellPairPassMat_unitary Y U) (cellPairPassMat_unitary' Y U)

/-- The point projections of the one-slot algebra are the point projections of the last two slots. -/
theorem leftMulR_kron_eq (t : oneSlotPt S) (Z : Type) [Fintype Z] [DecidableEq Z] :
    leftMulR (copyReg (oneSlotPt S)) (Pi.single t 1) ⊗ₖ (1 : Matrix Z Z ℂ) =
      (Matrix.diagonal (fun τ => if τ = cellPairEquiv Y t then (1 : ℂ) else 0) ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix
        (cellPairEquivW Y Z) (cellPairEquivW Y Z) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  simp only [leftMulR_copyReg, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
    id, kroneckerMap_apply, Matrix.diagonal_apply, (cellPairEquiv Y).injective.eq_iff, Pi.single_apply]

set_option maxHeartbeats 640000 in
/-- **The reading at every point pair commutes with the left multiplications** of the one-slot algebra. -/
theorem pairReadAll_left {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (t : oneSlotPt S) :
    pairReadAll Y g * (leftMulR (copyReg (oneSlotPt S)) (Pi.single t 1) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ)) =
      (leftMulR (copyReg (oneSlotPt S)) (Pi.single t 1) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) * pairReadAll Y g := by
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have h := cellLastRead_left Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg
    (Matrix.of fun τ _ => if τ = cellPairEquiv Y t then (1 : ℂ) else 0)
  rw [frobeniusLeftAction_frameMul_two _ hlit] at h
  simp only [Matrix.of_apply] at h
  unfold pairReadAll
  rw [leftMulR_kron_eq, leftMulR_kron_eq, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- The right actions of the one-slot algebra through the passage are those of the last two slots. -/
theorem passRightAct_cellPairPass (U : Detectors.Alpha.AWords (LObjY)) (z : oneSlotPt S → ℂ) :
    passRightAct (copyReg (oneSlotPt S)) (cellPairPass Y U) z =
      ((S.outer.framePassage (wordCar (PBY) ((CBaseY) U)) (Fine.lastTwo Y.O.sort))ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) ⊗ₖ
          Matrix.diagonal fun τ => z ((cellPairEquiv Y).symm τ)) *
        S.outer.framePassage (wordCar (PBY) ((CBaseY) U)) (Fine.lastTwo Y.O.sort)).submatrix
        (cellPairEquivW Y _) (cellPairEquivW Y _) := by
  have hD : ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) ⊗ₖ
      rightMulR (copyReg (oneSlotPt S)) z) =
      ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) ⊗ₖ
        Matrix.diagonal fun τ => z ((cellPairEquiv Y).symm τ)).submatrix
        ((Equiv.refl _).prodCongr (cellPairEquiv Y)) ((Equiv.refl _).prodCongr (cellPairEquiv Y)) := by
    ext ⟨y, a⟩ ⟨y', b⟩
    simp only [rightMulR_copyReg, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id, kroneckerMap_apply, Matrix.diagonal_apply, (cellPairEquiv Y).injective.eq_iff, Equiv.symm_apply_apply]
  change (cellPairPassMat Y U)ᴴ * ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) ⊗ₖ
    rightMulR (copyReg (oneSlotPt S)) z) * cellPairPassMat Y U = _
  rw [hD]
  unfold cellPairPassMat
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

set_option maxHeartbeats 650000 in
/-- **The reading at every point pair commutes with the right actions** of the one-slot algebra through the passages
of the base words. -/
theorem pairReadAll_right {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (z : oneSlotPt S → ℂ) :
    pairReadAll Y g * passRightAct (copyReg (oneSlotPt S)) (cellPairPass Y U) z =
      passRightAct (copyReg (oneSlotPt S)) (cellPairPass Y W) z * pairReadAll Y g := by
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo Y.O.sort 1) (Fine.lastTwo Y.O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block (cellLastTwo_ne Y) e i
  have h := cellLastRead_right Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg (Matrix.of fun τ _ => z ((cellPairEquiv Y).symm τ))
  rw [frobeniusRightAction_frameMul_two _ hlit] at h
  simp only [Matrix.of_apply] at h
  unfold pairReadAll
  rw [passRightAct_cellPairPass, passRightAct_cellPairPass, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    h]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
