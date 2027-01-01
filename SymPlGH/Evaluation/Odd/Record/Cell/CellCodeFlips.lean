module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The mixed point flips of the codes of the cell (Theorem 15.1 and Lemma 15.17)

Lemma 15.17 (from `L_{z_c} = R_{z_c}` on
the new code, the copied point crosses it literally), Section 15.

On a word of the cell on which every position of a copied point acts equally on both sides, the copied point passes
the reading of every actual map into that word: the block `B_{x,x₀}` of the passage of the code of the copied point
`x₀` through the base word vanishes on the reading for `x ≠ x₀` (`cellRead_copied`, `pairRead_copied`, the argument of
`cellLastRead_copied` with the positions acting equally on the target). The pins of the opened word pass the copied
point literally (the point flips with the opposite passages, `cross_block_of_pointFlips`, `pinCarrier_block_copied`),
so the block at the copied point of the passage of its code through the opened word fixes the reading
(`oldCable_copied_rhat`). For a code of the cell on such a word this is the hypothesis of
`oldMix_flip_of_pointBlock_range`, which gives both mixed point flips (`CellWordCode.flip_copied`, `flipL_copied`,
`flipR_copied`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-! ### Literal blocks at a flipped point -/

/-- **A point carrying the point flips passes every line literally**: by the opposite passages, the block of the
crossing of the code `s` through the line of `t` at the input `p` is `[k = p]`. -/
theorem cross_block_of_pointFlips {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {s : σ} {p : F.X s}
    (flips : F.PointFlips s p) (t : σ) (k : F.X s) :
    passageBlock (F.cross s t) k p = if k = p then 1 else 0 := by
  ext y z
  have h := flips t z (y, k)
  have e : F.cross s t (y, k) (p, z) = starRingEnd ℂ (F.cross t s (p, z) (y, k)) := by
    rw [F.opposite t s]
    rfl
  change F.cross s t (y, k) (p, z) = _
  rw [e, h]
  by_cases hk : k = p
  · subst hk
    by_cases hy : y = z
    · subst hy
      simp
    · simp [hy, Matrix.one_apply_ne hy]
  · have hne : ¬ (y, k) = (z, p) := fun h' => hk (Prod.ext_iff.mp h').2
    simp [hne, hk]

/-- The blocks of a passage read on new coordinates are the blocks read on them. -/
theorem reindexCarrierPassage_passageBlock {A B U : Type} (e : B ≃ A) (p : Matrix (A × U) (U × A) ℂ) (x y : U) :
    passageBlock (reindexCarrierPassage e p) x y = (passageBlock p x y).submatrix e e :=
  rfl

/-- **A passage literal at a point followed by another**: the block of the successive passage at that input is the
block of the second passage. -/
theorem successive_block_of_literal {X Y U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype U] [DecidableEq U] (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (p : U)
    (hA : ∀ h, passageBlock A h p = if h = p then 1 else 0) (x : U) :
    passageBlock (successiveCarrierPassage A B) x p = (1 : Matrix X X ℂ) ⊗ₖ passageBlock B x p := by
  rw [passageBlock_successiveCarrierPassage, Finset.sum_eq_single p]
  · rw [hA p]
    simp only [↓reduceIte]
  · intro h _ hh
    rw [hA h]
    simp only [hh, ↓reduceIte, Matrix.zero_kronecker]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

/-- **A block fixing a range at its input**: if the blocks of a magic passage from the input `c` to every other output
kill `R`, the block at `(c, c)` fixes `R`. -/
theorem block_fix_of_off {Z Z' O : Type} [Fintype Z] [DecidableEq Z] [Fintype O] [DecidableEq O]
    (Pc : Matrix (Z × O) (O × Z) ℂ) (magic : CheckerboardBlockProjections Pc) (c : O) (R : Matrix Z Z' ℂ)
    (h : ∀ x, x ≠ c → passageBlock Pc x c * R = 0) : passageBlock Pc c c * R = R := by
  calc passageBlock Pc c c * R = ∑ x, passageBlock Pc x c * R := by
        rw [Finset.sum_eq_single c]
        · intro x _ hx
          exact h x hx
        · intro hm
          exact absurd (Finset.mem_univ _) hm
    _ = R := by rw [← Matrix.sum_mul, magic.columnSum c, Matrix.one_mul]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The pins of an opened word pass a flipped point literally.** -/
theorem pinCarrier_block_of_flips (S : ChargedSupportInputs D period pair) {s : Bool} {p : S.outer.X s}
    (flips : S.outer.PointFlips s p) (h : S.outer.X s) :
    passageBlock ((pinCarrier S).pass s) h p = if h = p then 1 else 0 := by
  change passageBlock (successiveCarrierPassage (S.outer.cross s false) (S.outer.cross s true)) h p = _
  rw [successive_block_of_literal _ _ p (cross_block_of_pointFlips S.outer flips false),
    cross_block_of_pointFlips S.outer flips true]
  by_cases hh : h = p
  · simp only [hh, ↓reduceIte, Matrix.one_kronecker_one]
  · simp only [hh, ↓reduceIte, Matrix.kronecker_zero]

section Cell

variable {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType}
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

open scoped Notation.EActC RNatCell.Notation.Rng RNatCell.Notation.LObj_2 RNatCell.Notation.Alph RNatCell.Notation.YB_3
  RNatCell.Notation.CBase RNatCell.Notation.CR RNatCell.Notation.PB

set_option maxHeartbeats 700000 in
/-- **The two actions of the position of the copied point at a slot agree after a map into a word on which they
agree**, transported to the base words. -/
theorem cellRead_posComm {U W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ W)
    (hWL : ∀ l, lact (InducedCategory.homMk (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ r₀ l) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W =
      ract (InducedCategory.homMk (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ r₀ l) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W)
    (hWR : ∀ k, lact (InducedCategory.homMk (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ r₀ k) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W =
      ract (InducedCategory.homMk (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ r₀ k) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W)
    (s : Bool) (j : Fin (S.outer.slotCount O.sort s)) :
    ReadWords.extHom (fun a => ((Rng) a).j) ((Alph).realize g.hom) ≫
        lact (InducedCategory.homMk (BimCat.centralUnit (O.cornerPos hV (copiedPt S s) (S.outer.slotAt O.sort s j))
          (O.cornerPos_central hV (copiedPt_flips M s) (S.outer.slotAt O.sort s j)))) _ =
      ReadWords.extHom (fun a => ((Rng) a).j) ((Alph).realize g.hom) ≫
        ract (InducedCategory.homMk (BimCat.centralUnit (O.cornerPos hV (copiedPt S s) (S.outer.slotAt O.sort s j))
          (O.cornerPos_central hV (copiedPt_flips M s) (S.outer.slotAt O.sort s j)))) _ := by
  cases s
  · have hUh := congrArg InducedCategory.Hom.hom (hWL j)
    have hR1 := Detectors.Alpha.Realized.realize_comp_lact (Alph) g.hom
      (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ j)
    have hR2 := Detectors.Alpha.Realized.realize_comp_ract (Alph) g.hom
      (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ j)
    have h3 := hR1.symm.trans ((congrArg (fun t => (Alph).realize (g.hom ≫ t)) hUh).trans hR2)
    have h4 := congrArg (ReadWords.extHom (fun a => ((Rng) a).j)) h3
    rw [ReadWords.extHom_comp_lact, ReadWords.extHom_comp_ract, ReadWords.extHom_unitHom, cellLeftPosW_hom] at h4
    exact h4
  · have hUh := congrArg InducedCategory.Hom.hom (hWR j)
    have hR1 := Detectors.Alpha.Realized.realize_comp_lact (Alph) g.hom
      (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ j)
    have hR2 := Detectors.Alpha.Realized.realize_comp_ract (Alph) g.hom
      (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ j)
    have h3 := hR1.symm.trans ((congrArg (fun t => (Alph).realize (g.hom ≫ t)) hUh).trans hR2)
    have h4 := congrArg (ReadWords.extHom (fun a => ((Rng) a).j)) h3
    rw [ReadWords.extHom_comp_lact, ReadWords.extHom_comp_ract, ReadWords.extHom_unitHom, cellRightPosW_hom] at h4
    exact h4

/-- **The copied point passes the reading at the cell of a map into a word on which the positions act equally on both
sides** (Lemma 15.17): the block of the passage of the code of the copied point `x₀` through the base
word of the target from `x₀` to every other point vanishes on the reading. -/
theorem cellRead_copied (h_vv : V * Vᴴ = 1) {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActC).actual)
    (hWL : ∀ l, lact (InducedCategory.homMk (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ r₀ l) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W =
      ract (InducedCategory.homMk (cellLeftPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ r₀ l) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W)
    (hWR : ∀ k, lact (InducedCategory.homMk (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots l₀ r₀ k) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W =
      ract (InducedCategory.homMk (cellRightPosW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        l₀ r₀ k) : 𝟙_ (Detectors.Alpha.AWords (LObj)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObj))) W)
    (s : Bool) {x : S.outer.X s} (hx : x ≠ copiedPt S s) :
    ((1 : Matrix (S.outer.Tup (Fine.lastTwo O.sort)) (S.outer.Tup (Fine.lastTwo O.sort)) ℂ) ⊗ₖ
        passageBlock ((Fine.wordCar (PB) ((CBase) W)).pass s) x (copiedPt S s)) * (CR) g = 0 := by
  have hne : Fine.lastTwo O.sort 0 ≠ Fine.lastTwo O.sort 1 := by
    rw [cell_lastTwo M O l₀ hl₀ r₀ hr₀]
    decide
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg)
  have hsum : ((Matrix.of fun _ _ => (1 : ℂ) : Matrix Unit (S.outer.Tup (Fine.lastTwo O.sort)) ℂ) ⊗ₖ
      passageBlock ((Fine.wordCar (PB) ((CBase) W)).pass s) x (copiedPt S s)) * (CR) g = 0 :=
    Fine.PairReads.copied_sum O.full hne h_vv (Fine.pairReads_pairRead hφ) (copiedPt_flips M s)
      (fun i => O.cornerPos hV (copiedPt S s) i) (fun i => O.cornerPos_central hV (copiedPt_flips M s) i)
      (fun _ => rfl)
      (cellRead_posComm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g
        hWL hWR s) hx
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block hne e i
  refine Fine.one_kron_mul_eq_zero_of_rowSum _ _ hsum fun a => ?_
  have hl := cellLastRead_left M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hg (Matrix.of fun τ _ => if a = τ then (1 : ℂ) else 0)
  rw [frobeniusLeftAction_frameMul_two _ hlit] at hl
  exact hl

end Cell

/-! ### At the cell of a support pair -/

namespace RNatCell

variable {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.PBY Notation.LObjY Notation.EActY Notation.CBaseY Notation.YB Notation.CRY

/-- **Every position of a copied point acts equally on both sides of a word** of the cell. -/
def PosComm (W : Detectors.Alpha.AWords (LObjY)) : Prop :=
  ∀ (s : Bool) (j : Fin (S.outer.slotCount Y.O.sort s)), lact (cellPosA Y s j) W = ract (cellPosA Y s j) W

variable {Y}

/-- **The copied point passes the readings at every point pair of the maps into a word on which the positions act
equally on both sides** (Lemma 15.17). -/
theorem pairRead_copied {U W : Detectors.Alpha.AWords (LObjY)} (hW : Y.PosComm W) {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (s : Bool) {x : S.outer.X s} (hx : x ≠ copiedPt S s) :
    ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        passageBlock ((Fine.wordCar (PBY) ((CBaseY) W)).pass s) x (copiedPt S s)) * pairReadAll Y g = 0 := by
  have h := cellRead_copied Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg (fun l => hW false l) (fun k => hW true k) s hx
  calc ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        passageBlock ((Fine.wordCar (PBY) ((CBaseY) W)).pass s) x (copiedPt S s)) * pairReadAll Y g
      = (((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
          passageBlock ((Fine.wordCar (PBY) ((CBaseY) W)).pass s) x (copiedPt S s)) * (CRY) g).submatrix
          (cellPairEquivW Y _) (cellPairEquivW Y _) :=
        Fine.one_kron_mul_submatrix (cellPairEquiv Y) _ _ _
    _ = (0 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) W))
          (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((CBaseY) U)) ℂ).submatrix
          (cellPairEquivW Y _) (cellPairEquivW Y _) :=
        congrArg (fun A => A.submatrix (cellPairEquivW Y _) (cellPairEquivW Y _)) h
    _ = 0 := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.zero_apply]

set_option maxHeartbeats 1200000 in
/-- **The block of the passage of an outer code through the opened word of a word of the cell at the copied point** is
the block through its base word, read on the coordinates of the opened word: the pins pass the copied point
literally. -/
theorem oldCable_block_copied (U : Detectors.Alpha.AWords (LObjY)) (s : Bool) (x : S.outer.X s) :
    passageBlock (oldCable S s (keptWord Y U)) x (copiedPt S s) =
      ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        passageBlock ((Fine.wordCar (PBY) ((CBaseY) U)).pass s) x (copiedPt S s)).submatrix
        ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U))
        ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) := by
  unfold oldCable keptWord
  rw [oldCarrier_kept Y U, Carrier.ofEquiv_pass, Carrier.tensor_pass, reindexCarrierPassage_passageBlock,
    successive_block_of_literal _ _ _ (pinCarrier_block_of_flips S (copiedPt_flips Y.M s))]

/-- The reading of a map of words of the cell on the coordinates of their opened words is the reading at every point
pair, read on the coordinates of the letters of charge `±1`. -/
theorem rhat_eq_pairReadAll {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    rhat Y g = (pairReadAll Y g).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y W))
      ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rfl

set_option maxHeartbeats 400000 in
/-- **The block at the copied point of the passage of its code through the opened word fixes the reading of every
actual map into a word on which the positions act equally on both sides** (for Lemma 15.17). -/
theorem oldCable_copied_rhat {U W : Detectors.Alpha.AWords (LObjY)} (hW : Y.PosComm W) {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (s : Bool) :
    passageBlock (oldCable S s (keptWord Y W)) (copiedPt S s) (copiedPt S s) * rhat Y g = rhat Y g := by
  have zero : ∀ x, x ≠ copiedPt S s → passageBlock (oldCable S s (keptWord Y W)) x (copiedPt S s) * rhat Y g = 0 := by
    intro x hx
    rw [oldCable_block_copied W s x, rhat_eq_pairReadAll g, Matrix.submatrix_mul_equiv, pairRead_copied hW hg s hx]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.zero_apply]
  exact block_fix_of_off _ ((oldCarrier S (keptWord Y W)).magic s) _ _ zero

/-! ### The mixed point flips of a code of the cell -/

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

/-- **The mixed point flips of a code of the cell on a word on which the positions act equally on both sides**
(for Lemma 15.17): the copied point of either outer code crosses the code on its range literally. -/
theorem CellWordCode.flip_copied (K : CellWordCode Y U e mu u) (hU : Y.PosComm U) (o : Bool) :
    oldMix S K.codeR (keptWord Y U) K.embR o * (Matrix.single (copiedPt S o) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (copiedPt S o) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _) := by
  apply oldMix_flip_of_pointBlock_range S K.codeR (keptWord Y U) K.embR K.embR_iso o (copiedPt S o)
  rw [K.embR_range]
  exact oldCable_copied_rhat hU K.he o

/-- **The mixed point flip of the left outer code** in the form of the field `flipL` of `OpenedCode`. -/
theorem CellWordCode.flipL_copied (K : CellWordCode Y U e mu u) (hU : Y.PosComm U) :
    oldMix S K.codeR (keptWord Y U) K.embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) :=
  K.flip_copied hU false

/-- **The mixed point flip of the right outer code** in the form of the field `flipR` of `OpenedCode`. -/
theorem CellWordCode.flipR_copied (K : CellWordCode Y U e mu u) (hU : Y.PosComm U) :
    oldMix S K.codeR (keptWord Y U) K.embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ K.codeR.P) =
      (K.codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
        (Equiv.prodComm _ _) :=
  K.flip_copied hU true

end RNatCell

end SymPlGH.Evaluation.Odd.Record
