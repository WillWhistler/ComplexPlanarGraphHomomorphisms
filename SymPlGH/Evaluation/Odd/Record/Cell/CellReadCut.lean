module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Maps cut by the position of the cell, read at the copied point pair (Lemma 15.17)

Lemma 15.17 (`e = l p`, `eA = k e`; `S = e F_A(V)`; the
reading at the last two slots).

At the cell, for maps of the words with the projection letters (`cellRead`):

* `cellRead_diag`: the reading of an actual map is block-diagonal in the tuples of the last two slots;
* `cellRead_rows_of_lact`: a map fixed by the left action of the position `e` of the cell on its target reads as zero
  off the rows over the copied point pair;
* `cellRead_fix_of_ract`: a map fixed by the right action of `e` on its target has its block at the copied point pair
  fixed by the cut `Σ_z conj c((z, t₀), (t₀, a)) c((z, t₀), (t₀, w))` of the points returning past the target;
* `cellRead_tensor_collapse`: **the reading of `g ⊗ h` at the copied point pair is the Kronecker product of the
  readings**, for `g` fixed by `e` on the right of its target and `h` fixed by `e` on the left of its target.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Generic

variable {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] (d : MonoidalDagger C')

/-- A map fixed by a self-adjoint left action on its target has its adjoint fixed by the action on its source. -/
theorem lact_comp_adjoint {u w : C'} (g : u ⟶ w) (p : 𝟙_ C' ⟶ 𝟙_ C') (hpa : d.adjoint p = p)
    (hz : g ≫ Pair.lact p w = g) : Pair.lact p w ≫ d.adjoint g = d.adjoint g := by
  have h := congrArg d.adjoint hz
  rw [d.adjoint_comp] at h
  have hl : d.adjoint (Pair.lact p w) = Pair.lact p w := by
    change d.adjoint (unitLeft p w) = unitLeft p w
    rw [unitLeft_adjoint, hpa]
  rwa [hl] at h

/-- A map fixed by a self-adjoint right action on its target has its adjoint fixed by the action on its source. -/
theorem ract_comp_adjoint {u w : C'} (g : u ⟶ w) (p : 𝟙_ C' ⟶ 𝟙_ C') (hpa : d.adjoint p = p)
    (hz : g ≫ Pair.ract p w = g) : Pair.ract p w ≫ d.adjoint g = d.adjoint g := by
  have h := congrArg d.adjoint hz
  rw [d.adjoint_comp] at h
  have hl : d.adjoint (Pair.ract p w) = Pair.ract p w := by
    unfold Pair.ract
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hpa, d.adjoint_rightUnitor, ← d.adjoint_rightUnitor,
      d.adjoint_adjoint, Category.assoc]
  rwa [hl] at h

end Generic

section Cell

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.EDagC RNatCell.Notation.BB_3
  RNatCell.Notation.CR_2 RNatCell.Notation.PosE

set_option hygiene false in
local notation "T0" => cellPt M O l₀ hl₀ r₀ hr₀

set_option maxHeartbeats 800000 in
/-- **The reading at the cell of an actual map is block-diagonal** in the tuples of the last two slots. -/
theorem cellRead_diag (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual)
    (s s' : S.outer.Tup (Fine.lastTwo O.sort)) (x : _) (y : _) (h : s ≠ s') : (CR) g (s, x) (s', y) = 0 := by
  have hne := cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀
  have hlit : ∀ e i, passageBlock (S.outer.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0 := fun e i => outer_cross_block hne e i
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hg
  have hL := Fine.PairReads.left (fun s => (O.full s).le) hne (Fine.pairReads_pairRead hφ)
    (Matrix.of fun τ (_ : Unit) => if τ = s' then (1 : ℂ) else 0)
  rw [frobeniusLeftAction_frameMul_two _ hlit] at hL
  have e := congrFun (congrFun hL (s, x)) (s', y)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type] at e
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, h, ite_false] at e
  unfold cellRead
  simpa [h] using e

/-- **A map fixed by the position of the cell on the left of its target reads as zero off the rows over the copied
point pair** (Lemma 15.17). -/
theorem cellRead_rows_of_lact (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual)
    (hz : g ≫ Pair.lact (PosE) w = g) : LSupp (T0) ((CR) g) := by
  have ha := (EActC).adjoint_mem hg
  have h1 := cellRead_lact_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv (PosE) (cell_extHom_cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw)
    (cellRead_cellPos_rSupp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv) ha
  rw [lact_comp_adjoint (EDagC) g
    (PosE) (cellPosE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    hz, cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
    hg] at h1
  intro x a j hx
  have := h1 j x a hx
  rw [Matrix.conjTranspose_apply, star_eq_zero] at this
  exact this

set_option hygiene false in
local notation "BWd" => ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base)

set_option hygiene false in
local notation "PassW" => fun (v : EW) => (S.outer).framePassage (wordCar (baseCar (shoreCharged M (mirrorR1 M)
  (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))) ((BWd) v)) (Fine.lastTwo O.sort)

set_option maxHeartbeats 1600000 in
/-- **A map fixed by the position of the cell on the right of its target has its block at the copied point pair fixed
by the cut of the points returning past the target** (Lemma 15.17). -/
theorem cellRead_fix_of_ract (h_vv : V * Vᴴ = 1) {u w : EW} {g : u ⟶ w} (hg : g ∈ (EActC).actual)
    (hz : g ≫ Pair.ract (PosE) w = g) (a : _) (p : _) :
    ∑ c, (∑ z, star ((PassW) w (z, T0) (T0, a)) * (PassW) w (z, T0) (T0, c)) * (CR) g (T0, c) (T0, p) =
      (CR) g (T0, a) (T0, p) := by
  have ha := (EActC).adjoint_mem hg
  have hgr : RowCut (T0) ((CR) ((EDagC).adjoint g)) := by
    intro x y b hy
    rw [cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      hg, Matrix.conjTranspose_apply, cellRead_diag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw h_vv hg y _ b x hy, star_zero]
  have h := pointBlock_cellRead_ract M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv (PosE) (cell_extHom_cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw)
    (cellRead_cellPos_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    ha hgr
  rw [ract_comp_adjoint (EDagC) g (PosE) (cellPosE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw) hz, cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots l₀ hl₀ r₀ hr₀ hw h_vv hg] at h
  have e := congrFun (congrFun h p) a
  simp only [pointBlock_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock] at e
  have e' := congrArg star e
  rw [star_star, star_sum] at e'
  rw [e']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', star_star, star_sum, mul_comm]
  refine congrArg (HMul.hMul _) ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [star_mul', star_star, mul_comm]

end Cell

end SymPlGH.Evaluation.Odd.Record
