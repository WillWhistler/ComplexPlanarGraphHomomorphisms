module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtRead
public import SymPlGH.Evaluation.Odd.Codes.DiagCounitKills
public import SymPlGH.Evaluation.Odd.Codes.PinBlockLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The trace of the left leg of the chart of the host letters kills the atoms off the vacuum (Lemma 15.17)

Lemma 15.17 (the trace of the left leg is the counit of `W Wᵛ` read through the chart, a
multiple of the counit of the host; the counit pairs against the grade-zero identity), Lemma 15.16 (the
chart carries the unit), Section 15 (the chart of the fine host on the pad is a partial isometry with
initial projection the position of the cell), Lemma 15.17 (the reading at the
pairs of outer points is diagonal in the points).

In the bimodules:

* `chart_selfGram_state`, `corner_selfGram_state`: a state through a chart `a s p I` (a corner, an isometry, a partial
  isometry with initial projection `e`, an isometry) and back is moved by `e`;
* `cellJHostChart_selfGram_unit`: **the product of the units of the two probes, sent through the chart of the host
  letters into `W Wᵛ` and back, is moved by the position of the cell**.

At the cell of a support pair (`RNatCell`), for an actual chart `χ : H → W Wᵛ` and an actual state `u` of `H`, read at
the copied point pair `t₀`:

* `pairReadAll_cellCapW`, `pairReadAll_cellPosCup`: the cap `W Wᵛ → 𝟙` reads as the coordinate pairing, and its
  adjoint after the position of the cell as the diagonal vector at `t₀`;
* `chartPairBlock`, `pairStateBlock`: the block `X` of the reading of `χ` at `t₀` on the pairs of coordinates of `W`
  and `Wᵛ`, and the column `η` of the reading of `u` at `t₀`;
* `chartPairBlock_mulVec`, `chartPairBlock_gram`, `chartGramBlock_mulVec`: **the laws of the chart read at `t₀`**:
  `X η = c δ` when `u χ` is `c` times the cut coevaluation, `Xᴴ X = P` for the block `P` of `χ χᴴ`, and `P η = η` when
  `u χ χᴴ` is `u` moved by the position;
* `chart_trace_kills`: **`Σ_v A_(v k) Σ_x X((x, x), v) = 0`** for a hermitian `A` killing `η`, and
  `chart_midTrace_kills`, the same with the trace of the left leg of the action in the middle;
* `hostLetterUnit_jHostChartL`, `hostLetterUnit_jHostChartL_gram`: the two laws for the chart of the host letters
  `jHostChartL` and the unit `hostLetterUnit`; `jHostChartL_midTrace_kills`: **the trace of the left leg of the chart
  of the host letters kills the columns of every hermitian matrix killing the unit read at `t₀`** (the premise `hf` of
  `pinGrade_emb_kills` at the atoms off the vacuum).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-! ### States through a chart and back -/

section BimGram

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The tensor product of two isometries is an isometry. -/
theorem tensorHom_iso_bim {B A E E' : BimCat F} (j₁ : B ⟶ E) (j₂ : A ⟶ E') (h₁ : j₁ ≫ BimCat.adj j₁ = 𝟙 B)
    (h₂ : j₂ ≫ BimCat.adj j₂ = 𝟙 A) : (j₁ ⊗ₘ j₂) ≫ BimCat.adj (j₁ ⊗ₘ j₂) = 𝟙 (B ⊗ A) := by
  rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, h₁, h₂, MonoidalCategory.id_tensorHom_id]

/-- **A state sent through a chart `a s p I` and back is moved by `e`**: `I` and `s` isometries, `p` a partial isometry
with initial projection the action of `e`, and the state sent through `a` and back moved by `e`. -/
theorem chart_selfGram_state {X B E S W : BimCat F} (u : 𝟙_ (BimCat F) ⟶ X) (a : X ⟶ B) (s : B ⟶ E) (pc : E ⟶ S)
    (I : S ⟶ W) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (hI : I ≫ BimCat.adj I = 𝟙 S)
    (hpc : pc ≫ BimCat.adj pc = unitLeft e E) (hs : s ≫ BimCat.adj s = 𝟙 B) (hua : u ≫ a ≫ BimCat.adj a = e ≫ u)
    (he : e ≫ e = e) : u ≫ ((a ≫ s ≫ pc) ≫ I) ≫ BimCat.adj ((a ≫ s ≫ pc) ≫ I) = e ≫ u := by
  have h1 : ((a ≫ s ≫ pc) ≫ I) ≫ BimCat.adj ((a ≫ s ≫ pc) ≫ I) = a ≫ unitLeft e B ≫ BimCat.adj a := by
    simp only [BimCat.adj_comp_bim', Category.assoc]
    rw [reassoc_of% hI, reassoc_of% hpc, ← reassoc_of% (unitLeft_natural e s), reassoc_of% hs]
  have hl : u ≫ unitLeft e X = e ≫ u := comp_lact_of_unit u e
  rw [h1, ← reassoc_of% (unitLeft_natural e a), reassoc_of% hl, hua, ← Category.assoc, he]

/-- **The product of two states sent through the adjoint of a pair of corners and back is moved by `e`** when the
ranges of the corners are the actions of `e`. -/
theorem corner_selfGram_state {Q P B A : BimCat F} (q : 𝟙_ (BimCat F) ⟶ Q) (p : 𝟙_ (BimCat F) ⟶ P) (iB : B ⟶ Q)
    (iA : A ⟶ P) (e : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (hB : BimCat.adj iB ≫ iB = unitLeft e Q)
    (hA : BimCat.adj iA ≫ iA = unitLeft e P) (he : e ≫ e = e) :
    ((λ_ (𝟙_ (BimCat F))).inv ≫ (q ⊗ₘ p)) ≫ BimCat.adj (iB ⊗ₘ iA) ≫ BimCat.adj (BimCat.adj (iB ⊗ₘ iA)) =
      e ≫ ((λ_ (𝟙_ (BimCat F))).inv ≫ (q ⊗ₘ p)) := by
  have hq : q ≫ unitLeft e Q = e ≫ q := comp_lact_of_unit q e
  have hp : p ≫ unitLeft e P = e ≫ p := comp_lact_of_unit p e
  rw [BimCat.adj_adj_host, BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, hB, hA,
    Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hq, hp, leftUnitor_inv_tensor_comp, he]

end BimGram

/-! ### States of `W Wᵛ` cut on both sides -/

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A state cut on both sides by an idempotent closed arrow is moved by it.** -/
theorem state_cut_twoSided {Z : C} (c : 𝟙_ C ⟶ Z) (e : 𝟙_ C ⟶ 𝟙_ C) (he : e ≫ e = e) :
    c ≫ lact e Z ≫ ract e Z = e ≫ c := by
  rw [← Category.assoc, comp_lact_of_unit, Category.assoc, comp_ract_of_unit, ← Category.assoc, he]

end Generic

/-! ### The chart of the host letters sent back -/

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.ExtC Notation.JC RNatCell.Notation.SplR RNatCell.Notation.SplL RNatCell.Notation.HostR_HostL_etc

/-- **The product of the units of the two probes sent through the chart of the host letters into `W Wᵛ` and back is
moved by the position of the cell** (Lemmas 15.16 and 15.17): the corners have ranges the actions of the position, the
splittings and the inclusion of the pad are isometries, and the chart of the fine host on the pad is a partial isometry
with initial projection the action of the position. -/
theorem cellJHostChart_selfGram_unit :
    ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom)) ≫
        (cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz ≫ (cPI)) ≫
        BimCat.adj (cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw hVe hpe hVz ≫ (cPI)) =
      (eC) ≫ ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫ ((ExtC).Q.unit.hom ⊗ₘ (ExtC).P.unit.hom)) := by
  have hpos : (JC).e.hom = (eC) :=
    (cellPosE_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).trans
      (M.leftPosS_comp_rightPosS O hV (l₀, r₀))
  have hB := (JC).iB_range
  have hA := (JC).iA_range
  rw [hpos] at hB hA
  have he := cellPos_idem M O hV l₀ r₀
  have hua := corner_selfGram_state (ExtC).Q.unit.hom (ExtC).P.unit.hom (JC).iB (JC).iA (eC) hB hA he
  have hs := tensorHom_iso_bim (SplR).j (SplL).j (SplR).iso (SplL).iso
  have hpc := M.cellPadChart_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀) pLv
  have hI := BimCat.cutPairIncl_iso (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) (WL)
    (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))
  have key := chart_selfGram_state _ _ _ _ _ _ hI hpc hs hua he
  unfold cellJHostChart
  exact key

end Cell

/-! ### The laws of a chart read at the copied point pair -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY

/-- The entry at a pin of a product with the indicator of that pin. -/
theorem mul_pinIndicator_apply {Pt U : Type} [Fintype Pt] [DecidableEq Pt] (t₀ : Pt)
    (M : Matrix (Pt × U) (Pt × Unit) ℂ) (N : Matrix (Pt × Unit) (Pt × Unit) ℂ)
    (hN : ∀ s s' a b, N (s, a) (s', b) = if s = t₀ ∧ s' = t₀ then 1 else 0) (i : Pt × U) :
    (M * N) i (t₀, ()) = M i (t₀, ()) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t₀]
  · simp [hN]
  · intro s _ hs
    simp [hN, hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Gram of a reindexed matrix is the Gram of the matrix. -/
theorem submatrix_gram {m n p : Type} [Fintype m] [Fintype p] (B : Matrix m n ℂ) (e : p ≃ m) :
    (B.submatrix e id)ᴴ * B.submatrix e id = Bᴴ * B := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- **The cap `W Wᵛ → 𝟙` of the wire reads at every point pair as the coordinate pairing**
(Lemma 15.17, the reader bends):
at the point pairs `a'`, `a` and the coordinates `y` of `W`, `y'` of `Wᵛ` it reads `δ_(a,a') δ_(y,y')`. -/
theorem pairReadAll_cellCapW (a a' : oneSlotPt S) (y y' : Fin q) :
    pairReadAll Y (cellCapW Y) (a', ())
      (a, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
        (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ()))) =
      if a = a' ∧ y = y' then 1 else 0 := by
  have h := congrFun (congrFun (cellLastRead_cellCapW Y) (cellPairEquiv Y a', ()))
    (cellPairEquiv Y a, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
      (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ())))
  refine h.trans ((oneFrame_kron_apply _ (cellPairEquiv Y a') (cellPairEquiv Y a) ()
    ((y, (y', ())) : Fin q × (Fin q × Unit))).trans ?_)
  refine (congrArg (fun z => (if cellPairEquiv Y a' = cellPairEquiv Y a then (1 : ℂ) else 0) * z)
    (cellCapMat_apply (q := q) y y')).trans ?_
  by_cases ha : a = a'
  · subst ha
    by_cases hy : y = y' <;> simp [hy]
  · have hne : cellPairEquiv Y a' ≠ cellPairEquiv Y a := (cellPairEquiv Y).injective.ne (Ne.symm ha)
    simp [ha, hne]

/-- **The adjoint of the cap after the position of the cell reads as the diagonal vector at the copied point pair**:
the coevaluation of `W` moved by the position. -/
theorem pairReadAll_cellPosCup (t : oneSlotPt S) (y y' : Fin q) :
    pairReadAll Y (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y))
      (t, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
        (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ()))) (cellPairPt S, ()) =
      if t = cellPairPt S ∧ y = y' then 1 else 0 := by
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have hadj : ((AWY).adjoint (cellCapW Y)).hom ∈ (EActY).actual := (EActY).adjoint_mem hcap
  have e := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hcap
  have h1 : pairReadAll Y ((AWY).adjoint (cellCapW Y)) = (pairReadAll Y (cellCapW Y))ᴴ :=
    (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e).trans
      (Matrix.conjTranspose_submatrix _ _ _).symm
  have e2 : pairReadAll Y (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) =
      pairReadAll Y ((AWY).adjoint (cellCapW Y)) * pairReadAll Y (cellPosAW Y) :=
    pairReadAll_comp Y (cellPosAW_actual Y) hadj
  have e3 := mul_pinIndicator_apply (cellPairPt S) (pairReadAll Y ((AWY).adjoint (cellCapW Y)))
    (pairReadAll Y (cellPosAW Y)) (pairReadAll_cellPosAW Y) (t, (cellAppendEquiv Y
      (FreeMonoidalCategory.of (Sum.inl false)) (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ())))
  have e4 := congrFun (congrFun h1 (t, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
    (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ())))) (cellPairPt S, ())
  refine (congrFun (congrFun e2 _) _).trans (e3.trans (e4.trans ?_))
  refine (congrArg star (pairReadAll_cellCapW Y t (cellPairPt S) y y')).trans ?_
  by_cases ht : t = cellPairPt S <;> by_cases hy : y = y' <;> simp [ht, hy]

/-- The entry of a product of a pin-diagonal matrix with a matrix at one pin. -/
theorem pinDiag_mul_apply {Pt U V Z : Type} [Fintype Pt] [DecidableEq Pt] [Fintype U] [Fintype V] [Fintype Z]
    (M : Matrix (Pt × U) (Pt × V) ℂ) (N : Matrix (Pt × V) (Pt × Z) ℂ) (hM : PinDiagonal M) (t : Pt) (u : U) (z : Z) :
    (M * N) (t, u) (t, z) = ∑ v, M (t, u) (t, v) * N (t, v) (t, z) :=
  (congrFun (congrFun (pinDiagBlock_mul t M N hM) u) z).trans (Matrix.mul_apply)

/-- **The reading at the cell of an actual map is diagonal in the point pairs.** -/
theorem pairReadAll_pinDiagonal {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    PinDiagonal (pairReadAll Y g) :=
  fun t t' u v h => pairReadAll_diag Y hg (t, u) (t', v) h

/-- **The block at the copied point pair of the reading of a chart** `χ : H → W Wᵛ`, on the pairs of coordinates of
`W` and `Wᵛ`. -/
def chartPairBlock {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y) :
    Matrix ((Fin q × Unit) × (Fin q × Unit)) (Fine.wordTy (YB) ((CBaseY) H)) ℂ :=
  (pinDiagBlock (cellPairPt S) (pairReadAll Y χ)).submatrix (cellAppendEquiv Y (cellW Y) (cellWv Y)).symm id

/-- **The column at the copied point pair of the reading of a state** `u` of `H`. -/
def pairStateBlock {H : Detectors.Alpha.AWords (LObjY)} (u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ H) :
    Fine.wordTy (YB) ((CBaseY) H) → ℂ :=
  fun b => pairReadAll Y u (cellPairPt S, b) (cellPairPt S, ())

/-- **The unit law of a chart read at the copied point pair**: when `u χ` reads as `c` times the coevaluation of `W`
moved by the position, `X η = c δ`. -/
theorem chartPairBlock_mulVec {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ H} (hχ : χ.hom ∈ (EActY).actual) (hu : u.hom ∈ (EActY).actual)
    (c : ℂ) (hU : pairReadAll Y (u ≫ χ) = c • pairReadAll Y (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y))) :
    chartPairBlock Y χ *ᵥ pairStateBlock Y u = c • pairDiagVec (Fin q × Unit) := by
  funext p
  obtain ⟨⟨y, ⟨⟩⟩, ⟨y', ⟨⟩⟩⟩ := p
  have e2 : pairReadAll Y χ * pairReadAll Y u =
      c • pairReadAll Y (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) :=
    (pairReadAll_comp Y hu hχ).symm.trans hU
  have e1 := pinDiag_mul_apply (pairReadAll Y χ) (pairReadAll Y u) (pairReadAll_pinDiagonal Y hχ) (cellPairPt S)
    ((cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl false))
      (FreeMonoidalCategory.of (Sum.inl true))).symm ((y, ()), (y', ()))) ()
  have e5 := pairReadAll_cellPosCup Y (cellPairPt S) y y'
  have e6 : (chartPairBlock Y χ *ᵥ pairStateBlock Y u) ((y, ()), (y', ())) =
      c * (if cellPairPt S = cellPairPt S ∧ y = y' then 1 else 0) :=
    e1.symm.trans ((congrFun (congrFun e2 _) _).trans (congrArg (c * ·) e5))
  rw [e6]
  by_cases hy : y = y' <;> simp [pairDiagVec, hy]

/-- **The Gram law of a chart read at the copied point pair**: `Xᴴ X` is the block of the reading of `χ χᴴ`. -/
theorem chartPairBlock_gram {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) :
    (chartPairBlock Y χ)ᴴ * chartPairBlock Y χ =
      (1 : ℂ) • pinDiagBlock (cellPairPt S) (pairReadAll Y (χ ≫ (AWY).adjoint χ)) := by
  have e := cellLastRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hχ
  have h1 : pairReadAll Y ((AWY).adjoint χ) = (pairReadAll Y χ)ᴴ :=
    (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e).trans
      (Matrix.conjTranspose_submatrix _ _ _).symm
  have hadj : ((AWY).adjoint χ).hom ∈ (EActY).actual := (EActY).adjoint_mem hχ
  have hg := pinDiagBlock_gram (cellPairPt S) (pairReadAll Y χ) (pairReadAll_pinDiagonal Y hχ) _ rfl
  have hc := pairReadAll_comp Y hχ hadj
  have g1 := submatrix_gram (pinDiagBlock (cellPairPt S) (pairReadAll Y χ))
    (cellAppendEquiv Y (cellW Y) (cellWv Y)).symm
  refine g1.trans (hg.trans ?_)
  rw [one_smul, hc, h1]

/-- **The initial projection of a chart fixes the column of a state** at the copied point pair, when `u χ χᴴ` is `u`
moved by the position of the cell. -/
theorem chartGramBlock_mulVec {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ H} (hχ : χ.hom ∈ (EActY).actual) (hu : u.hom ∈ (EActY).actual)
    (hG : u ≫ χ ≫ (AWY).adjoint χ = cellPosAW Y ≫ u) :
    pinDiagBlock (cellPairPt S) (pairReadAll Y (χ ≫ (AWY).adjoint χ)) *ᵥ pairStateBlock Y u = pairStateBlock Y u := by
  have hadj : ((AWY).adjoint χ).hom ∈ (EActY).actual := (EActY).adjoint_mem hχ
  have hχχ : (χ ≫ (AWY).adjoint χ).hom ∈ (EActY).actual := (EActY).comp_mem hχ hadj
  have e2 : pairReadAll Y (χ ≫ (AWY).adjoint χ) * pairReadAll Y u = pairReadAll Y u * pairReadAll Y (cellPosAW Y) :=
    (pairReadAll_comp Y hu hχχ).symm.trans ((congrArg (pairReadAll Y) hG).trans
      (pairReadAll_comp Y (cellPosAW_actual Y) hu))
  funext b
  have e1 := pinDiag_mul_apply (pairReadAll Y (χ ≫ (AWY).adjoint χ)) (pairReadAll Y u)
    (pairReadAll_pinDiagonal Y hχχ) (cellPairPt S) b ()
  have e3 := mul_pinIndicator_apply (cellPairPt S) (pairReadAll Y u) (pairReadAll Y (cellPosAW Y))
    (pairReadAll_cellPosAW Y) (cellPairPt S, b)
  exact e1.symm.trans ((congrFun (congrFun e2 _) _).trans e3)

/-! ### The chart of the host letters -/

/-- **The unit of the host sent through the chart of the host letters reads as a multiple of the coevaluation of `W`
moved by the position of the cell** (for Lemma 15.17): `ι χ = h_R^(-1/2) b^(1/2) e coev`. -/
theorem hostLetterUnit_jHostChartL :
    pairReadAll Y (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) =
      (cSY) • pairReadAll Y (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) := by
  have hs : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
      (cSY) • (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom := by
    have hcut := state_cut_twoSided (Z := (ExtCY).letter false ⊗ (ExtCY).letter true)
      ((EDagY).adjoint (ExtCY).cap) (PosEY) (posE_idem Y)
    exact (hostAnchor_ext Y).trans (congrArg ((cSY) • ·) hcut)
  have hr : (AlphY).realize (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom =
      (cSY) • (AlphY).realize (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom := by
    exact (congrArg (AlphY).realize hs).trans (realize_smul_alpha (AlphY) (cSY) _)
  have hcap : (cellCapW Y).hom ∈ (EActY).actual := (ExtCY).cap_actual
  have hpc : (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (cellPosAW_actual Y) ((EActY).adjoint_mem hcap)
  have huc : (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom ∈ (EActY).actual :=
    (EActY).comp_mem hostLetterUnit_actual (jHostChartL_actual Y)
  have hcg : (cSY) • (AlphY).realize (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom ∈ (EActY).actual :=
    hr ▸ Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) huc
  have hm := cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hpc) hcg
  have e1 : (CRY) (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) =
      (CRc) ((AlphY).realize (hostLetterUnit (Y := Y) ≫ Y.jHostChartL).hom) := rfl
  have e2 : (CRY) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) =
      (CRc) ((AlphY).realize (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)).hom) := rfl
  have e3 : (CRY) (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) =
      (cSY) • (CRY) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y)) :=
    e1.trans ((congrArg (CRc) hr).trans (hm.trans (congrArg ((cSY) • ·) e2.symm)))
  exact (congrArg (fun N => N.submatrix (cellPairEquivW Y _) (cellPairEquivW Y _)) e3).trans
    (congrFun (congrFun (Matrix.submatrix_smul (cSY) ((CRY) (cellPosAW Y ≫ (AWY).adjoint (cellCapW Y))))
      (cellPairEquivW Y _)) (cellPairEquivW Y _))

include Y in
/-- The scale of the unit law of the chart of the host letters is nonzero. -/
theorem hostChartScale_ne_zero : (cSY) ≠ 0 := fun h => hostAnchor_scale_ne Y (by rw [h]; simp)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
