module

public import SymPlGH.Paper.Section15SecondWireDualLift
public import SymPlGH.Paper.Section15DualLegHostRows
public import SymPlGH.Paper.Section15DualLegHostHyps
public import SymPlGH.Paper.Section15DualLegLiftsRuleL3OwnPlace
public import SymPlGH.Paper.Section15StepsLiftsPsiLoopHatGen
public import SymPlGH.Paper.Section15StepsLiftsLoopHatCommGen
public import SymPlGH.Paper.Section15SecondWireConjHatRealisable
public import SymPlGH.Paper.Section15SecondWireConjHat
public import SymPlGH.Paper.Section15SecondWireLegComm
public import SymPlGH.Paper.Section15ConjBundlesWithProducts
public import SymPlGH.Paper.Section15ConjWays
public import SymPlGH.Paper.Section15ConjPairsBundle
public import SymPlGH.Paper.Section15PairsOfLoopsConjLaws
public import SymPlGH.Paper.Section15PairsOfLoopsHatGram

/-!
# Lemma 15.68 for `J′ = J̄`: the conjugate hats pass the lift carried past `V`

At the charts `K′ = dualLegCharts M` the host is `E′ = (Vᵛ V)^c` and the lift of the object of a bundle at `K′` is
`bundleLiftK'` (Lemma 15.43(iv)), with `ψ′ = (1 ⊗ placeCutV^*) R_{X,V}`. The conjugate chart `χ̄ = loopVecK'` of the
doubled wire `𝖢 = F_R F_L` in the host (Lemma 15.61 for the dual leg) has the matrices `χ̄(e_w) = y̌(w)`, the conjugate
hats, and the row sums the cup. Hence, by the host step of Lemma 15.68 for charts with the laws of the legs:

* `bundle_hostUnitaryK'`, `bundle_hostProductK'`, `bundle_hostHypsK'`: the hypotheses of Lemma 15.43(iv) at `K′` for the
  object of a bundle;
* `chartMat_loopVecK'`, `loopVecK'_rowSum`: the matrices and the row sums of `χ̄`;
* `legHs_conjHat_comm`: the conjugate hats commute with the cut of `H′ = r(p_c)(𝒩 ⊗ V)`, `y̌ᵀ = ŵ^*`
  (`conjLoopHat_transpose`) commuting with the blocks of the cut;
* `bundle_psi_conjHat`: `ψ′_a (1 ⊗ ρ(y̌(w))) = Σ_{k,w'} c_{X,𝖢}((w', a), (k, w)) ρ(y̌(w')) ψ′_k`;
* `bundle_liftReadV_conjHat`: the same for the reads, `T′_{h,x} y̌(w)ᵀ = Σ_{k,w'} c_{X,𝖢}((w', x), (k, w)) y̌(w')ᵀ T′_{h,k}`;
* `conjPairs_loopCross_apply`: for `J′ = J̄` the passage through `𝖢` is the conjugate of that of `J` ((15.conjpass));
* **`conjPairs_liftReadV_hat`**: the reads pass the action `â′` of the pairs of `J′`, the hypothesis of the product
  clause of Lemma 15.68 for `J′`.

Paper: Lemma 15.68; Lemma 15.61; Lemma 15.66; Lemma 15.43(iv); Lemma 15.17(a).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


section Hat

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The two loops of the doubled wire in the other order. -/
def loopSwapCoord (w : stringWire d (loopWord true)) : stringWire d (loopWord false) := (w.2.1, (w.1, ()))

/-- **The transpose of a conjugate hat is the hat of the other order**: `y̌(w)ᵀ = ŵ^*`, the loops exchanged. -/
theorem conjLoopHat_transpose (w : stringWire d (loopWord true)) :
    (conjLoopHat d w)ᵀ = loopHat d false (loopSwapCoord d w) := by
  have h : (conjLoopHat d w)ᵀ = (loopHat d true w)ᴴ := by
    ext i j; simp [conjLoopHat, Matrix.conjTranspose_apply]
  rw [h]
  show (fineCornerOf d true w.1 * fineCornerOf d false w.2.1)ᴴ = fineCornerOf d false w.2.1 * fineCornerOf d true w.1
  rw [Matrix.conjTranspose_mul, fineCornerOf_conjTranspose, fineCornerOf_conjTranspose]

end Hat

section Bundle

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B₀ : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The passage of the object of a bundle through the host of `K′` is unitary on the host.** -/
theorem bundle_hostUnitaryK' :
    HostUnitaryGen M (dualLegCharts M) bundleSort pc ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass []) := by
  have hk := B₀.X.cutKeepsAt xfer conj keep
    ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false, true])
  exact cutComp_unitary_at B₀.X.iso
    ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false, true]) hk

/-- **The object of a bundle passes the product of the host of `K′`.** -/
theorem bundle_hostProductK' :
    HostProductGen M (dualLegCharts M) bundleSort pc ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass []) := by
  have hk := B₀.X.cutKeepsAt xfer conj keep
    ((Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) [false, true])
  refine cutComp_hostProductK' B₀.X.iso (Corner.bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded []))
    hk (fun b => ?_)
  cases b
  · exact Corner.rowsPass_hostProductK' M xfer roots conj keep positive d bundleSort hpc
  · exact Corner.colsPass_hostProductK' M xfer roots conj keep positive d bundleSort hpc

/-- **The hypotheses of Lemma 15.43(iv) at `K′` for the object of a bundle.** -/
theorem bundle_hostHypsK' :
    HostHypsGen (dualLegCharts M) pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹)
      ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).pass []) :=
  hostHyps_of_isPlaceK' M xfer roots conj keep positive hpc (bundle_hostUnitaryK' M xfer roots conj keep positive d hpc B₀)
    (bundle_hostProductK' M xfer roots conj keep positive d hpc B₀)

/-- **The conjugate chart `χ̄` read on `V`**: the matrix of the vector `loopVecK'` of a coordinate is its conjugate
hat, `χ̄(e_w) = y̌(w)`. -/
theorem chartMat_loopVecK' (w : stringWire d (loopWord true)) :
    chartMatGen (loopVecK' M d true) w = conjLoopHat d w := by
  ext i j
  simp only [chartMatGen, Matrix.of_apply, loopVecK'_apply, conjLoopHat, Matrix.map_apply]

/-- **The row sums of the conjugate chart are the cup**. -/
theorem loopVecK'_rowSum (t : strType q (padded [])) :
    ∑ x, loopVecK' M d true t x = 1 * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0 := by
  obtain ⟨i, j, u⟩ := t
  simp only [loopVecK'_apply, one_mul]
  have h := congrFun (congrFun (sum_loopHat d true) i) j
  rw [Matrix.sum_apply] at h
  rw [← star_sum, h, Matrix.one_apply]
  show star (if i = j then (1 : ℂ) else 0) = if i = j then 1 else 0
  split_ifs <;> simp

/-- The cut of `H′ = r(p_c)(𝒩 ⊗ V)` is block diagonal in the lists, with the blocks `legBlockV`. -/
theorem adjRightV_blocks :
    adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc =
      Matrix.of fun (a b : (shoreFamily M).Tup bundleSort × strType q [true]) =>
        if a.1 = b.1 then legBlockV pc a.1 a.2 b.2 else 0 := by
  ext ⟨g, c⟩ ⟨g', c'⟩
  by_cases h : g = g'
  · subst h; simp [legBlockV]
  · simp only [Matrix.of_apply, if_neg h]
    exact adjRightV_offdiag pc h c c'

include hpc in
/-- The blocks of the cut of `H′` commute with `y̌ᵀ` on `V`, beside the lists. -/
theorem adjRightV_conjHat_comm (w : stringWire d (loopWord true)) :
    adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ vM (conjLoopHat d w)ᵀ) =
      ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ vM (conjLoopHat d w)ᵀ) *
        adjRight (shoreFamily M) bundleSort ((shoreKindCharts M).strCarrier [true]) pc := by
  have hc := legBlockV_loopHat_comm d hpc false
  rw [adjRightV_blocks M]
  ext ⟨g, c⟩ ⟨g', c'⟩
  have e := congrFun (congrFun (hc g (loopSwapCoord d w)) c) c'
  rw [← conjLoopHat_transpose] at e
  simp only [legBlockV, vM, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply] at e
  simp only [legBlockV, vM, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type, ite_mul, zero_mul, mul_ite, mul_zero, one_mul, mul_one]
  by_cases h : g = g'
  · subst h
    rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb, Ne.symm hb]) (by simp),
      Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb, Ne.symm hb]) (by simp)]
    simpa only [ite_true] using e
  · simp [h]

include hpc in
/-- **The conjugate hats commute with the cut of `H′`** (Lemma 15.68 for `J′`): `Q ρ(y̌) = ρ(y̌) Q`, the blocks of the
cut commuting with `y̌ᵀ = ŵ^*` on `V`. -/
theorem legHs_conjHat_comm (w : stringWire d (loopWord true)) :
    legHs (dualLegCharts M) bundleSort pc * vdualAct (G := (shoreFamily M).Tup bundleSort) (conjLoopHat d w) =
      vdualAct (G := (shoreFamily M).Tup bundleSort) (conjLoopHat d w) * legHs (dualLegCharts M) bundleSort pc := by
  rw [vdualAct_eq_kron]
  exact adjRightV_conjHat_comm M d hpc w

include lxfer in
/-- **The conjugate hats act on `H′` through `ψ′`, letting the doubled wire pass the object** (Lemma 15.68 for
`J′`), at the lift of a bundle at the dual leg: through the conjugate chart `χ̄ = loopVecK'` of the host `E′`,

  `ψ′_a (1 ⊗ ρ(y̌(w))) = Σ_{k, w'} c_{X,𝖢}((w', a), (k, w)) ρ(y̌(w')) ψ′_k`,

`c_{X,𝖢} = (1 ⊗ ι^*) c_{L,𝖢} (ι ⊗ 1)` the passage of the object through the doubled wire `𝖢 = F_R F_L`, `ρ` the right
action on the letter `V` of `H′`. -/
theorem bundle_psi_conjHat (w : stringWire d (loopWord true))
    (a : (bundleRangeK' M xfer roots conj keep positive d hpc B₀).Xo) :
    psiRowAtGen (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀) a *
        ((1 : Matrix (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀).L
          (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀).L ℂ) ⊗ₖ
          vdualAct (G := (shoreFamily M).Tup bundleSort) (conjLoopHat d w)) =
      ∑ k, ∑ w', passageBlock ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).crossGen (loopWord true))
          a k w' w • (vdualAct (G := (shoreFamily M).Tup bundleSort) (conjLoopHat d w') *
            psiRowAtGen (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀) k) := by
  have L := LegPlaceLaws.dualLeg M xfer roots conj keep positive bundleSort hpc
  have H := bundle_hostHypsK' M xfer roots conj keep positive d hpc B₀
  have hSH := Corner.bothSidesFP_seedHostK' M xfer roots conj keep positive d bundleSort hpc
  have htr : ∀ b, Transparent (finePassOfGen
      ((fun T => Corner.bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded T)) []) b)
      (hostUnitGen M (dualLegCharts M) bundleSort pc) := by
    intro b; cases b
    · exact hSH.2.2.2.2.1
    · exact hSH.2.2.2.2.2
  have hK := (bundleRangeK' M xfer roots conj keep positive d hpc B₀).passHost_chartHostGen lxfer xfer hpc L htr
    (loopVecK'_realisable M xfer roots conj keep positive d true) one_ne_zero (loopVecK'_rowSum M d)
  have hcut := psi_chart_forwardGen L (bundleLiftK' M xfer roots conj keep positive d lxfer hpc B₀) H
    (loopVecK' M d true) _ hK w a
  simp only [chartMat_loopVecK'] at hcut
  rw [(psiRowAt_uncutGen L _ _ (legHs_conjHat_comm M d hpc w) a).1, hcut]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [(psiRowAt_uncutGen L _ _ (legHs_conjHat_comm M d hpc w') k).2]

set_option quotPrecheck false in
set_option hygiene false in
local notation "WB" => bundlePlaceW M xfer roots conj keep positive d hpc B₀

/-- The sum over the lists of a row, read on the letter `V`. -/
def readSumV (G : Type) [Fintype G] : Matrix (Fin q) (G × strType q [true]) ℂ :=
  Matrix.of fun c r => if r.2.1 = c then 1 else 0

/-- The column of a vector `h` of the lift, read on the letter `V`. -/
def readColV {Lw : Type} [DecidableEq Lw] (h : Lw) : Matrix (Lw × strType q [true]) (Fin q) ℂ :=
  Matrix.of fun r p => if r.1 = h ∧ r.2.1 = p then 1 else 0

theorem readColV_comm {Lw : Type} [Fintype Lw] [DecidableEq Lw] (h : Lw) (A : Matrix (Fin q) (Fin q) ℂ) :
    ((1 : Matrix Lw Lw ℂ) ⊗ₖ vM A) * readColV h = readColV h * A := by
  ext ⟨h', p'⟩ p
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h' (fun b _ hb => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]) (by simp)]
  rw [← Equiv.sum_comp (letterVEquiv (q := q))]
  simp only [readColV, vM, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, letterVEquiv,
    Equiv.coe_fn_mk, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul]
  by_cases hh : h' = h
  · simp only [hh, true_and, if_true]
    refine (Finset.sum_eq_single p (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_univ p) h)).trans ?_
    refine (if_pos rfl).trans ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  · simp [hh]

theorem readSumV_comm (G : Type) [Fintype G] [DecidableEq G] (A : Matrix (Fin q) (Fin q) ℂ) :
    readSumV G * ((1 : Matrix G G ℂ) ⊗ₖ vM A) = A * readSumV G := by
  ext c ⟨g, c'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g (fun b _ hb => Finset.sum_eq_zero fun _ _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb]) (by simp)]
  rw [← Equiv.sum_comp (letterVEquiv (q := q))]
  simp only [readSumV, vM, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, letterVEquiv,
    Equiv.coe_fn_mk, mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul]
  refine (Finset.sum_eq_single c (fun b _ hb => if_neg hb) (fun h => absurd (Finset.mem_univ c) h)).trans ?_
  refine (if_pos rfl).trans ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The row of a map at a vector of the object. -/
def rowAtObj {A C Xo : Type} (F : Matrix (A × Xo) C ℂ) (a : Xo) : Matrix A C ℂ := Matrix.of fun r p => F (r, a) p

/-- A matrix of `V` beside the lists passes the free right module: `(1 ⊗ (1 ⊗ B)) freeR = freeR (1 ⊗ B)`. -/
theorem freeR_one_kron_comm {Lw : Type} [Fintype Lw] [DecidableEq Lw] (r : ((shoreFamily M).Tup bundleSort → ℂ) → Matrix Lw Lw ℂ)
    (B : Matrix (strType q [true]) (strType q [true]) ℂ) :
    ((1 : Matrix Lw Lw ℂ) ⊗ₖ ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ B)) *
        freeR (F := shoreFamily M) (strType q [true]) r =
      freeR (F := shoreFamily M) (strType q [true]) r * ((1 : Matrix Lw Lw ℂ) ⊗ₖ B) := by
  unfold freeR
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext ⟨g', y⟩ y'
  simp only [insH, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
  by_cases hg : g' = g
  · subst hg
    rw [Finset.sum_eq_single g' (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp),
      Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · have h0 : ∀ x x1, (if x = g ∧ x1 = y' then (if g' = x then B y x1 else 0) else (0 : ℂ)) = 0 := by
      intro x x1
      by_cases h1 : x = g
      · subst h1; simp [hg]
      · simp [h1]
    simp only [h0, Finset.sum_const_zero, hg, false_and, if_false]

include lxfer in
/-- **The reads of the lift past `V` pass the conjugate hats** (Lemma 15.68 for `J′`, the hypothesis `hP`):
`T′_{h,x} y̌(w)ᵀ = Σ_{k, w'} c_{X,𝖢}((w', x), (k, w)) y̌(w')ᵀ T′_{h,k}`. -/
theorem bundle_liftReadV_conjHat (h : B₀.base.Λ.L) (x : B₀.X.Xo) (w : stringWire d (loopWord true)) :
    liftReadV B₀.base WB h x * (conjLoopHat d w)ᵀ =
      ∑ k, ∑ w', passageBlock ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).crossGen (loopWord true))
          x k w' w • ((conjLoopHat d w')ᵀ * liftReadV B₀.base WB h k) := by
  set Ψ := psiV B₀.base WB with hΨ
  set LP := liftPastV B₀.base WB with hLP
  have hA : ∀ w : stringWire d (loopWord true), ∀ a : B₀.X.Xo,
      psiRowOf Ψ a * ((1 : Matrix B₀.base.Λ.L B₀.base.Λ.L ℂ) ⊗ₖ ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ vM (conjLoopHat d w)ᵀ)) =
        ∑ k, ∑ w', passageBlock ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).crossGen (loopWord true))
          a k w' w • (((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ vM (conjLoopHat d w')ᵀ) * psiRowOf Ψ k) := by
    intro w a
    have e := bundle_psi_conjHat M xfer roots conj keep positive d lxfer hpc B₀ w a
    simp only [vdualAct_eq_kron] at e
    exact e
  have hB : rowAtObj LP x * ((1 : Matrix B₀.base.Λ.L B₀.base.Λ.L ℂ) ⊗ₖ vM (conjLoopHat d w)ᵀ) =
      ∑ k, ∑ w', passageBlock ((bundleRangeK' M xfer roots conj keep positive d hpc B₀).crossGen (loopWord true))
        x k w' w • (((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ vM (conjLoopHat d w')ᵀ) * rowAtObj LP k) := by
    have hrow : ∀ a, rowAtObj LP a = psiRowOf Ψ a * freeR (F := shoreFamily M) (strType q [true]) B₀.base.Λ.bim.r := by
      intro a; rw [hLP, liftPastV_eq]; ext r c; simp only [rowAtObj, psiRowOf, Matrix.mul_apply, Matrix.of_apply]; rfl
    simp only [hrow]
    rw [Matrix.mul_assoc, ← freeR_one_kron_comm, ← Matrix.mul_assoc, hA w x, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  have hread : ∀ a, liftReadV B₀.base WB h a =
      readSumV ((shoreFamily M).Tup bundleSort) * rowAtObj LP a * readColV h := by
    intro a
    ext c p
    simp only [liftReadV, junctionBlockOf, letterVEquiv, readSumV, readColV, rowAtObj, Matrix.mul_apply,
      Matrix.of_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    symm
    rw [Finset.sum_eq_single h (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg (fun hh => hb hh.1))
      (fun hh => absurd (Finset.mem_univ h) hh)]
    rw [← Equiv.sum_comp (letterVEquiv (q := q))]
    refine (Finset.sum_eq_single p (fun b _ hb => if_neg (fun hh => hb hh.2))
      (fun hh => absurd (Finset.mem_univ p) hh)).trans ?_
    refine (if_pos ⟨rfl, rfl⟩).trans ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Equiv.sum_comp (letterVEquiv (q := q))]
    refine (Finset.sum_eq_single c (fun b _ hb => if_neg hb) (fun hh => absurd (Finset.mem_univ c) hh)).trans ?_
    exact if_pos rfl
  simp only [hread]
  rw [Matrix.mul_assoc, ← readColV_comm, ← Matrix.mul_assoc, Matrix.mul_assoc (readSumV _), hB, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, readSumV_comm]
  simp only [Matrix.mul_assoc]

end Bundle

/-! ### The conjugate member `J′ = J̄` -/

section Conj

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BJ" => pairLoopsBundle M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => conjPairsBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ιJ" => ((BJ).X.incl : Matrix (stringWire d (pairWord true)) (BJ).X.Xo ℂ)

/-- **The passage of `J′` through the doubled wire is the conjugate of that of `J`** ((15.conjpass) for the doubled
wire): `(1 ⊗ ῑ^*) c_{L,𝖢} (ῑ ⊗ 1) = conj((1 ⊗ ι^*) c_{L,𝖢} (ι ⊗ 1))`, the passage of the string of the pairs through
`𝖢` being fixed by conjugation on its part of grade zero. -/
theorem conjPairs_loopCross_apply (x k : (BC).X.Xo) (w' w : stringWire d (loopWord true)) :
    passageBlock ((bundleRangeK' M xfer roots conj keep positive d hpc BC).crossGen (loopWord true)) x k w' w =
      star ((HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
            (β := Matrix (stringWire d (pairWord true) × stringWire d (loopWord true))
              ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo) ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (loopWord true) × stringWire d (pairWord true)) ℂ)
              (β := Matrix (stringWire d (loopWord true) × stringWire d (pairWord true))
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ (ιJ)ᴴ)
              (stringCross d (pairWord true) (loopWord true)))
            (ιJ ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ))) (w', x) (k, w)) := by
  let ι : Matrix (stringWire d (pairWord true)) (BJ).X.Xo ℂ := (BJ).X.incl
  let W1 := (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)
  have hι : ιᴴ * ι = 1 := (BJ).X.iso
  have hp : ι * ιᴴ = pairLoopsProj d true := pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc
  have hp' : entryConj ι * (entryConj ι)ᴴ = pairLoopsProj d true := entryConj_proj_of hp
  have hEι : pairLoopsProj d true * entryConj ι = entryConj ι := by
    rw [← hp', Matrix.mul_assoc, entryConj_iso_of hι, Matrix.mul_one]
  have hPι : gradeZeroProj d (pairWord true) * entryConj ι = entryConj ι := by
    rw [← hEι, ← Matrix.mul_assoc, (pairLoopsProj_spec d true).2.2.1]
  have hk : (gradeZeroProj d (pairWord true) ⊗ₖ W1) * (entryConj ι ⊗ₖ W1) = entryConj ι ⊗ₖ W1 := by
    rw [← Matrix.mul_kronecker_mul, hPι, Matrix.one_mul]
  have hc := stringCrossOf_conj_gradeZero d (pairWord true) (loopWord true)
  have hcc : entryConj (stringCross d (pairWord true) (loopWord true)) * (entryConj ι ⊗ₖ W1) =
      stringCross d (pairWord true) (loopWord true) * (entryConj ι ⊗ₖ W1) := by
    rw [stringCross_eq_stringCrossOf, entryConj_stringCrossOf, ← hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * _) hc
  have hmat : (W1 ⊗ₖ (entryConj ι)ᴴ) * stringCross d (pairWord true) (loopWord true) * (entryConj ι ⊗ₖ W1) =
      entryConj ((W1 ⊗ₖ ιᴴ) * stringCross d (pairWord true) (loopWord true) * (ι ⊗ₖ W1)) := by
    rw [entryConj_mul, entryConj_mul, entryConj_kronecker, entryConj_kronecker, entryConj_one,
      entryConj_conjTranspose, Matrix.mul_assoc _ (entryConj (stringCross d _ _)), hcc, ← Matrix.mul_assoc]
  exact congrFun (congrFun hmat (w', x)) (k, w)

include lxfer in
/-- **The hypothesis `hP` for the conjugate member** (Lemma 15.68 for `J′ = J̄`): the reads of the lift past `V`
pass the action of the pairs with the conjugate hats,
`(T′_{h,x} ⊗ 1) â′(x') = Σ_{k,z,w'} conj(ι(z, x') c_J((w', x), (k, z₁))) (y̌(w')ᵀ ⊗ y̌(z₂)) (T′_{h,k} ⊗ 1)`,
`c_J = (1 ⊗ ι^*) c_{L,𝖢} (ι ⊗ 1)` the passage of `J` through the doubled wire. -/
theorem conjPairs_liftReadV_hat (h : (BC).base.Λ.L) (x x' : (BC).X.Xo) :
    (liftReadV (BC).base (bundlePlaceW M xfer roots conj keep positive d hpc BC) h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        conjHatAct d (BC).X.incl x' =
      ∑ k, ∑ z, ∑ w', star (ιJ z x' * (HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
            (β := Matrix (stringWire d (pairWord true) × stringWire d (loopWord true))
              ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo) ((BJ).X.Xo × stringWire d (loopWord true)) ℂ)
            (HMul.hMul (α := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
              (stringWire d (loopWord true) × stringWire d (pairWord true)) ℂ)
              (β := Matrix (stringWire d (loopWord true) × stringWire d (pairWord true))
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              (γ := Matrix (stringWire d (loopWord true) × (BJ).X.Xo)
                (stringWire d (pairWord true) × stringWire d (loopWord true)) ℂ)
              ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ (ιJ)ᴴ)
              (stringCross d (pairWord true) (loopWord true)))
            (ιJ ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ))) (w', x) (k, (pairSplit d true z).1)) •
        (((conjLoopHat d w')ᵀ ⊗ₖ conjLoopHat d (pairSplit d true z).2) *
          (liftReadV (BC).base (bundlePlaceW M xfer roots conj keep positive d hpc BC) h k ⊗ₖ
            (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  have hT := bundle_liftReadV_conjHat M xfer roots conj keep positive d lxfer hpc BC h x
  rw [conjHatAct_eq_coord_sum, Matrix.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsk : ∀ {ι : Type} (t : Finset ι) (f : ι → Matrix (Fin q) (Fin q) ℂ) (B : Matrix (Fin q) (Fin q) ℂ),
      (∑ i ∈ t, f i) ⊗ₖ B = ∑ i ∈ t, (f i ⊗ₖ B) := by
    intro ι t f B; ext i j; simp [Matrix.sum_apply, Finset.sum_mul]
  have hinc : (BC).X.incl a x' = star (ιJ a x') := rfl
  rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hT, hsk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Matrix.smul_kronecker, smul_smul, conjPairs_loopCross_apply, hinc, star_mul',
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Conj

end SymPlGH.Paper.Section15Steps
