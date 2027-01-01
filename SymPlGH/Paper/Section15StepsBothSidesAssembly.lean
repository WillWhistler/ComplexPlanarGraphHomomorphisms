module

public import SymPlGH.Paper.Section15StepsBothSidesColumns
public import SymPlGH.Paper.Section15StepsStringPassagesProofBraid
public import SymPlGH.Paper.Section15StepsColumnsHost

/-!
# Section 15.11, Lemma 15.39 (7h): every string returning to a place is a wire that the fine classes pass

The passages `c_L` (`rowsPass`) and `c_R` (`colsPass`) of the fine classes of rows and of columns through the string
`T^c` returning to a place are realisable passages on the range of `l(p_c) r(p_c)`, with Hermitian blocks, commuting
with the two actions of the list algebra (the fine classes passing the lists by `ρ`, `ρ'`), with the common transparent
seed `w̃_T`; by the five-wire lemma they satisfy the Yang–Baxter relation with the passage of Lemma 15.26. For `V Vᵛ`
the passage of the rows is that of the host, and the unit of the host is transparent for both.

* `colsPass_hostUnit`, `rowsPass_unit`: the unit `u_E` of the host is transparent for both passages (7d);
* `bothSidesPasses`: the wire that the fine classes pass, at every string;
* `bothSidesSeedHost`: Lemma 15.39 with its seeds and host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- The cup `Ω = ∑ₓ eₓ ⊗ eₓ` of `V Vᵛ`. -/
abbrev legStrCup : strType q [true, false] → ℂ := fun t => if t.1 = t.2.1 then 1 else 0

theorem hostCupVector_eq {N : ℕ} (sort : Fin N → Bool) :
    (fun a : (shoreFamily M).Tup sort × strType q [true, false] =>
      if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then (1 : ℂ) else 0) =
      Evaluation.Frames.tensorVec (fun _ => 1) (legStrCup (q := q)) := by
  funext ⟨z, t1, t2, u⟩
  simp only [Evaluation.Frames.tensorVec, one_mul, legStrCup]
  rfl

include M in
/-- **The edge keeps the cup**: `(U ⊗ Ū) Ω = Ω`. -/
theorem edgeStr_cup : edgeStr (q := q) D [true, false] *ᵥ legStrCup (q := q) = legStrCup (q := q) := by
  have hU := (edgeLeg_unitary M (D := D) true).2
  funext ⟨i, j, u⟩
  have e := congrFun (congrFun hU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
  change (∑ x : Fin q × (Fin q × Unit), edgeStr (q := q) D [true, false] (i, j, u) x *
    (if x.1 = x.2.1 then 1 else 0)) = if i = j then 1 else 0
  rw [← e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [if_true, mul_one]
    rw [Fintype.sum_unique]
    change edgeLeg D true i x * (edgeLeg D false j x * edgeStr (q := q) D [] u default) = _
    congr 1
    have h1 : edgeStr (q := q) D [] u default = 1 := by
      change (1 : Matrix (strType q []) (strType q []) ℂ) u default = 1
      rw [Matrix.one_apply, if_pos (Subsingleton.elim _ _)]
    rw [h1, mul_one]
    rfl
  · intro y _ hy; simp [Ne.symm hy]
  · simp


theorem exchange_transparent {X Dd : Type} [Fintype X] [DecidableEq X] [Fintype Dd] [DecidableEq Dd] (v : X → ℂ) :
    Transparent (coordinateCodeExchange (D := Dd) (X := X)) v := by
  intro a b
  rw [coordinateCodeExchange_block]
  split_ifs <;> simp

variable (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M 1) (transferRangeProjC M 1 0)))

include hfinC in
/-- **The cup is transparent for the passage of the fine classes of columns through `V Vᵛ`**, cut to `B_L`: the unit
of the host of the mirror leg, carried by the edge (7d). -/
theorem stripPassC_cup : Transparent (stripPassC M [true, false]) (refBlockL M [true, false] *ᵥ legStrCup (q := q)) := by
  have hZ : Transparent (hostZPassR M) (fun _ => 1) := (host_algebraR M 1 0).2.2.2.2.1
  have hx : Transparent (listPass (outerCodeFamily _ _ M.hL M.hR) (listL 1) (hostZPassR M))
      (Evaluation.Frames.tensorVec (p1C M) (fun _ : pair.leftSupport × Fin q => (1 : ℂ))) :=
    Transparent.successive (exchange_transparent _) hZ
  have hH := stringPass_hostColumn M 1 0 hfinC Nat.one_pos
  have h1 := hx.map hH
  have hG : (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id *ᵥ
      (fun _ : pair.leftSupport × Fin q => (1 : ℂ)) = chartUnitScale (Fin q) pair.leftSupport • legStrCup (q := q) := by
    have h := (host_algebraR M 1 0).2.2.1
    funext ⟨y1, y2, u⟩
    have hy := congrFun (congrFun h (y1, y2)) ()
    rw [Matrix.mul_apply] at hy
    simp only [Fine.onesCol, Matrix.of_apply, mul_one, Matrix.smul_apply, Matrix.mul_apply, coordinateCopy,
      Carrier.onesRow, Matrix.conjTranspose_apply, star_one, Prod.mk.injEq, smul_eq_mul] at hy
    show ∑ x, hostZChartR S.charts (y1, y2) x * 1 = chartUnitScale (Fin q) pair.leftSupport * (if y1 = y2 then 1 else 0)
    simp only [mul_one]
    rw [hy]
    by_cases hyy : y1 = y2
    · subst hyy; simp
    · simp [hyy, Ne.symm hyy]
  have e1 : hostStrChartC M 1 0 *ᵥ Evaluation.Frames.tensorVec (p1C M) (fun _ : pair.leftSupport × Fin q => (1 : ℂ)) =
      chartUnitScale (Fin q) pair.leftSupport • Evaluation.Frames.tensorVec (p1C M) (legStrCup (q := q)) := by
    rw [hostStrChartC, kronecker_mulVec_tensorVec', listLeft_pR_mulVecColumn M 1 0, hG]
    funext p
    simp only [Evaluation.Frames.tensorVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  have h2 := (Transparent.of_smul M.shoreScaleR_ne h1).carry (edgeList_unitary M (listL 1) [true, false]).1
  have e2 : edgeList M (listL 1) [true, false] *ᵥ Evaluation.Frames.tensorVec (p1C M) (legStrCup (q := q)) =
      Evaluation.Frames.tensorVec (p1C M) (legStrCup (q := q)) := by
    rw [edgeList, kronecker_mulVec_tensorVec', Matrix.one_mulVec, edgeStr_cup M]
  rw [e2] at h2
  have hc := (colCut_laws M hfinC [true, false]).1
  have h3 := h2.map hc.commutesPass_proj
  have hdat := stripThetaC_data M [true, false]
  have h4 := hdat.transparent (by rw [Matrix.mulVec_mulVec, hdat.E_idem]) h3
  rw [Matrix.mulVec_mulVec, hdat.mul_E] at h4
  have e3 : stripThetaC M [true, false] *ᵥ Evaluation.Frames.tensorVec (p1C M) (legStrCup (q := q)) =
      refBlockL M [true, false] *ᵥ legStrCup (q := q) := by
    have : Evaluation.Frames.tensorVec (p1C M) (legStrCup (q := q)) = listPlaceInsC M (strType q [true, false]) *ᵥ legStrCup := by
      funext ⟨z, t⟩
      simp only [Evaluation.Frames.tensorVec, listPlaceInsC, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc]
      rw [← Finset.mul_sum, Finset.sum_eq_single t]
      · simp
      · intro t' _ h; simp [Ne.symm h]
      · simp
    rw [this, Matrix.mulVec_mulVec, stripThetaC, Matrix.mul_assoc, listPlaceInsC_iso, Matrix.mul_one]
  rwa [e3] at h4


include xfer roots conj keep positive d hfinC in
/-- **The unit of the host is transparent for the passage of the fine classes of columns** through the host cut by the
place (7d). -/
theorem colsPass_unit {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (colsPass M sort pc [true, false]) (returning (shoreKindCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) := by
  set R := returning (shoreKindCharts M) sort pc [true, false] with hRdef
  have ht : Transparent (colListPass M sort [true, false])
      (Evaluation.Frames.tensorVec pc (refBlockL M [true, false] *ᵥ legStrCup (q := q))) :=
    Transparent.successive (rhoPassR_place_transparent M sort hpc) (stripPassC_cup M hfinC)
  have ht2 := ht.map (colListPass_returning M xfer roots conj keep positive d hfinC sort hpc [true, false])
  have hdat := colsTheta_data M sort hpc [true, false]
  have h := hdat.transparent (by rw [Matrix.mulVec_mulVec, hdat.E_idem]) ht2
  rw [Matrix.mulVec_mulVec, hdat.E_idem] at h
  have e : R *ᵥ Evaluation.Frames.tensorVec pc (refBlockL M [true, false] *ᵥ legStrCup (q := q)) =
      R *ᵥ (fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) := by
    have h1 : listLeft (shoreFamily M) sort pc *ᵥ (fun _ => 1) = pc := by
      funext z
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact listLeft_rowSum sort pc z
    rw [hostCupVector_eq M sort, hRdef, returning_place_splitL M hpc [true, false], kronecker_mulVec_tensorVec',
      kronecker_mulVec_tensorVec', (listLeft_isPlace M hpc).2.2, h1, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      refBlockL_idem]
  rwa [e] at h

include xfer roots conj keep positive d in
/-- **The unit of the host is transparent for the passage of the fine classes of rows** through the host (7d). -/
theorem rowsPass_unit
    (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))
    {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (rowsPass M sort pc [true, false]) (returning (shoreKindCharts M) sort pc [true, false] *ᵥ
      fun a => if (paddedEquiv [] a.2).1 = (paddedEquiv [] a.2).2.2 then 1 else 0) := by
  have h := rowsPass_hostUnit M xfer roots conj keep positive d hfin sort hpc
  have hRu : returning (shoreKindCharts M) sort pc [true, false] *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    change returning (shoreKindCharts M) sort pc [true, false] *ᵥ (returning (shoreKindCharts M) sort pc [true, false] *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, returning_idem' M hpc]
    rfl
  intro a b
  have h' := h a b
  rw [passageBlock_mul_cut, ← Matrix.mulVec_mulVec, hRu] at h'
  exact h'

include xfer roots conj keep positive in
/-- **A wire that the fine classes pass** (Lemma 15.39): the string `T^c` returning to a place, with the passages
`c_L`, `c_R` of the fine classes of rows and of columns and the seed `w̃_T`. -/
def bothSidesPasses {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (T : List Bool) : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T :=
  have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
  have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
  { cL := rowsPass M sort pc T
    cR := colsPass M sort pc T
    realL := rowsPass_realisable M xfer roots conj keep positive d hfin sort hpc T
    realR := colsPass_realisable M xfer roots conj keep positive d hfinC sort hpc T
    onRangeL := rowsPass_onRange M xfer roots conj keep positive d hfin sort hpc T
    onRangeR := colsPass_onRange M xfer roots conj keep positive d hfinC sort hpc T
    blocks_hermL := rowsPass_herm M xfer roots conj keep positive d hfin sort hpc T
    blocks_hermR := colsPass_herm M xfer roots conj keep positive d hfinC sort hpc T
    ρL := listRhoPass (shoreFamily M) sort M.DL
    ρR := listRhoPass (shoreFamily M) sort M.DR
    actionsL := rowsPass_actions M xfer roots conj keep positive d hfin sort hpc T
    actionsR := colsPass_actions M xfer roots conj keep positive d hfinC sort hpc T
    braid := finePasses_braid M xfer conj keep d (((shoreKindCharts M).listChart sort).tensor
        ((shoreKindCharts M).legString T))
      (kindList_returning_realisable M xfer roots conj keep sort positive hpc T) (returning_herm M hpc T)
      (returning_idem' M hpc T) (rowsPass_onRange M xfer roots conj keep positive d hfin sort hpc T)
      (colsPass_onRange M xfer roots conj keep positive d hfinC sort hpc T)
      (rowsPass_realisable M xfer roots conj keep positive d hfin sort hpc T)
      (colsPass_realisable M xfer roots conj keep positive d hfinC sort hpc T)
      (stringSeedAt M sort pc T) (returning_mulVec_seed M hpc T) (stringSeedAt_ne M sort hpc T)
      (rowsPass_seed M xfer roots conj keep positive d hfin sort hpc T)
      (colsPass_seed M xfer roots conj keep positive d hfinC sort hpc T)
    seed := stringSeedAt M sort pc T
    seed_mem := returning_mulVec_seed M hpc T
    seed_ne := stringSeedAt_ne M sort hpc T
    seed_transparentL := rowsPass_seed M xfer roots conj keep positive d hfin sort hpc T
    seed_transparentR := colsPass_seed M xfer roots conj keep positive d hfinC sort hpc T }

include xfer roots conj keep positive in
/-- **Lemma 15.39 (7h), with its seeds and host**: with the lists of both coarse label wires adjoined, at every place
`c = (𝔩, 𝔯)` every string returning to the place is a wire that the fine classes pass, with the seed `w̃_T`, the lists
passed by the inverse of their passages through the fine classes, and, for `V Vᵛ`, the passage of the host and its
transparent unit. -/
theorem bothSidesSeedHost {N : ℕ} (sort : Fin N → Bool) : bothSidesSeedHost_statement M d sort := by
  intro lnum rnum hl hr a b ha hb
  cases N with
  | zero => exact lnum.elim0
  | succ N =>
    have hpc : IsPlace M sort (place _ sort lnum rnum a b) := ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩
    have hfin := transfer_finitePowerRays M xfer roots conj keep positive 0 0
    have hfinC := transfer_finitePowerRaysC M xfer roots conj keep positive 0 0
    refine ⟨fun T => bothSidesPasses M xfer roots conj keep positive d sort hpc T,
      fun T => rfl, fun T => ⟨rfl, rfl⟩, hostCutChartAt_coiso M hpc,
      rowsPass_host M xfer roots conj keep positive d hfin sort hpc,
      rowsPass_unit M xfer roots conj keep positive d hfin sort hpc,
      colsPass_unit M xfer roots conj keep positive d hfinC sort hpc⟩

end Corner

end SymPlGH.Paper.Section15Steps
