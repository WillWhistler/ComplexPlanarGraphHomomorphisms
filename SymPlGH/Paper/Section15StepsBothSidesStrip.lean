module

public import SymPlGH.Paper.Section15StepsStringPassagesProofAssembly
public import SymPlGH.Paper.Section15StepsStringPassagesProofCoarseHom
public import SymPlGH.Paper.Section15StepsStringPassagesProofHost

/-!
# Section 15.11, Lemma 15.39 (7h): the passage through a string without lists

With one number of the coarse classes of columns, `𝒩 = ℂ^{csup}` and the place `p = e_{csup}` is a single tuple; the
string `T^p` returning to it is `p ⊗ B_R T`, `B_R` the diagonal block of the passage of the coarse classes of
columns at the reference class (`refBlock`). Carried across `Θ_T = B_R J^*`, `J : x ↦ p ⊗ x`, the passage `c_T` of
Lemma 15.38 becomes a passage `u_T` of the fine classes of rows through `T` itself, on the range of `B_R`, realisable,
with the transparent seed `w̃_T`; it is a map of carriers for both coarse label wires, and for `V Vᵛ` it is the
passage `c_Z` of the host read through the chart `G_L`.

* `stripTheta`, `stripTheta_data`, `stripPass`;
* `stripPass_onRange`, `stripPass_seed`, `stripPass_realisable`, `stripPass_hom`, `stripPass_host`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass

/-- The tuple of one number at the reference class. -/
abbrev refTup : ListTup M 1 := fun _ => refC M

theorem refTup_iff (z : ListTup M 1) : (z 0 = refC M) ↔ z = refTup M :=
  ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h, fun h => by rw [h]⟩

theorem p1_apply (z : ListTup M 1) : p1 z = if z = refTup M then 1 else 0 := by
  change (if z 0 = refC M then (1 : ℂ) else 0) = _
  by_cases h : z = refTup M
  · rw [if_pos ((refTup_iff M z).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((refTup_iff M z).1 h')), if_neg h]

theorem listPlaceIns_iso (X : Type) [Fintype X] [DecidableEq X] :
    (listPlaceIns M 0 0 X)ᴴ * listPlaceIns M 0 0 X = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (refTup M)]
  · simp [listPlaceIns, p1_apply, Matrix.one_apply, eq_comm]
  · intro z _ hz; simp [listPlaceIns, p1_apply, hz]
  · simp

/-- **The string returning to the place at one number** is `p ⊗ B_R`: `l(p) r(p) = J B_R J^*`. -/
theorem returning_one (T : List Bool) :
    returning (shoreKindCharts M) (listR 1) p1 T =
      listPlaceIns M 0 0 (strType q T) * refBlock M T * (listPlaceIns M 0 0 (strType q T))ᴴ := by
  have h := returnProj_place (F := shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) 0 (refC M) M.flipsR
  change returnProj (shoreFamily M) (listR 1) ((shoreKindCharts M).strCarrier T) p1 = _
  rw [h, listLeft_pR M 1 0]
  ext ⟨z, t⟩ ⟨z', t'⟩
  have rhs : (listPlaceIns M 0 0 (strType q T) * refBlock M T * (listPlaceIns M 0 0 (strType q T))ᴴ) (z, t) (z', t') =
      p1 z * p1 z' * refBlock M T t t' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, listPlaceIns, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, p1_apply, apply_ite star, star_one, star_zero]
  rw [rhs, p1_apply, p1_apply]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply]
  have key := refTup_iff M
  split_ifs with h1 h2 h3 h4 <;> simp_all [refBlock] <;> exact absurd ((key _).1 h2) (by assumption)

/-- **The map `Θ_T = B_R J^*`** from the string returning to the place to the string itself. -/
abbrev stripTheta (T : List Bool) : Matrix (strType q T) (ListTup M 1 × strType q T) ℂ :=
  refBlock M T * (listPlaceIns M 0 0 (strType q T))ᴴ

theorem stripTheta_data (T : List Bool) :
    ThetaData 1 (stripTheta M T) (refBlock M T) (returning (shoreKindCharts M) (listR 1) p1 T)
      (returning (shoreKindCharts M) (listR 1) p1 T) := by
  have hJ := listPlaceIns_iso M (strType q T)
  have hB := refBlock_herm M T
  have hB2 := refBlock_idem M T
  have hR := returning_one M T
  have hRh : (returning (shoreKindCharts M) (listR 1) p1 T)ᴴ = returning (shoreKindCharts M) (listR 1) p1 T := by
    rw [hR, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB, Matrix.mul_assoc]
  have hRR : returning (shoreKindCharts M) (listR 1) p1 T * returning (shoreKindCharts M) (listR 1) p1 T =
      returning (shoreKindCharts M) (listR 1) p1 T := by
    rw [hR]
    calc listPlaceIns M 0 0 (strType q T) * refBlock M T * (listPlaceIns M 0 0 (strType q T))ᴴ *
          (listPlaceIns M 0 0 (strType q T) * refBlock M T * (listPlaceIns M 0 0 (strType q T))ᴴ)
        = listPlaceIns M 0 0 (strType q T) * (refBlock M T * ((listPlaceIns M 0 0 (strType q T))ᴴ *
            listPlaceIns M 0 0 (strType q T)) * refBlock M T) * (listPlaceIns M 0 0 (strType q T))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one, hB2, Matrix.mul_assoc]
  refine ⟨one_ne_zero, star_one ℂ, ?_, ?_, hB, hB2, hRh, hRR, hRh, hRR⟩
  · rw [one_smul, stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (listPlaceIns M 0 0 (strType q T)), hJ, Matrix.one_mul, hB2]
  · rw [one_smul, stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, hB, hR, Matrix.mul_assoc,
      ← Matrix.mul_assoc (refBlock M T), hB2, Matrix.mul_assoc]

/-- **The passage `u_T` of the fine classes of rows through the string `T`**, without lists. -/
def stripPass (T : List Bool) : Matrix (strType q T × pair.rightSupport) (pair.rightSupport × strType q T) ℂ :=
  thetaPass 1 (stripTheta M T) (stringPass M 1 0 T)

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))
include hfin

theorem stripPass_onRange (T : List Bool) : PassageOnRange (refBlock M T) (stripPass M T) := by
  have h := stringPass_onRange M 1 0 hfin Nat.one_pos T
  exact (stripTheta_data M T).onRange h h.commutesPass_proj

theorem stripPass_commutes (T : List Bool) :
    CommutesPass (stringPass M 1 0 T) (stripPass M T) (stripTheta M T) := by
  have h := stringPass_onRange M 1 0 hfin Nat.one_pos T
  exact (stripTheta_data M T).commutes h.commutesPass_proj

omit hfin in
theorem stringSeed_one (T : List Bool) :
    stringSeed M 1 0 T = listPlaceIns M 0 0 (strType q T) *ᵥ strSeed M T := by
  funext ⟨z, t⟩
  simp only [stringSeed, listPlaceIns, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_eq_single t]
  · simp
  · intro t' _ h; simp [Ne.symm h]
  · simp

theorem stripPass_seed (T : List Bool) : Transparent (stripPass M T) (strSeed M T) := by
  have hs := stringPass_seeds M 1 0 hfin Nat.one_pos T
  have t := (stripTheta_data M T).transparent hs.1 hs.2.2
  have e : stripTheta M T *ᵥ stringSeed M 1 0 T = strSeed M T := by
    rw [stringSeed_one, Matrix.mulVec_mulVec, stripTheta, Matrix.mul_assoc, listPlaceIns_iso, Matrix.mul_one,
      refBlock_seed]
  rwa [e] at t

include xfer roots conj keep positive in
/-- **The passage `u_T` is realisable**, in the form of 7g (i). -/
theorem stripPass_realisable (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) :
    (((shoreKindCharts M).legString T).tensor (fineRowsWord M d)).Realisable
      ((fineRowsWord M d).tensor ((shoreKindCharts M).legString T)) (stripPass M T)ᴴ := by
  have hc := stringPass_realisable M xfer roots conj keep positive d 0 0 T
  have hJ := listPlaceIns_adjoint_realisable M xfer roots conj keep positive 0 0 ((shoreKindCharts M).legString T)
    (legString_wire (M := M) C positive T)
  have hB : ((shoreKindCharts M).legString T).Realisable ((shoreKindCharts M).legString T) (refBlock M T) :=
    refBlock_mem M xfer roots conj keep positive T
  have hΘ := hJ.comp hB
  have h := WordChart.Realisable.sandwich (fineWireL_wire xfer d) hΘ (hΘ.adjoint C conj keep) hc
  have e : stripPass M T = (stripTheta M T ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
      stringPass M 1 0 T * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ (stripTheta M T)ᴴ) := by
    rw [stripPass, thetaPass, inv_one, one_smul]
  rw [e]
  exact h.adjoint C conj keep

include xfer roots conj keep positive in
/-- **The passage `u_T` is a map of carriers** for both coarse label wires. -/
theorem stripPass_hom (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
    (T : List Bool) :
    CodeFamily.Carrier.Hom (M.DL.tensor ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor M.DL) (stripPass M T) :=
  stringPass_hom M xfer roots conj keep positive d T (stripPass M T) (stripPass_onRange M hfin T)
    (stripPass_realisable M xfer roots conj keep positive hfin d T) (stripPass_seed M hfin T)

/-- The chart of the host in the coordinates of the string `V Vᵛ`. -/
abbrev hostChartStr (_M : pair.ShoreMatrices C finite S.charts) : Matrix (strType q [true, false]) (pair.rightSupport × Fin q) ℂ :=
  (hostZChart S.charts).submatrix (hostStrEquiv (q := q)) id

omit hfin in
theorem hostStrChart_one_ins :
    hostStrChart M 1 0 * listPlaceIns M 0 0 (pair.rightSupport × Fin q) =
      listPlaceIns M 0 0 (strType q [true, false]) * hostChartStr M := by
  ext ⟨z, t⟩ w
  have hp := congrFun (listLeft_pR_mulVec M 1 0) z
  simp only [Matrix.mulVec, dotProduct] at hp
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hostStrChart, kroneckerMap_apply, listPlaceIns, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← hp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- **For `V Vᵛ` the passage `u` is the passage `c_Z` of the host**, read through the chart `G_L`. -/
theorem stripPass_host :
    stripPass M [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostChartStr M) =
      (hostChartStr M ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) * hostZPass M := by
  have hc := stripPass_commutes M hfin [true, false]
  have hh := stringPass_host M 1 0 hfin Nat.one_pos
  unfold CommutesPass at hc
  unfold StringPassagesHost at hh
  have hR := returning_hostStrChart M 1 0
  rw [returning_one] at hR
  have hJ := listPlaceIns_iso M (strType q [true, false])
  have hG : stripTheta M [true, false] * hostStrChart M 1 0 * listPlaceIns M 0 0 (pair.rightSupport × Fin q) =
      hostChartStr M := by
    have e1 : stripTheta M [true, false] * hostStrChart M 1 0 =
        (listPlaceIns M 0 0 (strType q [true, false]))ᴴ * hostStrChart M 1 0 := by
      calc stripTheta M [true, false] * hostStrChart M 1 0
          = (listPlaceIns M 0 0 (strType q [true, false]))ᴴ *
              (listPlaceIns M 0 0 (strType q [true, false]) * refBlock M [true, false] *
                (listPlaceIns M 0 0 (strType q [true, false]))ᴴ * hostStrChart M 1 0) := by
            simp only [stripTheta, ← Matrix.mul_assoc]
            rw [hJ, Matrix.one_mul]
        _ = _ := by rw [hR]
    rw [e1, Matrix.mul_assoc, hostStrChart_one_ins, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hZ : listPass (outerCodeFamily _ _ M.hL M.hR) (listR 1) (hostZPass M) *
      ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ listPlaceIns M 0 0 (pair.rightSupport × Fin q)) =
      (listPlaceIns M 0 0 (pair.rightSupport × Fin q) ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        hostZPass M := by
    have : CommutesPass (hostZPass M) (listPass (outerCodeFamily _ _ M.hL M.hR) (listR 1) (hostZPass M))
        (listPlaceIns M 0 0 (pair.rightSupport × Fin q)) := by
      rw [commutesPass_iff_block]
      intro a b
      rw [passageBlock_listPass]
      ext ⟨z, x⟩ y
      simp only [Matrix.mul_apply, kroneckerMap_apply, listPlaceIns, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
      ring
    exact this
  calc stripPass M [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostChartStr M)
      = stripPass M [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ stripTheta M [true, false]) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChart M 1 0) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ listPlaceIns M 0 0 (pair.rightSupport × Fin q)) := by
        rw [← hG, ← oneKron_mul_oneKron, ← oneKron_mul_oneKron]; simp only [Matrix.mul_assoc]
    _ = (stripTheta M [true, false] ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (stringPass M 1 0 [true, false] * ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ hostStrChart M 1 0)) *
          ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ listPlaceIns M 0 0 (pair.rightSupport × Fin q)) := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = (stripTheta M [true, false] ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (hostStrChart M 1 0 ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
          (listPass (outerCodeFamily _ _ M.hL M.hR) (listR 1) (hostZPass M) *
            ((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ listPlaceIns M 0 0 (pair.rightSupport × Fin q))) := by
        rw [hh]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hZ, ← Matrix.mul_assoc, kronOne_mul_kronOne, kronOne_mul_kronOne, hG]

end Corner

end SymPlGH.Paper.Section15Steps
