module

public import SymPlGH.Paper.Section15StepsBothSidesColumnHom
public import SymPlGH.Paper.Section15StepsBothSidesRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnAssembly
public import SymPlGH.Paper.Section15StepsColumnsEdgeCharts

/-!
# Section 15.11, Lemma 15.39 (7h): the passage of the fine classes of columns through a string without lists

With one number of the coarse classes of rows, the place `p = e_{rsup}` is a single tuple and the string `T^p`
returning to it is `p ⊗ B_L T`, `B_L` the diagonal block of the passage of the coarse classes of rows at their reference
class. The passage of the fine classes of columns through the mirror string returning to `p` (7g on the other side),
carried by the edge to `𝒩 ⊗ T` and then across `Θ_T = B_L J^*`, `J : x ↦ p ⊗ x`, becomes a passage `u'_T` of the fine
classes of columns through `T` itself, on the range of `B_L`, realisable, with the transparent seed `w̃_T`, and a map
of carriers for both coarse label wires.

* `colCut`: the carried passage on `𝒩 ⊗ T`; `colCut_onRange`, `colCut_seed`, `colCut_realisable`;
* `stripThetaC`, `stripThetaC_data`, `stripPassC`;
* `stripPassC_onRange`, `stripPassC_seed`, `stripPassC_realisable`, `stripPassC_hom`.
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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

namespace Corner

/-- The place of one number of the coarse classes of rows at the reference class. -/
abbrev p1C : ListTupC M 1 → ℂ := placeOne (shoreFamily M) (listL 1) 0 S.charts.left.referenceClass

/-- The tuple of one number at the reference class of rows. -/
abbrev refTupC : ListTupC M 1 := fun _ => refCC M

theorem refTupC_iff (z : ListTupC M 1) : (z 0 = refCC M) ↔ z = refTupC M :=
  ⟨fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h, fun h => by rw [h]⟩

theorem p1C_apply (z : ListTupC M 1) : p1C M z = if z = refTupC M then 1 else 0 := by
  change (if z 0 = refCC M then (1 : ℂ) else 0) = _
  by_cases h : z = refTupC M
  · rw [if_pos ((refTupC_iff M z).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((refTupC_iff M z).1 h')), if_neg h]

/-- **The insertion of the place of one number of rows**, `x ↦ p ⊗ x`. -/
def listPlaceInsC (X : Type) [DecidableEq X] : Matrix (ListTupC M 1 × X) X ℂ :=
  Matrix.of fun z x => p1C M z.1 * if z.2 = x then 1 else 0

theorem listPlaceInsC_iso (X : Type) [Fintype X] [DecidableEq X] :
    (listPlaceInsC M X)ᴴ * listPlaceInsC M X = 1 := by
  ext x x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (refTupC M)]
  · simp [listPlaceInsC, p1C_apply, Matrix.one_apply, eq_comm]
  · intro z _ hz; simp [listPlaceInsC, p1C_apply, hz]
  · simp

/-- **The string returning to the place at one number of rows** is `p ⊗ B_L`. -/
theorem returning_oneC (T : List Bool) :
    returning (shoreKindCharts M) (listL 1) (p1C M) T =
      listPlaceInsC M (strType q T) * refBlockL M T * (listPlaceInsC M (strType q T))ᴴ := by
  have h := returnProj_place (F := shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) 0 (refCC M) M.flipsL
  change returnProj (shoreFamily M) (listL 1) ((shoreKindCharts M).strCarrier T) (p1C M) = _
  rw [h, listLeft_pRColumn M 1 0]
  ext ⟨z, t⟩ ⟨z', t'⟩
  have rhs : (listPlaceInsC M (strType q T) * refBlockL M T * (listPlaceInsC M (strType q T))ᴴ) (z, t) (z', t') =
      p1C M z * p1C M z' * refBlockL M T t t' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, listPlaceInsC, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, p1C_apply, apply_ite star, star_one, star_zero]
  rw [rhs, p1C_apply, p1C_apply]
  simp only [kroneckerMap_apply, Matrix.diagonal_apply]
  have key := refTupC_iff M
  split_ifs with h1 h2 h3 h4 <;> simp_all [refBlockL] <;> exact absurd ((key _).1 h2) (by assumption)


include xfer roots in
/-- **The insertion of the place of one number of rows is realisable**, from `X` to `𝒩 ⊗ X`. -/
theorem listPlaceInsC_realisable {X : Type} [Fintype X] [DecidableEq X]
    (H : WordChart (FramedCyclicPresentation.localPalette D period) X) (hH : H.Realisable H 1) :
    H.Realisable (((shoreKindCharts M).listChart (listL 1)).tensor H) (listPlaceInsC M X) := by
  have hp := kindList_slotPoint_realisable M xfer roots (N := 0) (listL 1) 0 (refCC M) (Or.inl ⟨rfl, HEq.rfl⟩)
  refine (hH.unitLeft.comp (hp.tensor hH)).of_eq ?_
  ext ⟨z, x⟩ x'
  simp [listPlaceInsC, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

variable (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

/-- **The passage of the fine classes of columns through `𝒩 ⊗ T` at one number of rows**: the passage through the
mirror string returning to the place (7g on the other side), carried by the edge. -/
def colCut (T : List Bool) :
    Matrix ((ListTupC M 1 × strType q T) × pair.leftSupport) (pair.leftSupport × (ListTupC M 1 × strType q T)) ℂ :=
  carryPass (edgeList M (listL 1) T) (stringPassColumn M 1 0 T)

variable (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M 1) (transferRangeProjC M 1 0)))

include hfinC in
theorem colCut_laws (T : List Bool) :
    PassageOnRange (returning (shoreKindCharts M) (listL 1) (p1C M) T) (colCut M T) ∧
      returning (shoreKindCharts M) (listL 1) (p1C M) T *ᵥ stringSeedAt M (listL 1) (p1C M) T =
        stringSeedAt M (listL 1) (p1C M) T ∧
      stringSeedAt M (listL 1) (p1C M) T ≠ 0 ∧ Transparent (colCut M T) (stringSeedAt M (listL 1) (p1C M) T) := by
  have hc := stringPass_onRangeColumn M 1 0 hfinC Nat.one_pos T
  have hs := stringPass_seedsColumn M 1 0 hfinC Nat.one_pos T
  change PassageOnRange (returnProj _ (listL 1) ((mirrorKindCharts M).strCarrier T) (p1C M)) _ at hc
  change returnProj _ (listL 1) ((mirrorKindCharts M).strCarrier T) (p1C M) *ᵥ mirrorSeedAt M (listL 1) (p1C M) T =
      mirrorSeedAt M (listL 1) (p1C M) T ∧ mirrorSeedAt M (listL 1) (p1C M) T ≠ 0 ∧
      Transparent (stringPassColumn M 1 0 T) (mirrorSeedAt M (listL 1) (p1C M) T) at hs
  rw [mirror_strCarrier] at hc hs
  exact columnPass_of_mirror M (listL 1) (p1C M) T hc hs.1 hs.2.1 hs.2.2

/-- **The map `Θ_T = B_L J^*`** from the string returning to the place to the string itself. -/
abbrev stripThetaC (T : List Bool) : Matrix (strType q T) (ListTupC M 1 × strType q T) ℂ :=
  refBlockL M T * (listPlaceInsC M (strType q T))ᴴ

theorem stripThetaC_data (T : List Bool) :
    ThetaData 1 (stripThetaC M T) (refBlockL M T) (returning (shoreKindCharts M) (listL 1) (p1C M) T)
      (returning (shoreKindCharts M) (listL 1) (p1C M) T) := by
  have hJ := listPlaceInsC_iso M (strType q T)
  have hB := refBlockL_herm M T
  have hB2 := refBlockL_idem M T
  have hR := returning_oneC M T
  have hRh : (returning (shoreKindCharts M) (listL 1) (p1C M) T)ᴴ = returning (shoreKindCharts M) (listL 1) (p1C M) T := by
    rw [hR, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB, Matrix.mul_assoc]
  have hRR : returning (shoreKindCharts M) (listL 1) (p1C M) T * returning (shoreKindCharts M) (listL 1) (p1C M) T =
      returning (shoreKindCharts M) (listL 1) (p1C M) T := by
    rw [hR]
    calc listPlaceInsC M (strType q T) * refBlockL M T * (listPlaceInsC M (strType q T))ᴴ *
          (listPlaceInsC M (strType q T) * refBlockL M T * (listPlaceInsC M (strType q T))ᴴ)
        = listPlaceInsC M (strType q T) * (refBlockL M T * ((listPlaceInsC M (strType q T))ᴴ *
            listPlaceInsC M (strType q T)) * refBlockL M T) * (listPlaceInsC M (strType q T))ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, Matrix.mul_one, hB2, Matrix.mul_assoc]
  refine ⟨one_ne_zero, star_one ℂ, ?_, ?_, hB, hB2, hRh, hRR, hRh, hRR⟩
  · rw [one_smul, stripThetaC, conjTranspose_mul, conjTranspose_conjTranspose, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (listPlaceInsC M (strType q T)), hJ, Matrix.one_mul, hB2]
  · rw [one_smul, stripThetaC, conjTranspose_mul, conjTranspose_conjTranspose, hB, hR, Matrix.mul_assoc,
      ← Matrix.mul_assoc (refBlockL M T), hB2, Matrix.mul_assoc]

/-- **The passage `u'_T` of the fine classes of columns through the string `T`**, without lists. -/
def stripPassC (T : List Bool) :
    Matrix (strType q T × pair.leftSupport) (pair.leftSupport × strType q T) ℂ :=
  thetaPass 1 (stripThetaC M T) (colCut M T)

include hfinC

theorem stripPassC_onRange (T : List Bool) : PassageOnRange (refBlockL M T) (stripPassC M T) := by
  have h := (colCut_laws M hfinC T).1
  exact (stripThetaC_data M T).onRange h h.commutesPass_proj

omit hfinC in
theorem stringSeedAt_oneC (T : List Bool) :
    stringSeedAt M (listL 1) (p1C M) T = listPlaceInsC M (strType q T) *ᵥ strSeed M T := by
  funext ⟨z, t⟩
  simp only [stringSeedAt, listPlaceInsC, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_eq_single t]
  · simp
  · intro t' _ h; simp [Ne.symm h]
  · simp

theorem stripPassC_seed (T : List Bool) : Transparent (stripPassC M T) (strSeed M T) := by
  have hs := colCut_laws M hfinC T
  have t := (stripThetaC_data M T).transparent hs.2.1 hs.2.2.2
  have e : stripThetaC M T *ᵥ stringSeedAt M (listL 1) (p1C M) T = strSeed M T := by
    rw [stringSeedAt_oneC, Matrix.mulVec_mulVec, stripThetaC, Matrix.mul_assoc, listPlaceInsC_iso, Matrix.mul_one,
      refBlockL_seed]
  rwa [e] at t

omit hfinC in
include xfer roots conj keep positive in
/-- **The passage `u'_T` is realisable**, in the form of 7g (i). -/
theorem stripPassC_realisable (T : List Bool) :
    (((shoreKindCharts M).legString T).tensor (shoreFineWires M d).wordR).Realisable
      ((shoreFineWires M d).wordR.tensor ((shoreKindCharts M).legString T)) (stripPassC M T)ᴴ := by
  have hc := carryPass_realisable M C positive conj keep xfer d (listL 1) T
    (stringPass_adjoint_realisableColumn M xfer roots conj keep positive d 0 0 T)
  have hJ := listPlaceInsC_realisable M xfer roots ((shoreKindCharts M).legString T)
    (legString_wire (M := M) C positive T)
  have hJa := hJ.adjoint C conj keep
  have hB : ((shoreKindCharts M).legString T).Realisable ((shoreKindCharts M).legString T) (refBlockL M T) :=
    refBlockL_mem M xfer roots conj keep positive T
  have hΘ := hJa.comp hB
  have hΘa := hΘ.adjoint C conj keep
  have hD := fineWireR_wire xfer d
  have h := ((hΘa.tensor hD).comp hc).comp (hD.tensor hΘ)
  have e : (stripPassC M T)ᴴ = ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ stripThetaC M T) *
      ((colCut M T)ᴴ * ((stripThetaC M T)ᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ))) := by
    rw [stripPassC, (stripThetaC_data M T).thetaPass_adj (colCut M T), inv_one, one_smul, Matrix.mul_assoc]
  convert h using 1
  exact e

include xfer roots conj keep positive d in
/-- **The passage `u'_T` is a map of carriers** for both coarse label wires. -/
theorem stripPassC_hom (T : List Bool) :
    CodeFamily.Carrier.Hom (M.DR.tensor ((shoreKindCharts M).strCarrier T))
      (((shoreKindCharts M).strCarrier T).tensor M.DR) (stripPassC M T) :=
  colStringPass_hom M xfer roots conj keep positive d T (stripPassC M T) (stripPassC_onRange M hfinC T)
    (stripPassC_realisable M xfer roots conj keep positive d T) (stripPassC_seed M hfinC T)

end Corner

end SymPlGH.Paper.Section15Steps
