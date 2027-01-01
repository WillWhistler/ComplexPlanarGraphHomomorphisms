module

public import SymPlGH.Paper.Section15StepsBothSidesRowsContraction
public import SymPlGH.Paper.Section15StepsStringPassagesProofJunction

/-!
# Section 15.11, Lemma 15.38 (7g) for the passages of the fine classes of rows of Lemma 15.39

A junction at the place for the passage `c_L` through the strings returning to a place of a list of any sort, from the
junction at the place for the passages at one number of the coarse classes of columns (Lemma 15.38): stripped of the
single list coordinate, the concatenation cut by the place is `B_{T T'} (B_T ⊗ B_{T'})` on the strings themselves; the
concatenation with lists of any sort commutes with the passages `ρ` and `u`, and the cuts by the place absorb the
blocks `B`.

* `returning_junctionCut_idem`, `returning_junctionCut_place`: the concatenation cut by the place at the junction lands
  in `(T T')^c`;
* `strip_junction`: at one number, the concatenation cut by the place, stripped of the list coordinate;
* `rowsPass_junction`: the junction at the place for `c_L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section PlaceCut

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts)

namespace Corner

/-- **The concatenation cut by an idempotent at the junction lands in the string returning to it**:
`R_{T T'} ε (R_T ⊗ R_{T'}) = ε (R_T ⊗ R_{T'})` when `p p = p`. -/
theorem returning_junctionCut_idem {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (T T' : List Bool) :
    returning (shoreKindCharts M) sort pc (T ++ T') * (strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) =
      strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') := by
  have hL : ∀ S : List Bool, adjLeft (Y := strType q S) (shoreFamily M) sort pc *
      returning (shoreKindCharts M) sort pc S = returning (shoreKindCharts M) sort pc S := by
    intro S
    unfold returning returnProj
    rw [← Matrix.mul_assoc, ← adjLeft_mul, hp]
  have hR : ∀ S : List Bool, adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier S) pc *
      returning (shoreKindCharts M) sort pc S = returning (shoreKindCharts M) sort pc S := by
    intro S
    unfold returning returnProj
    rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, ← adjRight_mul, hp]
  have cL := strConcat_adjLeft (K := shoreKindCharts M) (sort := sort) T T' pc
  have cR := strConcat_adjRight (shoreKindCharts M) sort T T' pc
  have hT : returning (shoreKindCharts M) sort pc (T ++ T') =
      adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) pc :=
    rfl
  rw [hT]
  calc adjLeft (shoreFamily M) sort pc * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) pc *
        (strConcat (shoreKindCharts M) sort T T' *
          (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T'))
      = adjLeft (shoreFamily M) sort pc * (adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier (T ++ T')) pc *
          strConcat (shoreKindCharts M) sort T T') *
          (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') := by
        simp only [Matrix.mul_assoc]
    _ = (adjLeft (shoreFamily M) sort pc * strConcat (shoreKindCharts M) sort T T') *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') pc) *
          (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') := by
        rw [← cR]; simp only [Matrix.mul_assoc]
    _ = strConcat (shoreKindCharts M) sort T T' * ((adjLeft (shoreFamily M) sort pc ⊗ₖ (1 : Matrix _ _ ℂ)) *
          ((1 : Matrix _ _ ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T') pc) *
          (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) := by
        rw [← cL]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hL, hR]

/-- **The concatenation cut by a place at the junction lands in the string returning to the place**. -/
theorem returning_junctionCut_place {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) (T T' : List Bool) :
    returning (shoreKindCharts M) sort pc (T ++ T') * (strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) =
      strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') :=
  returning_junctionCut_idem M sort (isPlace_letterFacts M sort pc hpc).1 T T'

end Corner

end PlaceCut


section RowsJunction

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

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
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))

namespace Corner

/-- **At one number, the concatenation cut by the place, stripped of the list coordinate**:
`Θ_{T T'} ε (R_T ⊗ R_{T'}) (Θ_T^* ⊗ Θ_{T'}^*) = B_{T T'} (B_T ⊗ B_{T'})` on the strings. -/
theorem strip_junction (T T' : List Bool) :
    stripTheta M (T ++ T') * (strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) T ⊗ₖ
          returning (shoreKindCharts M) (listR 1) (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) T')) *
        ((stripTheta M T)ᴴ ⊗ₖ (stripTheta M T')ᴴ) =
      refBlock M (T ++ T') * (appendCore (q := q) T T' (T ++ T') rfl * (refBlock M T ⊗ₖ refBlock M T')) := by
  set p1 := placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass with hp1
  have iX := listPlaceIns_iso M (strType q T)
  have iY := listPlaceIns_iso M (strType q T')
  have iU := listPlaceIns_iso M (strType q (T ++ T'))
  have rX : returning (shoreKindCharts M) (listR 1) p1 T * ((listPlaceIns M 0 0 (strType q T)) * refBlock M T) =
      (listPlaceIns M 0 0 (strType q T)) * refBlock M T := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q T))ᴴ, iX,
      Matrix.one_mul, refBlock_idem]
  have rY : returning (shoreKindCharts M) (listR 1) p1 T' * ((listPlaceIns M 0 0 (strType q T')) * refBlock M T') =
      (listPlaceIns M 0 0 (strType q T')) * refBlock M T' := by
    rw [returning_one, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceIns M 0 0 (strType q T'))ᴴ, iY,
      Matrix.one_mul, refBlock_idem]
  have hc := concatGen_one_ins M T (strType q T')
  have happ := kron_one_listPlaceIns M (appendCore (q := q) T T' (T ++ T') rfl)
  have eT : ∀ T₀ : List Bool, (stripTheta M T₀)ᴴ = listPlaceIns M 0 0 (strType q T₀) * refBlock M T₀ := fun T₀ => by
    rw [stripTheta, conjTranspose_mul, conjTranspose_conjTranspose, refBlock_herm]
  have hB : (refBlock M T ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * (refBlock M T ⊗ₖ refBlock M T') =
      refBlock M T ⊗ₖ refBlock M T' := by
    rw [← mul_kronecker_mul, refBlock_idem, Matrix.one_mul]
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q (T ++ T')) Z ℂ),
      (listPlaceIns M 0 0 (strType q (T ++ T')))ᴴ * (listPlaceIns M 0 0 (strType q (T ++ T')) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iU, Matrix.one_mul]
  have eC : strConcat (shoreKindCharts M) (listR 1) T T' =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) (listR 1)) (CodeFamily.Tup (shoreFamily M) (listR 1)) ℂ) ⊗ₖ
        appendCore (q := q) T T' (T ++ T') rfl) * concatGen (listR 1) ((shoreKindCharts M).strCarrier T) (Y := strType q T') :=
    strConcatTo_eq_appendCore M (shoreKindCharts M) (listR 1) T T' (T ++ T') rfl
  rw [eC, eT, eT, stripTheta]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, rX, rY, mul_kronecker_mul, ← Matrix.mul_assoc (concatGen _ _), hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ appendCore T T' (T ++ T') rfl), happ, Matrix.mul_assoc, kJ, hB]

include xfer roots conj keep positive d hfin in
/-- **A junction at the place for the passages of the fine classes of rows** (Lemma 15.38, 7g, for the passages `c_L`
of Lemma 15.39): at every place of a list of any sort and for all strings `T`, `T'`, on the part of `(T T')^c` cut by
the place at the junction the passage through `(T T')^c` is the passage through `T^c` followed by that through
`T'^c`. -/
theorem rowsPass_junction {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (T T' : List Bool) :
    CommutesPass (successiveCarrierPassage (rowsPass M sort pc T) (rowsPass M sort pc T')) (rowsPass M sort pc (T ++ T'))
      (strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) := by
  set p1 := placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass with hp1
  set U := T ++ T' with hU
  have hon : ∀ T₀, PassageOnRange (returning (shoreKindCharts M) (listR 1) p1 T₀) (stringPass M 1 0 T₀) :=
    fun T₀ => stringPass_onRange M 1 0 hfin Nat.one_pos T₀
  have hk : CommutesPass (successiveCarrierPassage (stringPass M 1 0 T) (stringPass M 1 0 T')) (stringPass M 1 0 U)
      (strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T')) :=
    stringPass_junction M 1 0 hfin Nat.one_pos T T'
  have hR1 : returning (shoreKindCharts M) (listR 1) p1 U * (strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T')) =
      strConcat (shoreKindCharts M) (listR 1) T T' *
        (returning (shoreKindCharts M) (listR 1) p1 T ⊗ₖ returning (shoreKindCharts M) (listR 1) p1 T') := by
    rw [← Matrix.mul_assoc]
    exact returning_strConcat M 1 0 T T'
  have hs := commutesPass_succ_theta (stripTheta_data M T) (stripTheta_data M T') (stripTheta_data M U)
    (hon T).commutesPass_proj (hon T').commutesPass_proj hR1 hk
  rw [strip_junction] at hs
  set fs := refBlock M U * (appendCore (q := q) T T' U rfl * (refBlock M T ⊗ₖ refBlock M T')) with hfs
  have hc := concatGen_commutes sort M.DL ((shoreKindCharts M).strCarrier T) (stripPass M T)
    (stripPass_hom M xfer roots conj keep positive hfin d T) (stripPass M T')
  have h0 := hc.passComp ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DL)).passKron hs)
  have hRX := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc T
  have hRY := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc T'
  have hRU := rowListPass_returning M xfer roots conj keep positive d hfin sort hpc U
  have h0' := ((hRX.passKron hRY).passComp h0).passComp hRU
  have hf0 : returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier T) (Y := strType q T')) *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T'))) =
      returning (shoreKindCharts M) sort pc U *
      ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
        concatGen sort ((shoreKindCharts M).strCarrier T) (Y := strType q T')) *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) := by
    rw [← Matrix.mul_assoc, returning_idem' M hpc U]
  have hr := commutesPass_succ_theta (rowsTheta_data M sort hpc T) (rowsTheta_data M sort hpc T')
    (rowsTheta_data M sort hpc U) hRX hRY hf0 h0'
  have hBX : Carrier.Hom ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T) (refBlock M T) :=
    fun s a b => refBlock_comm M T s a b
  have hKC := concatGen_kron_comm sort ((shoreKindCharts M).strCarrier T) (refBlock M T) hBX (refBlock M T')
  have lX : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M T) *
      returning (shoreKindCharts M) sort pc T = returning (shoreKindCharts M) sort pc T := by
    have e := congrArg conjTranspose (returning_refBlock M hpc T)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlock_herm, returning_herm M hpc] at e
  have lY : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlock M T') *
      returning (shoreKindCharts M) sort pc T' = returning (shoreKindCharts M) sort pc T' := by
    have e := congrArg conjTranspose (returning_refBlock M hpc T')
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlock_herm, returning_herm M hpc] at e
  have eC : strConcat (shoreKindCharts M) sort T T' =
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ appendCore (q := q) T T' U rfl) *
        concatGen sort ((shoreKindCharts M).strCarrier T) (Y := strType q T') :=
    strConcatTo_eq_appendCore M (shoreKindCharts M) sort T T' U rfl
  have e : strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T') =
      returning (shoreKindCharts M) sort pc U * (returning (shoreKindCharts M) sort pc U *
        ((((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ fs) *
          concatGen sort ((shoreKindCharts M).strCarrier T) (Y := strType q T')) *
          (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T'))) *
        ((returning (shoreKindCharts M) sort pc T)ᴴ ⊗ₖ (returning (shoreKindCharts M) sort pc T')ᴴ) := by
    rw [hf0, returning_herm M hpc T, returning_herm M hpc T']
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, returning_idem' M hpc T, returning_idem' M hpc T', hfs, ← oneKron_mul_oneKron,
      ← oneKron_mul_oneKron]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (_ ⊗ₖ (refBlock M T ⊗ₖ refBlock M T')), ← hKC, Matrix.mul_assoc, ← mul_kronecker_mul,
      lX, lY, ← Matrix.mul_assoc (returning _ _ _ U), returning_refBlock M hpc U]
    conv_lhs => rw [← returning_junctionCut_place M sort hpc T T', eC]
    simp only [Matrix.mul_assoc]
    rfl
  rw [e]
  exact hr

end Corner

end RowsJunction

end SymPlGH.Paper.Section15Steps
