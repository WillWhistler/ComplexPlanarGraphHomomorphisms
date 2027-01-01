module

public import SymPlGH.Paper.Section15StepsBothSidesJunctionRows
public import SymPlGH.Paper.Section15StepsBothSidesColumnsContraction
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnJunction
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostRows
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnCut

/-!
# Section 15.11, Lemma 15.38 (7g) for the passages of the fine classes of columns of Lemma 15.39

The edge `F_T` carries the mirror strings to the strings of legs and is natural for the concatenation, so it carries the
junction at the place for the passages through the mirror strings at one number of rows (7g on the other side) to the
junction at the place for the carried passages. As for the rows, stripped of the single list coordinate the
concatenation cut by the place is `B_L (B_L ⊗ B_L)` on the strings, and with the lists of any sort passed by `ρ'` and
the cuts by the place absorbing the blocks, this gives the junction at the place for `c_R`.

* `commutesPass_succ_carry`: unitary maps carry a map commuting with successive passages;
* `colCut_junction`: the junction at the place for the carried passages at one number of rows;
* `strip_junctionC`, `colsPass_junction`: the junction at the place for `c_R`.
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

section CarrySucc

variable {Dw X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type} [Fintype Dw] [DecidableEq Dw] [Fintype X₁] [DecidableEq X₁]
  [Fintype X₂] [DecidableEq X₂] [Fintype X₃] [DecidableEq X₃] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]

/-- **Isometries carry a map commuting with successive passages**: if `f` commutes with `c₁` followed by `c₂` and with
`c₃`, then `E₃ f (E₁ ⊗ E₂)^*` commutes with the carried passages. -/
theorem commutesPass_succ_carry {E₁ : Matrix Y₁ X₁ ℂ} {E₂ : Matrix Y₂ X₂ ℂ} {E₃ : Matrix Y₃ X₃ ℂ}
    (h₁ : E₁ᴴ * E₁ = 1) (h₂ : E₂ᴴ * E₂ = 1) (h₃ : E₃ᴴ * E₃ = 1)
    {c₁ : Matrix (X₁ × Dw) (Dw × X₁) ℂ} {c₂ : Matrix (X₂ × Dw) (Dw × X₂) ℂ} {c₃ : Matrix (X₃ × Dw) (Dw × X₃) ℂ}
    {f : Matrix X₃ (X₁ × X₂) ℂ} (h : CommutesPass (successiveCarrierPassage c₁ c₂) c₃ f) :
    CommutesPass (successiveCarrierPassage (carryPass E₁ c₁) (carryPass E₂ c₂)) (carryPass E₃ c₃)
      (E₃ * f * (E₁ ⊗ₖ E₂)ᴴ) := by
  rw [commutesPass_iff_block] at h ⊢
  intro a b
  simp only [passageBlock_successiveCarrierPassage, passageBlock_carryPass] at h ⊢
  have k : ∀ x, (E₁ᴴ ⊗ₖ E₂ᴴ) * ((E₁ * passageBlock c₁ x b * E₁ᴴ) ⊗ₖ (E₂ * passageBlock c₂ a x * E₂ᴴ)) =
      (passageBlock c₁ x b ⊗ₖ passageBlock c₂ a x) * (E₁ᴴ ⊗ₖ E₂ᴴ) := by
    intro x
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h₂, Matrix.one_mul, Matrix.one_mul]
  rw [conjTranspose_kronecker]
  calc E₃ * passageBlock c₃ a b * E₃ᴴ * (E₃ * f * (E₁ᴴ ⊗ₖ E₂ᴴ))
      = E₃ * (passageBlock c₃ a b * (E₃ᴴ * E₃) * f) * (E₁ᴴ ⊗ₖ E₂ᴴ) := by simp only [Matrix.mul_assoc]
    _ = E₃ * f * ((∑ x, passageBlock c₁ x b ⊗ₖ passageBlock c₂ a x) * (E₁ᴴ ⊗ₖ E₂ᴴ)) := by
        rw [h₃, Matrix.mul_one, h a b]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.mul_assoc (E₃ * f), Matrix.mul_sum, Matrix.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => (k x).symm)

end CarrySucc


section ColsJunction

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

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
  (hfinC : FinitePowerRays (transportedProjection (Corner.transferAmbPassC M 1) (Corner.transferRangeProjC M 1 0)))

namespace Corner

include hfinC in
/-- **A junction at the place for the passages at one number of rows carried by the edge**: the junction at the place
for the passages through the mirror strings (7g on the other side), carried to the strings of legs. -/
theorem colCut_junction (T T' : List Bool) :
    CommutesPass (successiveCarrierPassage (colCut M T) (colCut M T')) (colCut M (T ++ T'))
      (strConcat (shoreKindCharts M) (listL 1) T T' *
        (returning (shoreKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (shoreKindCharts M) (listL 1) (p1C M) T')) := by
  have hk : CommutesPass (successiveCarrierPassage (stringPassColumn M 1 0 T) (stringPassColumn M 1 0 T'))
      (stringPassColumn M 1 0 (T ++ T'))
      (strConcat (mirrorKindCharts M) (listL 1) T T' *
        (returning (mirrorKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (mirrorKindCharts M) (listL 1) (p1C M) T')) :=
    stringPass_junctionColumn M 1 0 hfinC Nat.one_pos T T'
  have hc := commutesPass_succ_carry (edgeList_unitary M (listL 1) T).1 (edgeList_unitary M (listL 1) T').1
    (edgeList_unitary M (listL 1) (T ++ T')).1 hk
  have hRm : ∀ T₀ : List Bool, returnProj (shoreFamily M) (listL 1) (mirrorStr M T₀) (p1C M) =
      returning (mirrorKindCharts M) (listL 1) (p1C M) T₀ := fun T₀ => by
    unfold returning
    rw [mirror_strCarrier]
  have e : strConcat (shoreKindCharts M) (listL 1) T T' *
        (returning (shoreKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (shoreKindCharts M) (listL 1) (p1C M) T') =
      edgeList M (listL 1) (T ++ T') * (strConcat (mirrorKindCharts M) (listL 1) T T' *
        (returning (mirrorKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (mirrorKindCharts M) (listL 1) (p1C M) T')) *
        (edgeList M (listL 1) T ⊗ₖ edgeList M (listL 1) T')ᴴ := by
    have hE2 : strConcat (shoreKindCharts M) (listL 1) T T' * (edgeList M (listL 1) T ⊗ₖ edgeList M (listL 1) T') =
        edgeList M (listL 1) (T ++ T') * strConcat (mirrorKindCharts M) (listL 1) T T' :=
      strConcatTo_edge M (listL 1) T T' (T ++ T') rfl
    have hE : (edgeList M (listL 1) T ⊗ₖ edgeList M (listL 1) T')ᴴ =
        (edgeList M (listL 1) T)ᴴ ⊗ₖ (edgeList M (listL 1) T')ᴴ := conjTranspose_kronecker _ _
    rw [hE, returning_edge M (listL 1) (p1C M) T, returning_edge M (listL 1) (p1C M) T', hRm, hRm,
      mul_kronecker_mul, mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hE2]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact hc

/-- **At one number of rows, the concatenation cut by the place, stripped of the list coordinate**:
`Θ_{T T'} ε (R_T ⊗ R_{T'}) (Θ_T^* ⊗ Θ_{T'}^*) = B_{T T'} (B_T ⊗ B_{T'})` on the strings. -/
theorem strip_junctionC (T T' : List Bool) :
    stripThetaC M (T ++ T') * (strConcat (shoreKindCharts M) (listL 1) T T' *
        (returning (shoreKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (shoreKindCharts M) (listL 1) (p1C M) T')) *
        ((stripThetaC M T)ᴴ ⊗ₖ (stripThetaC M T')ᴴ) =
      refBlockL M (T ++ T') * (appendCore (q := q) T T' (T ++ T') rfl * (refBlockL M T ⊗ₖ refBlockL M T')) := by
  have iX := listPlaceInsC_iso M (strType q T)
  have iY := listPlaceInsC_iso M (strType q T')
  have iU := listPlaceInsC_iso M (strType q (T ++ T'))
  have rX : returning (shoreKindCharts M) (listL 1) (p1C M) T * ((listPlaceInsC M (strType q T)) * refBlockL M T) =
      (listPlaceInsC M (strType q T)) * refBlockL M T := by
    rw [returning_oneC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceInsC M (strType q T))ᴴ, iX,
      Matrix.one_mul, refBlockL_idem]
  have rY : returning (shoreKindCharts M) (listL 1) (p1C M) T' * ((listPlaceInsC M (strType q T')) * refBlockL M T') =
      (listPlaceInsC M (strType q T')) * refBlockL M T' := by
    rw [returning_oneC, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (listPlaceInsC M (strType q T'))ᴴ, iY,
      Matrix.one_mul, refBlockL_idem]
  have hc := concatGen_one_insC M T (strType q T')
  have happ := kron_one_listPlaceInsC M (appendCore (q := q) T T' (T ++ T') rfl)
  have eT : ∀ T₀ : List Bool, (stripThetaC M T₀)ᴴ = listPlaceInsC M (strType q T₀) * refBlockL M T₀ := fun T₀ => by
    rw [stripThetaC, conjTranspose_mul, conjTranspose_conjTranspose, refBlockL_herm]
  have hB : (refBlockL M T ⊗ₖ (1 : Matrix (strType q T') (strType q T') ℂ)) * (refBlockL M T ⊗ₖ refBlockL M T') =
      refBlockL M T ⊗ₖ refBlockL M T' := by
    rw [← mul_kronecker_mul, refBlockL_idem, Matrix.one_mul]
  have kJ : ∀ {Z : Type} (Zm : Matrix (strType q (T ++ T')) Z ℂ),
      (listPlaceInsC M (strType q (T ++ T')))ᴴ * (listPlaceInsC M (strType q (T ++ T')) * Zm) = Zm := fun Zm => by
    rw [← Matrix.mul_assoc, iU, Matrix.one_mul]
  have eC : strConcat (shoreKindCharts M) (listL 1) T T' =
      ((1 : Matrix (CodeFamily.Tup (shoreFamily M) (listL 1)) (CodeFamily.Tup (shoreFamily M) (listL 1)) ℂ) ⊗ₖ
        appendCore (q := q) T T' (T ++ T') rfl) * concatGen (listL 1) ((shoreKindCharts M).strCarrier T) (Y := strType q T') :=
    strConcatTo_eq_appendCore M (shoreKindCharts M) (listL 1) T T' (T ++ T') rfl
  rw [eC, eT, eT, stripThetaC]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, rX, rY, mul_kronecker_mul, ← Matrix.mul_assoc (concatGen _ _), hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ appendCore T T' (T ++ T') rfl), happ, Matrix.mul_assoc, kJ, hB]

include xfer roots conj keep positive d hfinC in
/-- **A junction at the place for the passages of the fine classes of columns** (Lemma 15.38, 7g, for the passages
`c_R` of Lemma 15.39): at every place of a list of any sort and for all strings `T`, `T'`, on the part of `(T T')^c`
cut by the place at the junction the passage through `(T T')^c` is the passage through `T^c` followed by that through
`T'^c`. -/
theorem colsPass_junction {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    (T T' : List Bool) :
    CommutesPass (successiveCarrierPassage (colsPass M sort pc T) (colsPass M sort pc T')) (colsPass M sort pc (T ++ T'))
      (strConcat (shoreKindCharts M) sort T T' *
        (returning (shoreKindCharts M) sort pc T ⊗ₖ returning (shoreKindCharts M) sort pc T')) := by
  set U := T ++ T' with hU
  have hon : ∀ T₀, PassageOnRange (returning (shoreKindCharts M) (listL 1) (p1C M) T₀) (colCut M T₀) :=
    fun T₀ => (colCut_laws M hfinC T₀).1
  have hk := colCut_junction M hfinC T T'
  have hR1 : returning (shoreKindCharts M) (listL 1) (p1C M) U * (strConcat (shoreKindCharts M) (listL 1) T T' *
        (returning (shoreKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (shoreKindCharts M) (listL 1) (p1C M) T')) =
      strConcat (shoreKindCharts M) (listL 1) T T' *
        (returning (shoreKindCharts M) (listL 1) (p1C M) T ⊗ₖ returning (shoreKindCharts M) (listL 1) (p1C M) T') :=
    returning_junctionCut_idem M (listL 1) (pR_idemColumn M 1 0) T T'
  have hs := commutesPass_succ_theta (stripThetaC_data M T) (stripThetaC_data M T') (stripThetaC_data M U)
    (hon T).commutesPass_proj (hon T').commutesPass_proj hR1 hk
  rw [strip_junctionC] at hs
  set fs := refBlockL M U * (appendCore (q := q) T T' U rfl * (refBlockL M T ⊗ₖ refBlockL M T')) with hfs
  have hc := concatGen_commutes sort M.DR ((shoreKindCharts M).strCarrier T) (stripPassC M T)
    (stripPassC_hom M xfer roots conj keep positive d hfinC T) (stripPassC M T')
  have h0 := hc.passComp ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DR)).passKron hs)
  have hRX := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc T
  have hRY := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc T'
  have hRU := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc U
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
  have hr := commutesPass_succ_theta (colsTheta_data M sort hpc T) (colsTheta_data M sort hpc T')
    (colsTheta_data M sort hpc U) hRX hRY hf0 h0'
  have hBX : Carrier.Hom ((shoreKindCharts M).strCarrier T) ((shoreKindCharts M).strCarrier T) (refBlockL M T) :=
    fun s a b => refBlockL_comm M T s a b
  have hKC := concatGen_kron_comm sort ((shoreKindCharts M).strCarrier T) (refBlockL M T) hBX (refBlockL M T')
  have lX : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M T) *
      returning (shoreKindCharts M) sort pc T = returning (shoreKindCharts M) sort pc T := by
    have e := congrArg conjTranspose (returning_refBlockL M hpc T)
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlockL_herm, returning_herm M hpc] at e
  have lY : ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ refBlockL M T') *
      returning (shoreKindCharts M) sort pc T' = returning (shoreKindCharts M) sort pc T' := by
    have e := congrArg conjTranspose (returning_refBlockL M hpc T')
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, refBlockL_herm, returning_herm M hpc] at e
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
    rw [← Matrix.mul_assoc (_ ⊗ₖ (refBlockL M T ⊗ₖ refBlockL M T')), ← hKC, Matrix.mul_assoc, ← mul_kronecker_mul,
      lX, lY, ← Matrix.mul_assoc (returning _ _ _ U), returning_refBlockL M hpc U]
    conv_lhs => rw [← returning_junctionCut_place M sort hpc T T', eC]
    simp only [Matrix.mul_assoc]
    rfl
  rw [e]
  exact hr

end Corner

end ColsJunction

end SymPlGH.Paper.Section15Steps
