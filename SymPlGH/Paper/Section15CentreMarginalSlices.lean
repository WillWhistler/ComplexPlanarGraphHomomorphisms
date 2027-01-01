module

public import SymPlGH.Paper.Section15CentreBundleFirstCount
public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15BundlesLabelsActCoarse

/-!
# Lemma 15.17(b), Step 6: the two actions of the centre agree (15.marginal)

The centre acts on the doubled wire `Vᵛ V` through the action `υ_J` of `J` read through the lift `f^♮` of its left
insertion `f(z) = (t/s) ι_J^* (ι_Z z ⊗ 𝟙)` (CA5). Its label `t` acts by `ς_t ⊗ 1`, `ς_t` the slice of the label of the
bundle of the centre on the dual leg, the centre acting through its own product (CA3) (`centreBundleSlices`):

* `liftPastDual_isLift`: a lift `f^♮` of `f` carries the lift past `Vᵛ` along `f`,
  `ψ̃' (f^♮ ⊗ 1) = (1 ⊗ f) ψ̃`;
* `liftPairAct_through`: the action of a lift read through `f^♮` is the action of the lift of the source with the
  matrices `Σ_x f(x, z) a(x)` at the junction;
* `centreLeftMap_pairHat`: the matrix of `f(z)` on the doubled wire is `(t/s) x̂_zᵀ ⊗ 1`;
* `centre_actionThrough_eq_slices`: **(15.marginal)**, `Σ_λ f^♮(λ, t) ρ_λ = ς_t ⊗ 1`;
* `trace_centre_actionThrough`: `tr(Σ_λ f^♮(λ, t) ρ_λ) = q tr ς_t`;
* `RNatCell.sum_normSq_trace_centre`: `Σ_t |tr Σ_λ f^♮(λ, t) ρ_λ|² = |Vᵛ V| d ct`, for every orthonormal basis of
  the labels of the bundle of the centre.

Paper: Lemma 15.17(b) (Step 6, eq. (15.marginal)); Lemma 15.69; (CA3), (CA4), (CA5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **A lift carries the lift past `Vᵛ` along its map**: `ψ̃' (f^♮ ⊗ 1) = (1 ⊗ f) ψ̃`. -/
theorem liftPastDual_isLift (hpc : IsPlace M bundleSort pc)
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (h : IsLiftOf Y Y' f fl) :
    liftPastDual Y' * (fl ⊗ₖ (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ f) * liftPastDual Y := by
  rw [liftPastDual_eq hpc, liftPastDual_eq hpc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  have e : fl ⊗ₖ onesInsH M =
      (fl ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ onesInsH M) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [e, ← Matrix.mul_assoc, h.2.2, Matrix.mul_assoc]

/-- **The action of a lift read through a lift of a map** (Lemma 15.68): `Σ_λ f^♮(λ, t) υ'(λ)` is the action of the
lift of the source with the matrices `Σ_x f(x, z) a(x)` at the junction. -/
theorem liftPairAct_through (hpc : IsPlace M bundleSort pc)
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (h : IsLiftOf Y Y' f fl) (a : Xo' → Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)
    (o : Fin q × Fin q) (t : Y.Λ.L) (i : Fin q × Fin q) :
    ∑ l, fl l t * liftPairAct Y' a o (l, i) = liftPairAct Y (fun z => ∑ x, f x z • a x) o (t, i) := by
  have key : ∀ (g : G) (c : Fin q) (x : Xo'),
      ∑ l, liftPastDual Y' ((g, (c, ())), x) (l, (i.1, ())) * fl l t =
        ∑ z, f x z * liftPastDual Y ((g, (c, ())), z) (t, (i.1, ())) := by
    intro g c x
    have e := congrFun (congrFun (liftPastDual_isLift hpc h) ((g, (c, ())), x)) (t, (i.1, ()))
    rw [mul_kronOne_entry, oneKron_mul_entry_apply] at e
    exact e
  simp only [liftPairAct, Matrix.of_apply, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ l, ∑ g, ∑ c : Fin q, ∑ x, fl l t * (liftPastDual Y' ((g, (c, ())), x) (l, (i.1, ())) * a x o (c, i.2))
      = ∑ g, ∑ c : Fin q, ∑ x, (∑ l, liftPastDual Y' ((g, (c, ())), x) (l, (i.1, ())) * fl l t) * a x o (c, i.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ g, ∑ c : Fin q, ∑ x, (∑ z, f x z * liftPastDual Y ((g, (c, ())), z) (t, (i.1, ()))) * a x o (c, i.2) := by
        simp only [key]
    _ = ∑ g, ∑ c : Fin q, ∑ z, ∑ x, liftPastDual Y ((g, (c, ())), z) (t, (i.1, ())) * (f x z * a x o (c, i.2)) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

end Lift

section Centre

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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The matrix of the left insertion of an element of the centre on the doubled wire** (CA5): the pair
`f(z) = (t/s) ι_J^* (ι_Z z ⊗ 𝟙)` acts by `(t/s) x̂_zᵀ ⊗ 1`, `x̂_z` the matrix of `z` on `V`. -/
theorem centreLeftMap_pairHat (z : (centreBundle M xfer roots conj keep positive d hpc).X.Xo) :
    ∑ x, centreLeftMap M xfer roots conj keep positive d hpc x z •
        pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl x =
      centreInsertRatio M xfer roots conj keep positive d hpc •
        ((centreHat M xfer roots conj keep positive d hpc z)ᵀ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  have hI := incl_centreLeft₀ (d := d) (b := true) (centreIncl_iso (M := M) (xfer := xfer) (roots := roots)
      (conj := conj) (keep := keep) (positive := positive) (d := d) (hpc := hpc))
    (centreIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))
    (pairLoopsIncl_range (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (hpc := hpc))
  have hJf : ∀ r, ∑ x, (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl r x *
      centreLeftMap M xfer roots conj keep positive d hpc x z =
      centreInsertRatio M xfer roots conj keep positive d hpc *
        (centreBundle M xfer roots conj keep positive d hpc).X.incl (pairSplit d true r).1 z := by
    intro r
    have e := congrFun (congrFun hI r) z
    rw [Matrix.mul_apply] at e
    unfold centreLeftMap
    simp only [Matrix.smul_apply, smul_eq_mul, mul_left_comm _ (centreInsertRatio M xfer roots conj keep positive d hpc),
      ← Finset.mul_sum]
    rw [e, Matrix.mul_apply]
    congr 1
    rw [Finset.sum_eq_single (pairSplit d true r).1 (fun w _ hw => by simp only [pairLeftIns, Matrix.of_apply, ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hw)), zero_mul]) (by simp)]
    simp [pairLeftIns]
  have hsum := sum_loopHat d true
  ext o i
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pairHatAct, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  calc ∑ x, centreLeftMap M xfer roots conj keep positive d hpc x z *
        ∑ r, (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl r x *
          loopHat d true (pairSplit d true r).1 i.1 o.1 * loopHat d true (pairSplit d true r).2 o.2 i.2
      = ∑ r, (∑ x, (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl r x *
          centreLeftMap M xfer roots conj keep positive d hpc x z) *
          (loopHat d true (pairSplit d true r).1 i.1 o.1 * loopHat d true (pairSplit d true r).2 o.2 i.2) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ r, centreInsertRatio M xfer roots conj keep positive d hpc *
          ((centreBundle M xfer roots conj keep positive d hpc).X.incl (pairSplit d true r).1 z *
            loopHat d true (pairSplit d true r).1 i.1 o.1 * loopHat d true (pairSplit d true r).2 o.2 i.2) := by
        simp only [hJf]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ p : stringWire d (loopWord true) × stringWire d (loopWord true),
          centreInsertRatio M xfer roots conj keep positive d hpc *
          ((centreBundle M xfer roots conj keep positive d hpc).X.incl p.1 z *
            loopHat d true p.1 i.1 o.1 * loopHat d true p.2 o.2 i.2) :=
        Fintype.sum_equiv (pairSplit d true) _ _ fun r => rfl
    _ = centreInsertRatio M xfer roots conj keep positive d hpc *
          (centreHat M xfer roots conj keep positive d hpc z i.1 o.1 * (1 : Matrix (Fin q) (Fin q) ℂ) o.2 i.2) := by
        have h1 : (1 : Matrix (Fin q) (Fin q) ℂ) o.2 i.2 = ∑ w, loopHat d true w o.2 i.2 := by
          rw [← Matrix.sum_apply, hsum]
        rw [h1]
        simp only [Fintype.sum_prod_type, centreHat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => by ring

/-- The coordinates of the dual leg: `a ↦ (a, ())`. -/
abbrev dualLegEquiv (q : ℕ) : strType q [false] ≃ Fin q where
  toFun v := v.1
  invFun a := (a, ())
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_dualLeg_triple {G X : Type} [Fintype G] [Fintype X] (F : (G × strType q [false]) × X → ℂ) :
    ∑ p, F p = ∑ g, ∑ c : Fin q, ∑ x, F ((g, (c, ())), x) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun g _ => Fintype.sum_equiv (dualLegEquiv q) _ _ fun _ => rfl

/-- **(15.marginal), the two actions of the centre agree** (Lemma 15.17(b), Step 6): the label `t` of the bundle of
the centre, acting on the doubled wire `Vᵛ V` through the action `υ_J` of `J` read through the lift of the left
insertion of the centre (CA5), acts by `ς_t ⊗ 1`, `ς_t` its slice on the dual leg when the centre acts through its own
product (CA3) (`centreBundleSlices`): `Σ_λ f^♮(λ, t) ρ_λ = ς_t ⊗ 1`. -/
theorem centre_actionThrough_eq_slices (t : (centreWithProduct M xfer roots conj keep positive d hpc).code.H) :
    placeSlice (actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
        (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
        (centreJLift M xfer roots conj keep positive d hpc)
        (bundlePairAct M xfer roots conj keep positive d hpc true)) t =
      (centreBundleSlices M xfer roots conj keep positive d hpc t).submatrix (dualLegEquiv q).symm
        (dualLegEquiv q).symm ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have hJ := pairLoopsScale_pos M xfer roots conj keep positive d hpc true
  have hJ' : (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hJ).ne'
  have hk : ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true)) : ℝ) : ℂ))⁻¹ *
      centreInsertRatio M xfer roots conj keep positive d hpc =
      ((((Real.sqrt (centreScale M xfer roots conj keep positive d hpc)) : ℝ) : ℂ))⁻¹ := by
    rw [centreInsertRatio, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hJ', one_mul]
  have hL : IsLiftOf (centreBundle M xfer roots conj keep positive d hpc).base
      (pairLoopsBundle M xfer roots conj keep positive d hpc true).base
      (centreLeftMap M xfer roots conj keep positive d hpc) (centreJLift M xfer roots conj keep positive d hpc) :=
    centreJLift_isLift M xfer roots conj keep positive d hpc
  ext o i
  have e := liftPairAct_through hpc hL
    (pairHatAct d true (pairLoopsBundle M xfer roots conj keep positive d hpc true).X.incl) o t i
  simp only [centreLeftMap_pairHat] at e
  simp only [placeSlice, actionThrough, bundlePairAct, Matrix.submatrix_apply, Matrix.of_apply, id,
    Matrix.smul_apply, smul_eq_mul, mul_left_comm (centreJLift M xfer roots conj keep positive d hpc _ t)]
  rw [← Finset.mul_sum]
  refine (congrArg (fun w => ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true)) : ℝ) : ℂ))⁻¹ *
    w) e).trans ?_
  simp only [liftPairAct, centreBundleSlices, liftDualSlices, actSlices, junctionRead, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  rw [sum_dualLeg_triple (F := fun p => centreHat M xfer roots conj keep positive d hpc p.2 p.1.2.1
    ((dualLegEquiv q).symm o.1).1 * liftPastDual (centreBundle M xfer roots conj keep positive d hpc).base p
      (t, (dualLegEquiv q).symm i.1))]
  simp only [Equiv.coe_fn_symm_mk]
  rw [← hk]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  have hx := congrFun (congrFun (centreLeftMap_pairHat M xfer roots conj keep positive d hpc x) o) (c, i.2)
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, smul_eq_mul] at hx
  erw [hx]
  ring

/-- **The trace of the action of a label of the centre through `J`** (Lemma 15.17(b), Step 6):
`tr(Σ_λ f^♮(λ, t) ρ_λ) = q tr ς_t`. -/
theorem trace_centre_actionThrough (t : (centreWithProduct M xfer roots conj keep positive d hpc).code.H) :
    (placeSlice (actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
        (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
        (centreJLift M xfer roots conj keep positive d hpc)
        (bundlePairAct M xfer roots conj keep positive d hpc true)) t).trace =
      (q : ℂ) * (centreBundleSlices M xfer roots conj keep positive d hpc t).trace := by
  rw [centre_actionThrough_eq_slices, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, mul_comm]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv (dualLegEquiv q) _ _ fun _ => rfl).symm

end Centre

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15

namespace RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "GZ" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G

set_option hygiene false in
local notation "fJ" => centreJLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

set_option hygiene false in
local notation "υJ" => bundlePairAct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

open Classical in
/-- **The first count for the centre acting through `J`** (Lemma 15.17(b), Step 6; Lemma 15.69): at the cell, at a
place, the labels `t` of the bundle of the centre acting on the doubled wire `Vᵛ V` through the action `υ_J` of `J`
read through the lift `f^♮` of the left insertion of the centre have
`Σ_t |tr Σ_λ f^♮(λ, t) ρ_λ|² = |Vᵛ V| d ct`, with `ct = |Γ₀| |S| |T| / (d |Γ|)`. -/
theorem sum_normSq_trace_centre (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    ∑ t, star (∑ h, (fJ hpc) h t • placeSlice (υJ hpc true) h).trace *
        (∑ h, (fJ hpc) h t • placeSlice (υJ hpc true) h).trace =
      (Fintype.card (Fin q₀ × Fin q₀) : ℂ) * ((Yc.hostDB : ℂ) *
        (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) := by
  have h1 := (centreBundle_firstCount Yc hper Hg Hz comp kc Dd L a hpc).1 _ 1 (by rw [Matrix.conjTranspose_one,
    Matrix.one_mul])
  rw [sum_normSq_trace_unitary _ 1 (by rw [Matrix.conjTranspose_one, Matrix.one_mul])] at h1
  rw [Fintype.card_prod, Fintype.card_fin, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← placeSlice_actionThrough, trace_centre_actionThrough, star_mul', Complex.star_def, Complex.conj_natCast]
  push_cast
  ring

open Classical in
/-- **The first count for the centre acting through `J`, for every orthonormal basis of its labels** (Lemma 15.17(b),
Step 6; Lemma 15.69): for a unitary change `U` of coordinates of the labels of the bundle of the centre,
`Σ_t |tr Σ_z U(z, t) Σ_λ f^♮(λ, z) ρ_λ|² = |Vᵛ V| d ct`. -/
theorem sum_normSq_trace_centre_unitary (L : CrossLaws (DtS)) (a : Fin (ZB).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) (ι : Type) [Fintype ι]
    (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ)
    (hU : U * Uᴴ = 1) :
    ∑ t, star (∑ z, U z t • ∑ h, (fJ hpc) h z • placeSlice (υJ hpc true) h).trace *
        (∑ z, U z t • ∑ h, (fJ hpc) h z • placeSlice (υJ hpc true) h).trace =
      (Fintype.card (Fin q₀ × Fin q₀) : ℂ) * ((Yc.hostDB : ℂ) *
        (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GZ) : ℂ)))) := by
  rw [sum_normSq_trace_unitary _ U hU]
  exact sum_normSq_trace_centre Yc hper Hg Hz comp kc Dd L a hpc

end RNatCell

end SymPlGH.Paper.Section15
