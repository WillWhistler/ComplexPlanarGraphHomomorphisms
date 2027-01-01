module

public import SymPlGH.Paper.Section15PrintedFamilyPartialTrace
public import SymPlGH.Paper.Section15Lemma1572WholeListBundleSlots
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable

/-!
# Two orthogonality relations for passage through the doubled wire

Taking the mate of a bundle passage exchanges the legs of the doubled
wire. This turns coisometry into the second block identity.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A unitary passage with a mate symmetry has both column resolutions. -/
theorem chart_passageBlock_orth {L Y : Type} [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]
    (V : Matrix (Y × L) (L × Y) ℂ) (hu : Vᴴ * V = 1 ∧ V * Vᴴ = 1)
    (τ : Y ≃ Y) (hm : ∀ y p a t, V (y,p) (a,t) = star (V (τ y,a) (p,τ t))) :
    (∀ a r, ∑ p, (passageBlock V p a)ᴴ * passageBlock V p r = if a = r then 1 else 0) ∧
      (∀ a r, ∑ p, passageBlock V p r * (passageBlock V p a)ᴴ = if a = r then 1 else 0) := by
  constructor
  · intro a r
    ext y z
    have hi := congrFun (congrFun hu.1 (a,y)) (r,z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at hi
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    rw [Finset.sum_comm, hi]
    by_cases ha : a = r <;> simp [Matrix.one_apply, ha]
  · intro a r
    ext y z
    have hc := congrFun (congrFun hu.2 (τ z,a)) (τ y,r)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply] at hc
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]
    refine Eq.trans (b := (1 : Matrix (Y × L) (Y × L) ℂ) (τ z,a) (τ y,r)) ?_ ?_
    · rw [← hc]
      refine Finset.sum_congr rfl fun p _ => Fintype.sum_equiv τ _ _ fun t => ?_
      rw [hm y p r t, hm z p a t, star_star, mul_comm]
    · by_cases ha : a = r <;> simp [Matrix.one_apply, ha, eq_comm (a := z)]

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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)

include lxfer in
/-- The doubled passage of any bundle is its own mate after exchanging the two legs. -/
theorem chart_bundle_doubled_mate (y₂ : strType q [false,true]) (h' h : B.L) (y : strType q [false,true]) :
    bundlePassB M xfer roots conj keep positive d B [false,true] (y₂,h') (h,y) =
      starRingEnd ℂ (bundlePassB M xfer roots conj keep positive d B [false,true] (dwSwap y₂,h) (h',dwSwap y)) := by
  let Y := B.base
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc Y Y
  have hcup := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc Y).2.2.1
  have hdm := bundlePass_dual_mate (shoreFamily_mixedLiteral (M := M)) Y hL1 hcup
  have hdm' : ∀ (y₂ : strType q [true]) (h' h : Y.Λ.L) (y : strType q [true]),
      bundlePass Y [true] (y₂, h') (h, y) = starRingEnd ℂ (bundlePass Y [false] (y₂, h) (h', y)) := by
    intro y₂ h' h y
    rw [hdm y₂ h h' y, Complex.conj_conj]
  have happ : bundlePass Y [false, true] = bundleAppendPass Y [false] [true] :=
    bundlePass_append (shoreFamily_mixedLiteral (M := M)) Y hL1 [false] [true]
  obtain ⟨a, b, ⟨⟩⟩ := y₂
  obtain ⟨c, e, ⟨⟩⟩ := y
  show bundlePass Y [false, true] _ _ = starRingEnd ℂ (bundlePass Y [false, true] _ _)
  rw [happ, bundleAppendPass_apply, bundleAppendPass_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  show bundlePass Y [false] ((a, ()), m) (h, (c, ())) * bundlePass Y [true] ((b, ()), h') (m, (e, ())) =
    starRingEnd ℂ (bundlePass Y [false] ((b, ()), m) (h', (e, ())) * bundlePass Y [true] ((a, ()), h) (m, (c, ())))
  rw [map_mul, hdm (b, ()) m h' (e, ()), hdm' (a, ()) h m (c, ()), Complex.conj_conj, Complex.conj_conj]
  exact mul_comm _ _

include lxfer in
/-- Orthogonality of the columns of the doubled passage, in both orders. -/
theorem chart_bundlePass_orth :
    let V := bundlePassB M xfer roots conj keep positive d B [false,true]
    (∀ a r, ∑ p, (passageBlock V p a)ᴴ * passageBlock V p r = if a = r then 1 else 0) ∧
      (∀ a r, ∑ p, passageBlock V p r * (passageBlock V p a)ᴴ = if a = r then 1 else 0) :=
  chart_passageBlock_orth _ (bundlePassB_unitary M xfer roots conj keep positive d B [false,true])
    dwSwap (chart_bundle_doubled_mate M xfer roots conj keep positive d lxfer hpc B)

end SymPlGH.Paper.Section15Steps
