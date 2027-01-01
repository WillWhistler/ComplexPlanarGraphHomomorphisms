module

public import SymPlGH.Paper.Section15BundlesLegMates
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Paper.Section15StepsLiftsPassagesConcrete

/-!
# Section 15.11, Lemma 15.67: the passages of the bundles at dual kept grades are mates

The bundles pass the dual leg `Vᵛ` by the mate of their passage through `V` (`bundleLegOne_mateOf`,
`bundleLegOne_mateOf'`, from `bundlePass_dual_mate` with (L1) and Lemma 15.45). At a period above two the dual of a
kept grade carries the other leg (`keptLeg_dual`), so the passages of the bundles through the left carriers of dual
kept grades are mates (`bundlePassW_mateOf`), and so are those through the right carriers, carried along the normalized
source and its conjugate (`bundlePassV_mateOf`, by `Carrier.transport_mateOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {Y Y' : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- **Mates read through conjugate unitaries are mates**: if `V'` is the mate of `V` and `U'` is the entrywise
conjugate of `U`, then `V'` read through `U'` is the mate of `V` read through `U`. -/
theorem Carrier.transport_mateOf {V V' : F.Carrier Y} (hm : V'.MateOf V (Equiv.refl Y)) (U U' : Matrix Y' Y ℂ)
    (hU : U' = U.map (starRingEnd ℂ)) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (iso' : U'ᴴ * U' = 1)
    (coiso' : U' * U'ᴴ = 1) :
    (V'.transport U' iso' coiso').MateOf (V.transport U iso coiso) (Equiv.refl Y') := by
  intro s y₂ h' h y
  have e1 := congrFun (congrFun (Carrier.transport_block V' U' iso' coiso' s h' h) y₂) y
  have e2 := congrFun (congrFun (Carrier.transport_block V U iso coiso s h h') y₂) y
  change passageBlock ((V'.transport U' iso' coiso').pass s) h' h y₂ y =
    starRingEnd ℂ (passageBlock ((V.transport U iso coiso).pass s) h h' y₂ y)
  rw [e1, e2, hU]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul, RCLike.star_def,
    Complex.conj_conj]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact hm s a h' h b

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws FrobCodeFamily FrobMixedCrossing)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

/-- **Above two, the dual of a kept grade carries the other leg**: `1 ↔ N − 1`, `V ↔ Vᵛ`. -/
theorem keptLeg_dual (hper : 2 < period) (m : Charged.KeptGrade period) :
    keptLeg (Charged.KeptGrade.dual period m) = !keptLeg m := by
  have hp : 1 % period = 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨m, hm⟩ := m
  show (!decide ((period - m) % period = period - 1)) = !!decide (m = period - 1)
  have hne : ¬ (1 = period - 1) := by omega
  rcases hm with h | h <;> rw [h]
  · rw [hp, Nat.mod_eq_of_lt (by omega : period - 1 < period)]
    simp [hne]
  · rw [show period - (period - 1) = 1 by omega, hp]
    simp [hne]

/-- The normalized sources at the two legs are entrywise conjugate. -/
theorem legSource_not (b : Bool) :
    (legSource (D := D) (!b))ᴴ = ((legSource (D := D) b)ᴴ).map (starRingEnd ℂ) := by
  have hs : starRingEnd ℂ (hadamardClassScale (Fin q)) = hadamardClassScale (Fin q) := by
    simp [hadamardClassScale, Complex.conj_ofReal]
  ext i j
  cases b <;>
    simp [legSource, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply, hs, smul_eq_mul]

section Kept

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- **The bundles pass `Vᵛ` by the mate of their passage through `V`** (Lemma 15.57, with Lemma 15.45). -/
theorem bundleLegOne_mateOf :
    (bundleLegOne M lxfer W false).MateOf (bundleLegOne M lxfer W true) (Equiv.refl _) := by
  intro t y₂ h' h y
  obtain ⟨hL1, -⟩ := Corner.bothSides_rules M lxfer xfer roots conj keep positive d hpc (W t).B.base (W t).B.base
  have hcup := (Corner.bothSides_placesCups M lxfer xfer roots conj keep positive d hpc (W t).B.base).2.2.1
  exact bundlePass_dual_mate (shoreFamily_mixedLiteral (M := M)) (W t).B.base hL1 hcup (y₂, ()) h' h (y, ())

/-- **The bundles pass `V` by the mate of their passage through `Vᵛ`.** -/
theorem bundleLegOne_mateOf' :
    (bundleLegOne M lxfer W true).MateOf (bundleLegOne M lxfer W false) (Equiv.refl _) := by
  intro t y₂ h' h y
  have e := bundleLegOne_mateOf M lxfer W t y₂ h h' y
  simp only [Equiv.refl_apply] at e ⊢
  rw [e, Complex.conj_conj]

/-- The passages of the bundles through the two legs are mates, either way. -/
theorem bundleLegOne_mateOf_not (b : Bool) :
    (bundleLegOne M lxfer W (!b)).MateOf (bundleLegOne M lxfer W b) (Equiv.refl _) := by
  cases b
  · exact bundleLegOne_mateOf' M lxfer W
  · exact bundleLegOne_mateOf M lxfer W

/-- **The passages of the bundles through the left carriers of dual kept grades are mates** (Lemma 15.67, for
Lemma 15.17), above two. -/
theorem bundlePassW_mateOf (hper : 2 < period) (m : Charged.KeptGrade period) :
    (bundlePassW M lxfer W (Charged.KeptGrade.dual period m)).MateOf (bundlePassW M lxfer W m) (Equiv.refl _) := by
  unfold bundlePassW
  rw [keptLeg_dual hper m]
  exact bundleLegOne_mateOf_not M lxfer W _

/-- **The passages of the bundles through the right carriers of dual kept grades are mates** (Lemma 15.67, for
Lemma 15.17), above two: those through the legs carried along the normalized source and its conjugate. -/
theorem bundlePassV_mateOf (hper : 2 < period) (m : Charged.KeptGrade period) :
    (bundlePassV M lxfer W (Charged.KeptGrade.dual period m)).MateOf (bundlePassV M lxfer W m) (Equiv.refl _) := by
  unfold bundlePassV
  generalize_proofs p1 p2 p3 p4
  revert p1 p2
  rw [keptLeg_dual hper m]
  intro p1 p2
  exact Evaluation.Odd.Codes.FrobCodeFamily.Carrier.transport_mateOf (bundleLegOne_mateOf_not M lxfer W _) _ _
    (legSource_not _) p3 p4 p1 p2

end Kept

end SymPlGH.Paper.Section15Steps
