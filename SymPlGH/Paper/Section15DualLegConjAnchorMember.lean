module

public import SymPlGH.Paper.Section15DualLegConjUnitAnchor
public import SymPlGH.Paper.Section15ConjPairsBundle
public import SymPlGH.Paper.Section15DualLegBundleFree

/-!
# Lemma 15.68 for `J′ = J̄`: the anchor rule at the bundle of `J′`

Lemma 15.68 ((5d), the action commutes with the passages of the bundles), (L5); Lemmas 15.66, 15.17(a).

For the bundle of `J′` (`conjPairsBundle`), the string of the pairs with the conjugate inclusion `ῑ`, the inclusion is
natural for the coarse codes (`bundleIncl_code`), realisable in the chart of its range, its projection being
realisable (`GradeZeroRange.inclProj_realisable`, `rangeChart_incl`), and it carries `ῑ^* 𝟙` to `𝟙`, its projection
being that of `J`, the projection onto the pairs of loops, which fixes `𝟙` (`conjPairs_incl_ones`). So every multiple of
the action through the conjugate hats between strings of legs, read at the second numbers, and its adjoint are
carried by the lift of every bundle at the first numbers (`secondActConj_anchorRule_conjMember`).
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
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
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BC" => conjPairsBundle M xfer roots conj keep positive d hpc

/-- **The inclusion of `J′` carries `ῑ^* 𝟙` to `𝟙`**: its projection is that of `J`, which fixes `𝟙`. -/
theorem conjPairs_incl_ones : (BC).X.incl *ᵥ ((BC).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [Matrix.mulVec_mulVec]
  have e : (BC).X.incl * (BC).X.inclᴴ = pairLoopsProj d true :=
    (conjPairs_proj M xfer roots conj keep positive d hpc).trans
      (pairLoopsBundle_true_proj M xfer roots conj keep positive d hpc)
  rw [e]
  exact (pairLoopsProj_spec d true).2.2.2.2

include lxfer in
/-- **Lemma 15.68 for `J′ = J̄`, the anchor rule at the bundle of `J′`** ((L5)): for every bundle `B′` and every scalar `t`,
the multiple `t f′` of the action of the bundle of `J′` through the conjugate hats between strings of legs, read at the
second numbers, and its adjoint are carried by the lift of `B′` at the first numbers. -/
theorem secondActConj_anchorRule_conjMember
    (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (t : ℂ) :
    anchorRule (BundleData.first M xfer roots conj keep positive d B')
        (realPow (wordLen (BC).X.word) ++ [true, false]) [true, false]
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen (BC).X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl)) ∧
      anchorRule (BundleData.first M xfer roots conj keep positive d B') [true, false]
        (realPow (wordLen (BC).X.word) ++ [true, false])
        (secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (realPow (wordLen (BC).X.word) ++ [true, false]))
          ((shoreKindCharts M).strCarrier [true, false])
          (t • secondActRawConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl))ᴴ :=
  secondActConj_anchorRule M xfer roots conj keep positive d lxfer hpc (BC) (BC).X.incl
    (fun c => bundleIncl_code M xfer roots conj keep positive d (BC) c)
    (rangeChart_incl (BC).X.iso (GradeZeroRange.inclProj_realisable (M := M) (d := d) xfer (X := (BC).X)))
    (conjPairs_incl_ones M xfer roots conj keep positive d hpc) B' t

end SymPlGH.Paper.Section15Steps
