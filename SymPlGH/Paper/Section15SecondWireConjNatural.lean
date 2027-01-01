module

public import SymPlGH.Paper.Section15SecondWireConjCoarse
public import SymPlGH.Paper.Section15DualLegConjAnchorMember
public import SymPlGH.Paper.Section15DualLegBundleNatural
public import SymPlGH.Paper.Section15SecondWireConjActual
public import SymPlGH.Paper.Section15SecondWireConjStringRealisable

/-!
# Lemma 15.17(a) for `J′ = J̄`: the action of `J′` on `V Vᵛ` is natural for the passages of the bundles

The action `υ′ = bundleActConj J′ ῑ s` of the bundle of `J′` on `V Vᵛ` through its inclusion `ῑ` is, by its string form,
read on the realisation of the bundle through the map `f′ = s ν⁻¹ secondActRawConj` between strings of legs, whose
adjoint, read at the second numbers, satisfies the anchor rule (L5) at every bundle and respects the right actions. So
`υ′` commutes with the passage `R̲_{X,V Vᵛ}` of every bundle `X̲` and the line `R̲_{X,J′}`
(`conjPairsActConj_natural_bundle`, by `bundleAct_natural_of_string`). The map `f′` is realisable, so a nonzero multiple
of the adjoint coaction of `υ′` is a member at the normalized chart of `J′` beside `V Vᵛ` (`conjPairsActConj_adj_mem`).

Paper: Lemma 15.17(a); Lemma 15.68; Lemmas 15.43 ((L5)), 15.57.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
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

include lxfer in
/-- **Lemma 15.17(a) for `J′`, naturality for the bundles** (Lemma 15.68): the action of `J′` on `V Vᵛ` through its
inclusion commutes with the passage `R̲_{X,V Vᵛ}` of every bundle `X̲` and the line `R̲_{X,J′}`. -/
theorem conjPairsActConj_natural_bundle
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (s : ℂ) :
    SymPlGH.Even.Record.PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [true, false])
      (bundleCross M xfer roots conj keep positive d B (BC))
      (placeSlice (bundleActConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl s)) :=
  bundleAct_natural_of_string M xfer roots conj keep positive d hpc lxfer B (BC) [true, false]
    ((s * ((bundleNu M (BC) : ℝ) : ℂ)⁻¹) • secondActRawConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl)
    _ (fun o i l => secondWireActionConj_eq_string_raw M xfer roots conj keep positive d lxfer hpc (BC) (BC).X.incl s
      o l i)
    (secondActConj_anchorRule_conjMember M xfer roots conj keep positive d lxfer hpc B
      (s * ((bundleNu M (BC) : ℝ) : ℂ)⁻¹)).2
    (secondActConj_adj_adjRight M xfer roots conj keep positive d lxfer hpc (BC) (BC).X.incl
      (fun c => bundleIncl_code M xfer roots conj keep positive d (BC) c) (s * ((bundleNu M (BC) : ℝ) : ℂ)⁻¹))

include lxfer in
/-- **Lemma 15.17(a) for `J′`, the coaction is a member** (Lemma 15.68): for `s ≠ 0`, a nonzero multiple of the adjoint
coaction `(l, y) ↦ υ′_l^*(y, ·)` of the action of `J′` on `V Vᵛ` is a member from the wire `V Vᵛ` to the bundle beside
it, at the normalized chart of the bundle. -/
theorem conjPairsActConj_adj_mem (s : ℂ) (hs : s ≠ 0) :
    ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : (BC).L × strType q [true, false]) y =>
          (placeSlice (bundleActConj M xfer roots conj keep positive d hpc (BC) (BC).X.incl s) cy.1)ᴴ cy.2 y :
        Matrix _ (strType q [true, false]) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen (BC).X.word))) (shores (dualDoubledAmb M)))
        (currents (dualDoubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen (BC).X.word))) (currents (dualDoubledAmb M)))
        (dualDoubledAmbChart M) (orderedProductChart (bundleChartA M (BC)) (dualDoubledAmbChart M)) := by
  have hR : IsRealisation (BC).base (wordLen (BC).X.word) (bundleRho M (BC)) (bundleNu M (BC)) :=
    Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _
  have hν : ((bundleNu M (BC) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR.1.ne'
  exact secondWireBundleAct_adj_mem_of_string M xfer roots conj keep positive d (BC)
    (secondActRawConj_realisable M xfer roots conj keep positive d lxfer hpc (BC) (BC).X.incl
      (rangeChart_incl (BC).X.iso (GradeZeroRange.inclProj_realisable (M := M) (d := d) xfer (X := (BC).X))))
    (mul_ne_zero hs (inv_ne_zero hν))
    (secondWireActionConj_eq_string_raw M xfer roots conj keep positive d lxfer hpc (BC) (BC).X.incl s)

end SymPlGH.Paper.Section15Steps
