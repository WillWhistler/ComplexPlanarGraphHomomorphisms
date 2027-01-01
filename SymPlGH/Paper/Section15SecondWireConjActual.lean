module

public import SymPlGH.Paper.Section15SecondWireActual

/-!
# Lemma 15.17(a), `J′ = J̄`: the slices of an action of a bundle on the wire `V Vᵛ` are realisable

The statements of `Section15SecondWireActual` for an arbitrary bundle of the shore in place of the bundle of the
pairs of loops: an action of a bundle on `V Vᵛ` read on the realisation of the bundle by a realisable map between
strings of legs has a nonzero multiple of its adjoint coaction in the bank, at the chart of the wire `V Vᵛ` and the
normalized chart of the bundle (`secondWireBundleAct_adj_mem_of_string`), and the Gram of its slices has finitely many
power rays (`secondWireBundleAct_finitePowerRays_of_string`). For a bundle with a product (the bundle of `J′ = J̄`)
and its action `υ′` on `V Vᵛ`, given the string form of `υ′`, these are the realisability of its slices
(`secondWireWithProductAct_slices_actual`, `secondWireWithProductAct_finitePowerRays`).

Paper: Lemma 15.17(a); Lemma 15.68; Section 13 (the powers rule).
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
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Actual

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The adjoint coaction of an action of a bundle on `V Vᵛ` read on its realisation by a realisable string map is a
nonzero multiple of a member** at the chart of the wire `V Vᵛ` and the normalized chart of the bundle. -/
theorem secondWireBundleAct_adj_mem_of_string {hpc : IsPlace M bundleSort pc}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {υ : Matrix (strType q [true, false]) (B.L × strType q [true, false]) ℂ}
    {F₀ : Matrix (G × strType q [true, false]) (G × strType q (realPow (wordLen B.X.word) ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false] F₀)
    {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (realPow (wordLen B.X.word)) [true, false] *
      (bundleRho M B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : B.L × strType q [true, false]) y => (placeSlice υ cy.1)ᴴ cy.2 y :
        Matrix _ (strType q [true, false]) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (dualDoubledAmb M)))
        (currents (dualDoubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (dualDoubledAmb M)))
        (dualDoubledAmbChart M) (orderedProductChart (bundleChartA M B) (dualDoubledAmbChart M)) := by
  have hυ := act_eq_pairReadV M _ _ _ _ h
  rw [pairReadV_smul, Matrix.smul_mul] at hυ
  exact bundleAdjAct_mem_of_factor M B (dualDoubledWC M) (dualDoubledWC_wire M positive (C := C))
    (dualDoubledAmb_fits M) _ (pairReadV_realisable M xfer roots conj keep positive _ hF₀) hs hυ

/-- **The Gram of the slices of such an action has finitely many power rays** (Section 13, the powers rule). -/
theorem secondWireBundleAct_finitePowerRays_of_string {hpc : IsPlace M bundleSort pc}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc)
    {υ : Matrix (strType q [true, false]) (B.L × strType q [true, false]) ℂ}
    {F₀ : Matrix (G × strType q [true, false]) (G × strType q (realPow (wordLen B.X.word) ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false] F₀)
    {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (realPow (wordLen B.X.word)) [true, false] *
      (bundleRho M B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    FinitePowerRays (famGram (placeSlice υ)) := by
  obtain ⟨k, hk, hN⟩ := secondWireBundleAct_adj_mem_of_string M xfer roots conj keep positive d B hF₀ hs h
  exact famGram_finitePowerRays_of_adjMem C finite conj keep (bundleChartA_iso M B) (dualDoubledAmbChart_iso M)
    υ hk hN

/-- **Lemma 15.17(a), `J′`: the slices of the action of a bundle with a product on `V Vᵛ` are realisable** (Lemma 15.68
for `J′ = J̄`): given the string form of the action `υ′` (a realisable map `F₀` between strings of legs, read on the
realisation of the bundle, with a nonzero scale), a nonzero multiple of the adjoint coaction `(l, y) ↦ υ′_l^*(y, ·)` is
a member, from the wire `V Vᵛ` to the bundle beside it, at the normalized chart of the bundle. -/
theorem secondWireWithProductAct_slices_actual {hpc : IsPlace M bundleSort pc}
    (Bp : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (υ : Matrix (strType q [true, false]) (Bp.B.L × strType q [true, false]) ℂ)
    {F₀ : Matrix (G × strType q [true, false]) (G × strType q (realPow (wordLen Bp.B.X.word) ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (realPow (wordLen Bp.B.X.word) ++ [true, false]) [true, false]
      F₀) {s : ℂ} (hs : s ≠ 0)
    (hB3 : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (realPow (wordLen Bp.B.X.word)) [true, false] *
      (bundleRho M Bp.B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : Bp.B.L × strType q [true, false]) y => (placeSlice υ cy.1)ᴴ cy.2 y :
        Matrix _ (strType q [true, false]) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen Bp.B.X.word))) (shores (dualDoubledAmb M)))
        (currents (dualDoubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen Bp.B.X.word))) (currents (dualDoubledAmb M)))
        (dualDoubledAmbChart M) (orderedProductChart (bundleChartA M Bp.B) (dualDoubledAmbChart M)) :=
  secondWireBundleAct_adj_mem_of_string M xfer roots conj keep positive d Bp.B hF₀ hs hB3

/-- **The Gram of the slices of the action of a bundle with a product on `V Vᵛ` has finitely many power rays**
(Lemma 15.68 for `J′ = J̄`, the powers rule), given the string form of the action. -/
theorem secondWireWithProductAct_finitePowerRays {hpc : IsPlace M bundleSort pc}
    (Bp : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (υ : Matrix (strType q [true, false]) (Bp.B.L × strType q [true, false]) ℂ)
    {F₀ : Matrix (G × strType q [true, false]) (G × strType q (realPow (wordLen Bp.B.X.word) ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (realPow (wordLen Bp.B.X.word) ++ [true, false]) [true, false]
      F₀) {s : ℂ} (hs : s ≠ 0)
    (hB3 : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (realPow (wordLen Bp.B.X.word)) [true, false] *
      (bundleRho M Bp.B ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    FinitePowerRays (famGram (placeSlice υ)) :=
  secondWireBundleAct_finitePowerRays_of_string M xfer roots conj keep positive d Bp.B hF₀ hs hB3

end Actual

end SymPlGH.Paper.Section15Steps
