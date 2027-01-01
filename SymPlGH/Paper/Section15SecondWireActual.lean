module

public import SymPlGH.Paper.Section15BundlesLabelsActActual
public import SymPlGH.Paper.Section15SecondWirePsi

/-!
# Lemma 15.17(a), `J′`: the slices of the action `υ′` on the wire `V Vᵛ` are realisable

The mirror of `Section15BundlesLabelsActActual` for the wire `V Vᵛ`, read as the string of legs `[true, false]` of the
shore (`dualDoubledWC`). An action of the bundle of `J′` read on the realisation of the bundle by a realisable map
between strings of legs (`pairReadV`) has a nonzero multiple of its adjoint coaction in the bank, at the chart of the
wire `V Vᵛ` and the normalized chart of the bundle (`secondWireAct_adj_mem_of_string`); the Gram of its slices then has
finitely many power rays (`secondWireAct_finitePowerRays_of_string`). For the action `υ′` of the bundle of `J′`
(`secondWireAction`) this is the realisability of its slices, given its string form (`secondWireAction_slices_actual`,
`secondWireAction_finitePowerRays`).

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

section Doubled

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

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The wire `V Vᵛ`** as the string of legs `[true, false]` of the shore. -/
abbrev dualDoubledWC : WordChart (FramedCyclicPresentation.localPalette D period) (strType q [true, false]) :=
  (shoreKindCharts M).legString [true, false]

/-- The word of the wire `V Vᵛ`: the pin word of its string. -/
abbrev dualDoubledAmb : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  wordChartPinWord (dualDoubledWC M).k fun i => ((dualDoubledWC M).side i, (dualDoubledWC M).current i)

theorem dualDoubledAmb_fits : (dualDoubledWC M).Fits (dualDoubledAmb M) := WordChart.fits_wordChartPinWord _

/-- **The chart of the wire `V Vᵛ`** on its word. -/
abbrev dualDoubledAmbChart : Matrix (Fin (len (dualDoubledAmb M)) → Fin q ⊕ Fin q) (strType q [true, false]) ℂ :=
  (dualDoubledWC M).chartOn (dualDoubledAmb_fits M)

theorem dualDoubledAmbChart_iso : (dualDoubledAmbChart M)ᴴ * dualDoubledAmbChart M = 1 := WordChart.chartOn_iso _ _

include C positive in
/-- The identity of the wire `V Vᵛ` is realisable. -/
theorem dualDoubledWC_wire : (dualDoubledWC M).Realisable (dualDoubledWC M) 1 :=
  legString_wire (M := M) C positive [true, false]

/-- **An action between strings of legs read on the wire `V Vᵛ`**: `F` from `𝒪 ⊗ T V Vᵛ` to `𝒪 ⊗ V Vᵛ`, after the
concatenation `ε_{T, V Vᵛ}` with the unit inserted before `V Vᵛ`, read by `𝟙^*` at the output. -/
def pairReadV (T : List Bool) (F : Matrix (G × strType q [true, false]) (G × strType q (T ++ [true, false])) ℂ) :
    Matrix (strType q [true, false]) ((G × strType q T) × strType q [true, false]) ℂ :=
  (unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))ᴴ * F *
      strConcat (shoreKindCharts M) bundleSort T [true, false] *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))

theorem pairReadV_smul (T : List Bool) (c : ℂ)
    (F : Matrix (G × strType q [true, false]) (G × strType q (T ++ [true, false])) ℂ) :
    pairReadV M T (c • F) = c • pairReadV M T F := by
  unfold pairReadV
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

include xfer roots conj keep positive in
/-- **The action between strings of legs read on the wire `V Vᵛ` is realisable** when `F` is. -/
theorem pairReadV_realisable (T : List Bool)
    {F : Matrix (G × strType q [true, false]) (G × strType q (T ++ [true, false])) ℂ}
    (hF : (shoreKindCharts M).Realisable bundleSort (T ++ [true, false]) [true, false] F) :
    (((LC).tensor (Ls T)).tensor (dualDoubledWC M)).Realisable (dualDoubledWC M) (pairReadV M T F) := by
  have hLs := legString_wire (M := M) C positive [true, false]
  have hLT := WordChart.Realisable.one_tensor_one (listChart_wire (M := M) xfer positive bundleSort)
    (legString_wire (M := M) C positive T)
  have hu := unitIns_bundle_realisable M xfer roots hLs
  have h := (((hLT.tensor hu).comp (concatsRealisable_kinds M xfer roots conj keep bundleSort positive T
    [true, false])).comp hF).comp (hu.adjoint C conj keep)
  refine h.of_eq ?_
  unfold pairReadV
  simp only [Matrix.mul_assoc]

/-- **The string action read on a realisation is `pairReadV` after the realisation**: if
`υ(o)(l, i) = Σ_g (F ε (ρ ⊗ (𝟙 ⊗ ·)))((g, o), (l, i))`, then `υ = pairReadV F (ρ ⊗ 1)`. -/
theorem act_eq_pairReadV {L : Type} [Fintype L] [DecidableEq L] (T : List Bool)
    (F : Matrix (G × strType q [true, false]) (G × strType q (T ++ [true, false])) ℂ)
    (ρ : Matrix (G × strType q T) L ℂ) (υ : Matrix (strType q [true, false]) (L × strType q [true, false]) ℂ)
    (h : ∀ o l i, υ o (l, i) = ∑ g, (F * strConcat (shoreKindCharts M) bundleSort T [true, false] *
      (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    υ = pairReadV M T F * (ρ ⊗ₖ (1 : Matrix (strType q [true, false]) (strType q [true, false]) ℂ)) := by
  have h2 : pairReadV M T F * (ρ ⊗ₖ (1 : Matrix (strType q [true, false]) (strType q [true, false]) ℂ)) =
      (unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))ᴴ *
        (F * strConcat (shoreKindCharts M) bundleSort T [true, false] *
          (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) := by
    unfold pairReadV
    rw [Matrix.mul_assoc _ ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h2]
  ext o ⟨l, i⟩
  rw [h, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single o]
  · simp [unitIns, Matrix.conjTranspose_apply]
  · intro s _ hs
    simp only [unitIns, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg hs, star_zero, zero_mul]
  · simp

end Doubled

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

/-- **The adjoint coaction of an action of the bundle of `J′` on `V Vᵛ` read on its realisation by a realisable
string map is a nonzero multiple of a member** at the chart of the wire `V Vᵛ` and the normalized chart of the bundle. -/
theorem secondWireAct_adj_mem_of_string (hpc : IsPlace M bundleSort pc)
    {υ : Matrix (strType q [true, false])
      ((pairLoopsBundle M xfer roots conj keep positive d hpc false).L × strType q [true, false]) ℂ}
    {F₀ : Matrix (G × strType q [true, false])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc false ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc false ++
      [true, false]) [true, false] F₀) {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (pairRealStr M xfer roots conj keep positive d hpc false) [true, false] *
      (pairReal M xfer roots conj keep positive d hpc false ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc false).L × strType q [true, false]) y =>
        (placeSlice υ cy.1)ᴴ cy.2 y : Matrix _ (strType q [true, false]) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.word)))
          (shores (dualDoubledAmb M))) (currents (dualDoubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.word)))
          (currents (dualDoubledAmb M))) (dualDoubledAmbChart M)
        (orderedProductChart (bundleChartA M (pairLoopsBundle M xfer roots conj keep positive d hpc false))
          (dualDoubledAmbChart M)) := by
  have hυ := act_eq_pairReadV M _ _ _ _ h
  rw [pairReadV_smul, Matrix.smul_mul] at hυ
  exact bundleAdjAct_mem_of_factor M (pairLoopsBundle M xfer roots conj keep positive d hpc false) (dualDoubledWC M)
    (dualDoubledWC_wire M positive (C := C)) (dualDoubledAmb_fits M) _
    (pairReadV_realisable M xfer roots conj keep positive _ hF₀) hs hυ

/-- **The Gram of the slices of such an action has finitely many power rays** (Section 13, the powers rule). -/
theorem secondWireAct_finitePowerRays_of_string (hpc : IsPlace M bundleSort pc)
    {υ : Matrix (strType q [true, false])
      ((pairLoopsBundle M xfer roots conj keep positive d hpc false).L × strType q [true, false]) ℂ}
    {F₀ : Matrix (G × strType q [true, false])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc false ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc false ++
      [true, false]) [true, false] F₀) {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (pairRealStr M xfer roots conj keep positive d hpc false) [true, false] *
      (pairReal M xfer roots conj keep positive d hpc false ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    FinitePowerRays (famGram (placeSlice υ)) := by
  obtain ⟨k, hk, hN⟩ := secondWireAct_adj_mem_of_string M xfer roots conj keep positive d hpc hF₀ hs h
  exact famGram_finitePowerRays_of_adjMem C finite conj keep
    (bundleChartA_iso M (pairLoopsBundle M xfer roots conj keep positive d hpc false)) (dualDoubledAmbChart_iso M)
    υ hk hN

variable (lxfer : LocalToFine D period M.X hl hr)

include lxfer in
/-- **Lemma 15.17(a), `J′`: the slices of `υ′` are realisable** (Lemma 15.68 for `J′`): given the string form of `υ′`
(a realisable map `F₀` between strings of legs, read on the realisation of the bundle of `J′`, with a nonzero scale), a
nonzero multiple of the adjoint coaction `(l, y) ↦ υ′_l^*(y, ·)` is a member, from the wire `V Vᵛ` to the bundle
beside it, at the normalized chart of the bundle. -/
theorem secondWireAction_slices_actual (hpc : IsPlace M bundleSort pc)
    {F₀ : Matrix (G × strType q [true, false])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc false ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc false ++
      [true, false]) [true, false] F₀) {s : ℂ} (hs : s ≠ 0)
    (hB3 : ∀ o l i, secondWireAction M xfer roots conj keep positive d hpc o (l, i) =
      ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
        (pairRealStr M xfer roots conj keep positive d hpc false) [true, false] *
        (pairReal M xfer roots conj keep positive d hpc false ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    ∃ k : ℂ, k ≠ 0 ∧
      k • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc false).L × strType q [true, false]) y =>
        (placeSlice (secondWireAction M xfer roots conj keep positive d hpc) cy.1)ᴴ cy.2 y :
          Matrix _ (strType q [true, false]) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (dualDoubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.word)))
          (shores (dualDoubledAmb M))) (currents (dualDoubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.word)))
          (currents (dualDoubledAmb M))) (dualDoubledAmbChart M)
        (orderedProductChart (bundleChartA M (pairLoopsBundle M xfer roots conj keep positive d hpc false))
          (dualDoubledAmbChart M)) :=
  secondWireAct_adj_mem_of_string M xfer roots conj keep positive d hpc hF₀ hs hB3

include lxfer in
/-- **The Gram of the slices of `υ′` has finitely many power rays** (Lemma 15.68 for `J′`, the powers rule), given
its string form. -/
theorem secondWireAction_finitePowerRays (hpc : IsPlace M bundleSort pc)
    {F₀ : Matrix (G × strType q [true, false])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc false ++ [true, false])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc false ++
      [true, false]) [true, false] F₀) {s : ℂ} (hs : s ≠ 0)
    (hB3 : ∀ o l i, secondWireAction M xfer roots conj keep positive d hpc o (l, i) =
      ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
        (pairRealStr M xfer roots conj keep positive d hpc false) [true, false] *
        (pairReal M xfer roots conj keep positive d hpc false ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [true, false]))) (g, o) (l, i)) :
    FinitePowerRays (famGram (placeSlice (secondWireAction M xfer roots conj keep positive d hpc))) :=
  secondWireAct_finitePowerRays_of_string M xfer roots conj keep positive d hpc hF₀ hs hB3

end Actual

end SymPlGH.Paper.Section15Steps
