module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Concrete
public import SymPlGH.Paper.Section15StepsLiftsAnchorBraid
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsLiftsInverseConcrete
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsHolds
public import SymPlGH.Paper.Section15StepsLiftsLiftedVectorExists
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsLiftsRealUnitPassedRules
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations
public import SymPlGH.Paper.Section15GradeZeroKeeps

/-!
# Section 15.11, Lemma 15.49 ((10e)), proof: the anchor rule for every object of grade zero

The anchor rule (15.anchor) for the passage of the lift of an object `Y` of grade zero read through its realisation
is first proved for the lift `W^♮` of the string of `Y`, where the vector `𝟙` lies in the part of grade zero and its
lift is the lifted unit; it is then compressed to `Y` by the lift `ι^♮` of the inclusion, `ρ_Y = ρ_W ι^♮`
(Lemma 15.46): the passage of `Y` read through `ρ_Y` is that of `W` read through `ρ_W` after the concatenated range
projection of `ρ_Y`, which the lift of `X` passes by (L1) and (L4). No condition on `ι^* 𝟙` is needed.

* `isUnitRealisation_of_unit`: a realisation that carries the lifted unit to a positive multiple of `U` carries it
  to the same multiple of `E U`.
* `Corner.bothSides_anchor_range`: the anchor rule at the passages of Lemma 15.39, for every object of grade zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Zo : Type} [Fintype Zo] [DecidableEq Zo]
  {cZ : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Zo)
    (Zo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **A realisation carrying the lifted unit to a positive multiple of the realised unit** carries it to the same
multiple of the realised unit cut by its range. -/
theorem isUnitRealisation_of_unit (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Zo cZ) (v : Zo → ℂ) (n : ℕ)
    (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν)
    (hu : ∀ u, IsLiftedVector Y v u → ∃ c : ℝ, 0 < c ∧ ρ * u = (c : ℂ) • realUnitPow M sort pc n) :
    IsUnitRealisation Y v n ρ ν := by
  refine ⟨hρ, fun u hv => ?_⟩
  obtain ⟨c, hc, hρu⟩ := hu u hv
  refine ⟨c, hc, ?_⟩
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.1)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hU : realUnitPow M sort pc n = (c : ℂ)⁻¹ • (ρ * u) := by
    rw [hρu, smul_smul, inv_mul_cancel₀ hc', one_smul]
  rw [hU, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc ρ ρᴴ ρ, hρ.2.1, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, smul_smul, Matrix.smul_mul, smul_smul]
  rw [show (c : ℂ) * (c : ℂ)⁻¹ * (ν : ℂ)⁻¹ * ν = 1 by field_simp, one_smul]

end Generic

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
  (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (Corner.stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (Corner.p1C M) (Corner.colCut M))
  {N : ℕ} {sort : Fin (N + 1) → Bool}

namespace Corner

include hR hC in
/-- **The anchor rule for the passages of a lift of grade zero read through its realisation** (Lemma 15.49, proof),
at the passages of Lemma 15.39: for the lift `Y` of `X` at `c` and the lift `Y₂` of any object `X'` of grade zero at
`c'`, with the realisation read out of its string, (15.anchor) holds for every string `T` of legs. -/
theorem bothSides_anchor_range (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₂ : Lifted X') (T : List Bool) :
    anchorRule Y (realPow (wordLen X'.word) ++ T) (T ++ realPow (wordLen X'.word))
      (realisedPassage Y₂ (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) T) := by
  have h39 := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc
  have h39' := finePasses39_bothSides M xfer roots conj keep positive d hR hC sort hpc'
  have hSH := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc
  have hex' := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc'
  obtain ⟨Yw⟩ := hex'.2 X'.word
  obtain ⟨il₂, hil₂⟩ := isLiftOf_incl_exists xfer conj keep hpc' Y₂ Yw
  have hJ' := bothSides_stringReadout M xfer roots conj keep positive d hpc' hex'.2
  obtain ⟨hρY, hUR, -⟩ := realisation_range_holds M xfer roots conj keep d sort h39' Y₂ Yw il₂ hpc' hJ' hil₂
  have hL1 := bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y
  have hL3 : rule_L3 Y (bothSidesFP M xfer roots conj keep positive d sort hpc) :=
    bothSides_rule_L3 M lxfer xfer roots conj keep positive d hpc Y
  have hL4 := rule_L4_shore lxfer xfer roots conj keep positive hpc Y
  have hL5 : rule_L5 Y := bothSides_rule_L5 M lxfer xfer roots conj keep positive d hpc Y
  -- the string of `X'`: its realisation carries its lifted unit, which passes every string
  set ρW := realOfString (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Yw
    with hρW
  have hW : IsUnitRealisation Yw (fun _ => 1) (wordLen X'.word) ρW (placeScale pair X'.word) :=
    isUnitRealisation_of_unit Yw _ _ ρW _ (hJ'.1.1 X'.word Yw).1 (hJ'.1.1 X'.word Yw).2
  obtain ⟨uW, huW⟩ := liftedString_unit_exists hpc' h39' Yw
  obtain ⟨ξ⟩ := stringWire_nonempty d X'.word
  have hvecW : ∀ T', LiftedVectorPasses Yw uW T' := fun T' =>
    liftedVectorPasses_of_transparent hpc' Yw T' _ uW huW fun s => by
      have h := cutStringThrough_ones h39' X'.word T' s
      simp only [one_mul, mul_one]
      exact h
  have hancW := anchor_braid_places Y (bothSidesFP M xfer roots conj keep positive d sort hpc) hL1 hL3 hL4 hL5
    (liftPassage_empty_of_place hpc Y) (realisableCentralProjection_place M xfer roots conj keep positive hpc) hSH.1
    hpc' Yw (wordLen X'.word) ρW (placeScale pair X'.word) (fun _ => 1) ξ one_ne_zero hW uW huW hvecW
    (isPlace_letterFacts M sort pc' hpc').2.1
    (realUnitPow_passed_of_rules lxfer xfer roots conj keep hpc' hpc h39 hSH Y hL3 hL5 _)
    (string_passagesRealised M xfer roots conj keep d sort positive hpc' X'.word Yw) T
  -- compressed to `X'` by the lift of its inclusion
  have hR2 : Yw.R T * (il₂ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort × strType q T) ((shoreFamily M).Tup sort × strType q T) ℂ) ⊗ₖ il₂) *
        Y₂.R T :=
    isLiftOf_passage hpc' hil₂ T (GradeZeroRange.cutStringThrough_incl X' (GradeZeroRange.keepsAll xfer conj keep X') T)
  rw [hρY]
  rw [hρY] at hUR
  exact anchor_braid_compress Y hL1 hL4 Yw Y₂ ρW (placeScale pair X'.word) hW.1 il₂ (placeScale pair X'.word) hUR.1 T
    hR2 hancW

end Corner

end SymPlGH.Paper.Section15Steps
