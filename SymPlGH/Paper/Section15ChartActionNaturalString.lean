module

public import SymPlGH.Paper.Section15BundlesLabelsActStringSecond
public import SymPlGH.Paper.Section15BundlesLabelsActStringRead
public import SymPlGH.Paper.Section15PiecesPrintedFamily

/-!
# Lemma 15.71: the action of the lift of `𝖠₀` read between strings of legs

Lemmas 15.68, 15.71 ((5d), the action commutes with the passages of the bundles), Lemmas 15.46, 15.57, (L5).

The action of the lift of `𝖠₀ = 𝔄 ⊗ 𝔄` on the doubled wire `Vᵛ V` (`chartAction`) is the action of a lift of an object
on the string `𝖢 𝖢` by the matrices of its coordinates, as the action `υ_J` of the bundle of `J`. With the lift of `𝖠₀`
realised by `ρ` into `𝒪 ⊗ T` (`ρ^* ρ = ν`), it becomes a map between strings of legs,
`f = ν⁻¹ υ̂ (ρ^* ⊗ 1) : 𝒪 ⊗ T Vᵛ V → 𝒪 ⊗ Vᵛ V`: the string `T Vᵛ` is split over `𝒪`, the lift is carried past `Vᵛ` by
`ψ`, and the coordinates act on `Vᵛ V` (`chartActString`).

* `chartActString_actsCommute`, `chartActString_hom`: `f` commutes with the two actions of `𝒪` and with the passages of
  the coarse codes;
* `chartActStringSecond_actsCommute`: the same for `f` renumbered to the second numbers of `𝒪 ⊗ 𝒪'`;
* `chartActRaw_realisable`: `f`, before its scale, is realisable;
* `chartAction_eq_chartActString`: `f` reads the action on the realisation.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces WordChart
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "G₄" => CodeFamily.Tup (shoreFamily M) bundleSort4
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

/-! ### The action between strings of legs -/

/-- The realised string `T` of the bundle of `𝖠₀`. -/
abbrev chartRealStr (hpc : IsPlace M bundleSort pc) : List Bool :=
  realPow (wordLen (ZA).X.word)

/-- The realisation `ρ` of the bundle of `𝖠₀`. -/
abbrev chartReal (hpc : IsPlace M bundleSort pc) :
    Matrix (G × strType q (chartRealStr M xfer roots conj keep positive d hpc)) (ZA).L ℂ :=
  bundleReal M xfer roots conj keep positive d hpc (ZA).X (ZA).i (ZA).hi (ZA).hii

/-- The scale `ν` of the realisation of the bundle of `𝖠₀`. -/
abbrev chartActScale (hpc : IsPlace M bundleSort pc) : ℂ :=
  ((placeScale pair (ZA).X.word : ℝ) : ℂ)

/-- **The lift of `𝖠₀` carried past `Vᵛ`, read on the realisation**: `ψ (ρ^* ⊗ 1)`, a map
`(𝒪 ⊗ T) ⊗ (𝒪 ⊗ Vᵛ) → (𝒪 ⊗ Vᵛ) ⊗ 𝖠₀`. -/
abbrev chartPsiZ0 (hpc : IsPlace M bundleSort pc) :
    Matrix ((G × strType q [false]) × (ZA).X.Xo)
      ((G × strType q (chartRealStr M xfer roots conj keep positive d hpc)) × (G × strType q [false])) ℂ :=
  (ZA).base.Λ.ψ *
    (((chartReal M xfer roots conj keep positive d hpc)ᴴ :
      Matrix (ZA).base.Λ.L (G × strType q (chartRealStr M xfer roots conj keep positive d hpc)) ℂ) ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

/-- The inclusion of the object of `𝖠₀` into its string `𝖢 𝖢`. -/
def chartIncl (hpc : IsPlace M bundleSort pc) : Matrix (stringWire d (pairWord true)) (ZA).X.Xo ℂ :=
  (ZA).X.incl

theorem chartIncl_eq (hpc : IsPlace M bundleSort pc) :
    chartIncl M xfer roots conj keep positive d hpc = (ZA).X.incl := rfl

/-- **The lift of `𝖠₀` carried past `Vᵛ`, read on the realisation and in the string `𝖢 𝖢`**: `(1 ⊗ ι) ψ (ρ^* ⊗ 1)`. -/
abbrev chartPsiZ (hpc : IsPlace M bundleSort pc) :
    Matrix ((G × strType q [false]) × stringWire d (pairWord true))
      ((G × strType q (chartRealStr M xfer roots conj keep positive d hpc)) × (G × strType q [false])) ℂ :=
  ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      chartIncl M xfer roots conj keep positive d hpc) *
    chartPsiZ0 M xfer roots conj keep positive d hpc

theorem chartReal_isRealisation (hpc : IsPlace M bundleSort pc) :
    IsRealisation (ZA).base (wordLen (ZA).X.word) (chartReal M xfer roots conj keep positive d hpc)
      (placeScale pair (ZA).X.word) :=
  Corner.placeRealisation_of M xfer roots conj keep positive d bundleSort hpc _

theorem chartActScale_ne (hpc : IsPlace M bundleSort pc) : chartActScale M xfer roots conj keep positive d hpc ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (chartReal_isRealisation M xfer roots conj keep positive d hpc).1.ne'

theorem chartPsiZ0_adjLeft (hpc : IsPlace M bundleSort pc) (η : G → ℂ) :
    chartPsiZ0 M xfer roots conj keep positive d hpc *
        (adjLeft (Y := strType q (chartRealStr M xfer roots conj keep positive d hpc)) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (ZA).X.Xo (ZA).X.Xo ℂ)) *
        chartPsiZ0 M xfer roots conj keep positive d hpc := by
  have hc := (realisation_comm (chartReal_isRealisation M xfer roots conj keep positive d hpc) η).2.1
  unfold chartPsiZ0
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hc, mul_kron_one, ← Matrix.mul_assoc,
    (ZA).base.Λ.ψ_left η, Matrix.mul_assoc]

theorem chartPsiZ_adjLeft (hpc : IsPlace M bundleSort pc) (η : G → ℂ) :
    chartPsiZ M xfer roots conj keep positive d hpc *
        (adjLeft (Y := strType q (chartRealStr M xfer roots conj keep positive d hpc)) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort η ⊗ₖ
          (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
        chartPsiZ M xfer roots conj keep positive d hpc := by
  unfold chartPsiZ
  rw [Matrix.mul_assoc, chartPsiZ0_adjLeft, ← Matrix.mul_assoc, ← kronOne_comm_oneKron, Matrix.mul_assoc]

theorem chartPsiZ_cut (hpc : IsPlace M bundleSort pc) :
    (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord true)) (stringWire d (pairWord true)) ℂ)) *
        chartPsiZ M xfer roots conj keep positive d hpc = chartPsiZ M xfer roots conj keep positive d hpc := by
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψ := (ZA).base.Λ.psi_cut_left hQh hQi
  unfold chartPsiZ chartPsiZ0
  rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _ (ZA).base.Λ.ψ, hψ]

/-- The action of the lift of `𝖠₀` between strings of legs, before its scale. -/
abbrev chartActRaw (hpc : IsPlace M bundleSort pc) :
    Matrix (G × strType q [false, true]) (G × strType q (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])) ℂ :=
  pairActLegs M d true *
    (chartPsiZ M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
    splitConcat M (chartRealStr M xfer roots conj keep positive d hpc)

/-- **The action of the lift of `𝖠₀` between strings of legs** (Lemmas 15.68, 15.71): `f` on `𝒪 ⊗ T Vᵛ V`, the string
split over `𝒪`, the realisation read back by `ρ^*`, the lift carried past `Vᵛ` by `ψ` and read in the string `𝖢 𝖢`, the
coordinates acting on `Vᵛ V`, scaled by `ν⁻¹`. -/
def chartActString (hpc : IsPlace M bundleSort pc) :
    Matrix (G × strType q [false, true]) (G × strType q (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])) ℂ :=
  (chartActScale M xfer roots conj keep positive d hpc)⁻¹ • chartActRaw M xfer roots conj keep positive d hpc

theorem chartActRaw_eq_smul (hpc : IsPlace M bundleSort pc) :
    chartActRaw M xfer roots conj keep positive d hpc =
      chartActScale M xfer roots conj keep positive d hpc • chartActString M xfer roots conj keep positive d hpc := by
  rw [chartActString, smul_smul, mul_inv_cancel₀ (chartActScale_ne M xfer roots conj keep positive d hpc), one_smul]

theorem chartActRaw_actsCommute (hpc : IsPlace M bundleSort pc) :
    ActsCommute M bundleSort (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
      (chartActRaw M xfer roots conj keep positive d hpc) :=
  actsCommute_of_psi M d hpc true _ (chartPsiZ_adjLeft M xfer roots conj keep positive d hpc)
    (chartPsiZ_cut M xfer roots conj keep positive d hpc)

theorem chartActString_actsCommute (hpc : IsPlace M bundleSort pc) :
    ActsCommute M bundleSort (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
      (chartActString M xfer roots conj keep positive d hpc) := fun η =>
  actsCommute_smul_of M _ _ (chartActRaw_actsCommute M xfer roots conj keep positive d hpc η)

/-! ### Naturality for the coarse codes -/

/-- **The lift of `𝖠₀` carried past `Vᵛ`, read on the realisation and in the string, is a map of carriers for the coarse
codes.** -/
theorem chartPsiZ_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom ((legStrCar M (chartRealStr M xfer roots conj keep positive d hpc)).tensor (legStrCar M [false]))
      ((legStrCar M [false]).tensor (wordCarrier M d (pairWord true))) (chartPsiZ M xfer roots conj keep positive d hpc) := by
  refine hom_of_commutesPass M fun c => ?_
  set BB := ZA
  have hρ : CodeFamily.Carrier.Hom (bundleCodeCarrier M xfer roots conj keep positive d BB)
      (legStrCar M (chartRealStr M xfer roots conj keep positive d hpc))
      (chartReal M xfer roots conj keep positive d hpc) :=
    liftReal_hom M xfer roots conj keep positive d (n := 0) bundleSort hpc BB.X BB.i BB.hi BB.hii
  have a1 : CommutesPass (successiveCarrierPassage ((legStrCar M (chartRealStr M xfer roots conj keep positive d hpc)).pass c)
        ((legHCarrier M bundleSort).pass c))
      (successiveCarrierPassage ((bundleCodeCarrier M xfer roots conj keep positive d BB).pass c)
        ((legHCarrier M bundleSort).pass c))
      ((chartReal M xfer roots conj keep positive d hpc)ᴴ ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
          ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ)) :=
    (commutesPass_of_hom M hρ.adjoint c).passKron (CommutesPass.passOne (cX := (legHCarrier M bundleSort).pass c))
  have a2 := psi_code M xfer roots conj keep positive d BB c
  have hX : CommutesPass (objCodePass M xfer roots conj keep positive d BB c) ((wordCarrier M d (pairWord true)).pass c)
      (chartIncl M xfer roots conj keep positive d hpc) :=
    commutesPass_dispCompress _ _ BB.X.iso (coarse_objectComm M xfer roots conj keep positive d bundleSort hpc BB.X c)
  have a3 : CommutesPass (successiveCarrierPassage ((legHCarrier M bundleSort).pass c)
        (objCodePass M xfer roots conj keep positive d BB c))
      (successiveCarrierPassage ((legHCarrier M bundleSort).pass c) ((wordCarrier M d (pairWord true)).pass c))
      ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [false])
          ((shoreFamily M).Tup bundleSort × strType q [false]) ℂ) ⊗ₖ
        chartIncl M xfer roots conj keep positive d hpc) :=
    (CommutesPass.passOne (cX := (legHCarrier M bundleSort).pass c)).passKron hX
  have h := a1.passComp (a2.passComp a3)
  unfold chartPsiZ chartPsiZ0
  rw [← Matrix.mul_assoc]
  exact h

/-- **The action between strings of legs is the action at the place after the padding.** -/
theorem chartActRaw_eq_cut (hpc : IsPlace M bundleSort pc) :
    chartActRaw M xfer roots conj keep positive d hpc =
      hatPairCut M d (pc := pc) true * (chartPsiZ M xfer roots conj keep positive d hpc ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        splitConcat M (chartRealStr M xfer roots conj keep positive d hpc) := by
  unfold chartActRaw
  rw [pairActLegs_cut M d hpc true _ (chartPsiZ_cut M xfer roots conj keep positive d hpc)]
  unfold hatPairCut pairActLegs
  rw [Matrix.mul_assoc (strConcat (shoreKindCharts M) bundleSort [false] [true] * hatPair M d true) _ (_ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)),
    ← Matrix.mul_kronecker_mul, chartPsiZ_cut, Matrix.mul_one, Matrix.mul_assoc _ (_ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- **The action between strings of legs, before its scale, is natural for the coarse codes.** -/
theorem chartActRaw_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom (legStrCar M (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]))
      (legStrCar M [false, true]) (chartActRaw M xfer roots conj keep positive d hpc) := by
  have hS := splitConcat_hom M (chartRealStr M xfer roots conj keep positive d hpc)
  have hK : CodeFamily.Carrier.Hom
      (((legStrCar M (chartRealStr M xfer roots conj keep positive d hpc)).tensor (legStrCar M [false])).tensor (legStrCar M [true]))
      (((legStrCar M [false]).tensor (wordCarrier M d (pairWord true))).tensor (legStrCar M [true]))
      (chartPsiZ M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
    (chartPsiZ_hom M xfer roots conj keep positive d hpc).kron (CodeFamily.Carrier.Hom.id (legStrCar M [true]))
  have h := (hS.comp hK).comp (hatPair_cut_hom M d hpc true)
  rw [chartActRaw_eq_cut]
  simpa only [Matrix.mul_assoc] using h

/-- **The action between strings of legs is natural for the coarse codes.** -/
theorem chartActString_hom (hpc : IsPlace M bundleSort pc) :
    CodeFamily.Carrier.Hom (legStrCar M (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]))
      (legStrCar M [false, true]) (chartActString M xfer roots conj keep positive d hpc) :=
  CodeFamily.Carrier.Hom.smul _ (chartActRaw_hom M xfer roots conj keep positive d hpc)

/-! ### The action at the second numbers -/

/-- **The action renumbered to the second numbers of `𝒪 ⊗ 𝒪'`**: the base lists carried to the second numbers by the
further lists and the block braid. -/
abbrev chartActStringSecond (hpc : IsPlace M bundleSort pc) :
    Matrix (G₄ × strType q [false, true]) (G₄ × strType q (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])) ℂ :=
  secondNumbersMap bundleSort ((shoreKindCharts M).strCarrier (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]))
    ((shoreKindCharts M).strCarrier [false, true]) (chartActString M xfer roots conj keep positive d hpc)

theorem chartActStringSecond_eq_pairHat (hpc : IsPlace M bundleSort pc) :
    chartActStringSecond M xfer roots conj keep positive d hpc =
      pairHat bundleSort (chartActString M xfer roots conj keep positive d hpc) :=
  secondNumbersMap_eq_pairHat bundleSort _ _ _ (chartActString_hom M xfer roots conj keep positive d hpc)

/-- **The action read at the second numbers commutes with the two actions of `𝒪 ⊗ 𝒪'`.** -/
theorem chartActStringSecond_actsCommute (hpc : IsPlace M bundleSort pc) :
    ActsCommute M bundleSort4 (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true]) [false, true]
      (chartActStringSecond M xfer roots conj keep positive d hpc) := by
  rw [chartActStringSecond_eq_pairHat]
  exact pairHat_actsCommute (shoreFamily_mixedLiteral (M := M))
    (chartActString_actsCommute M xfer roots conj keep positive d hpc) (chartActString_hom M xfer roots conj keep positive d hpc)

/-- **The adjoint of the action read at the second numbers commutes with the right actions of `𝒪 ⊗ 𝒪'`.** -/
theorem chartActStringSecond_adj_adjRight (hpc : IsPlace M bundleSort pc) (η : G₄ → ℂ) :
    (chartActStringSecond M xfer roots conj keep positive d hpc)ᴴ *
        adjRight (shoreFamily M) bundleSort4 ((shoreKindCharts M).strCarrier [false, true]) η =
      adjRight (shoreFamily M) bundleSort4
          ((shoreKindCharts M).strCarrier (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])) η *
        (chartActStringSecond M xfer roots conj keep positive d hpc)ᴴ :=
  adj_adjRight_of_actsCommute M (chartActStringSecond_actsCommute M xfer roots conj keep positive d hpc) η

/-! ### Realisability -/

/-- A lift of the string `𝖢 𝖢` of `𝖠₀` (the four letters) at the place. -/
noncomputable abbrev chartStrLift (hpc : IsPlace M bundleSort pc) :
    LiftedString (M := M) (d := d) (sort := bundleSort) (pc := pc)
      (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) (ZA).X.word :=
  Classical.choice ((Corner.bothSides_lifts_exist M xfer roots conj keep positive d
    (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
    (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) hpc).2 _)

/-- The realisation `ρ_W = J_W A_W` of the lift of the string of `𝖠₀`. -/
abbrev chartStrReal (hpc : IsPlace M bundleSort pc) :
    Matrix (G × strType q (chartRealStr M xfer roots conj keep positive d hpc))
      (chartStrLift M xfer roots conj keep positive d hpc).Λ.L ℂ :=
  realOfString (placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc))
    (chartStrLift M xfer roots conj keep positive d hpc)

/-- **The lift of the string carried past `Vᵛ`, read on the realisation**: `ψ_W (ρ_W^* ⊗ 1)`. -/
abbrev chartPsiReal (hpc : IsPlace M bundleSort pc) :
    Matrix ((G × strType q [false]) × stringWire d (pairWord true))
      ((G × strType q (chartRealStr M xfer roots conj keep positive d hpc)) × (G × strType q [false])) ℂ :=
  (chartStrLift M xfer roots conj keep positive d hpc).Λ.ψ *
    ((chartStrReal M xfer roots conj keep positive d hpc)ᴴ ⊗ₖ
      (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))

theorem chartStrReal_isRealisation (hpc : IsPlace M bundleSort pc) :
    IsRealisation (chartStrLift M xfer roots conj keep positive d hpc) (wordLen (ZA).X.word)
      (chartStrReal M xfer roots conj keep positive d hpc) (placeScale pair (ZA).X.word) :=
  ((Corner.bothSides_stringReadout M xfer roots conj keep positive d hpc
    (Corner.bothSides_lifts_exist M xfer roots conj keep positive d
      (Corner.bothSides_capConcat_rows M xfer roots conj keep positive)
      (Corner.bothSides_capConcat_cols M xfer roots conj keep positive) hpc).2).1.1 _ _).1

include xfer roots conj keep positive in
/-- **The padding `ψ_W (ρ_W^* ⊗ 1)` of the string of `𝖠₀` is realisable** (Lemma 15.46). -/
theorem chartPsiReal_realisable (hpc : IsPlace M bundleSort pc) :
    (((LC).tensor (Ls (chartRealStr M xfer roots conj keep positive d hpc))).tensor ((LC).tensor (Ls [false]))).Realisable
      (((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord true)))
      (chartPsiReal M xfer roots conj keep positive d hpc) :=
  paddingPsi_realisable M xfer conj keep bundleSort (unitRealisable_kinds M xfer roots bundleSort)
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) positive (stringWC_wire M xfer d _)
    (chartStrLift M xfer roots conj keep positive d hpc) _ _
    ((Corner.bothSides_realisations_realisable_sort M xfer roots conj keep positive d hpc).2.1 _)
    (legHs_realisable M xfer roots conj keep bundleSort positive hpc)
    (legMs_realisable M xfer roots conj keep bundleSort positive hpc) (place_leg_facts M bundleSort hpc).1
    (cutStringThrough_realisable M xfer roots conj keep d bundleSort positive hpc [] _)

/-- **The padding of the object read in its string is that of the string, cut to the range of the object**:
`(1 ⊗ ι) ψ (ρ^* ⊗ 1) = ψ_W (ρ_W^* ⊗ 1) (ν⁻¹ ρ ρ^* ⊗ 1)`. -/
theorem chartPsiZ_eq (hpc : IsPlace M bundleSort pc) :
    chartPsiZ M xfer roots conj keep positive d hpc =
      chartPsiReal M xfer roots conj keep positive d hpc *
        ((((placeScale pair (ZA).X.word : ℝ) : ℂ)⁻¹ •
          (chartReal M xfer roots conj keep positive d hpc * (chartReal M xfer roots conj keep positive d hpc)ᴴ)) ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := by
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc (ZA).base (chartStrLift M xfer roots conj keep positive d hpc)
  have hρ : chartReal M xfer roots conj keep positive d hpc = chartStrReal M xfer roots conj keep positive d hpc * il :=
    realOf_eq_realOfString_mul hpc _ _ _ il hil
  obtain ⟨hν, hg, -⟩ := chartStrReal_isRealisation M xfer roots conj keep positive d hpc
  have hν' : ((placeScale pair (ZA).X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hν)
  set ρ := chartStrReal M xfer roots conj keep positive d hpc with hρdef
  set ν := ((placeScale pair (ZA).X.word : ℝ) : ℂ) with hνdef
  have key : ρᴴ * (ν⁻¹ • (ρ * il * (ρ * il)ᴴ)) = il * (ρ * il)ᴴ := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hν', one_smul]
  unfold chartPsiZ chartPsiZ0 chartPsiReal
  rw [hρ, Matrix.mul_assoc (chartStrLift M xfer roots conj keep positive d hpc).Λ.ψ, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, key, mul_kron_one, ← Matrix.mul_assoc (chartStrLift M xfer roots conj keep positive d hpc).Λ.ψ,
    hil.2.2, Matrix.mul_assoc]
  rfl

include xfer roots conj keep positive in
/-- **The padding of the object read in its string is realisable.** -/
theorem chartPsiZ_realisable (hpc : IsPlace M bundleSort pc) :
    (((LC).tensor (Ls (chartRealStr M xfer roots conj keep positive d hpc))).tensor ((LC).tensor (Ls [false]))).Realisable
      (((LC).tensor (Ls [false])).tensor (stringWC M (d := d) (pairWord true)))
      (chartPsiZ M xfer roots conj keep positive d hpc) := by
  have hR := (chartReal_isRealisation M xfer roots conj keep positive d hpc).2.2.2
  have hH := (listChart_wire (M := M) xfer positive bundleSort).tensor_one (legString_wire (M := M) C positive [false])
  refine ((hR.tensor hH).comp (chartPsiReal_realisable M xfer roots conj keep positive d hpc)).of_eq ?_
  rw [chartPsiZ_eq]

include xfer roots conj keep positive in
/-- **The action of the lift of `𝖠₀` between strings of legs, before its scale, is realisable** (Lemmas 15.68, 15.71). -/
theorem chartActRaw_realisable (hpc : IsPlace M bundleSort pc) :
    (shoreKindCharts M).Realisable bundleSort (chartRealStr M xfer roots conj keep positive d hpc ++ [false, true])
      [false, true] (chartActRaw M xfer roots conj keep positive d hpc) :=
  (splitConcat_realisable M xfer roots conj keep positive _).comp
    (pairActLegs_kron_realisable M xfer roots conj keep positive d hpc true _
      (chartPsiZ_cut M xfer roots conj keep positive d hpc) (chartPsiZ_realisable M xfer roots conj keep positive d hpc))

/-! ### The action read on the realisation -/

/-- **The action of a lift on the doubled wire, read on a realisation** (Lemmas 15.68, 15.71): for a lift `Y` of an
object on the string `𝖢 𝖢` with inclusion `ι`, realised by `ρ` (`ρ^* ρ = ν`), the action `υ` of the lift by the
matrices of its coordinates is `υ(l)(o, i) = Σ_g (f ε (ρ ⊗ 𝟙))((g, o), (l, i))`, with
`f = ν⁻¹ υ̂ ((1 ⊗ ι) ψ (ρ^* ⊗ 1) ⊗ 1) ε^*`. -/
theorem liftPairAct_eq_actString (hpc : IsPlace M bundleSort pc) (b : Bool) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (incl : Matrix (stringWire d (pairWord b)) Xo ℂ)
    {n : ℕ} (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) {ν : ℝ} (hR : IsRealisation Y n ρ ν)
    (o i : Fin q × Fin q) (l : Y.Λ.L) :
    liftPairAct Y (pairHatAct d b incl) o (l, i) =
      ∑ g : G, (((ν : ℂ)⁻¹ • (pairActLegs M d b *
          ((((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
            (Y.Λ.ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) * splitConcat M (realPow n))) *
        strConcat (shoreKindCharts M) bundleSort (realPow n) [false, true] *
        (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true])))
        (g, doubledLegEquiv q o) (l, doubledLegEquiv q i) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψB := psi_balance hpc Y
  have hψc := Y.Λ.psi_cut_right hQh hQi
  have hψl := Y.Λ.psi_cut_left hQh hQi
  have hZcut : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
        (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (Y.Λ.ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)))) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) *
          (Y.Λ.ψ * (ρᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))) := by
    rw [← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc, ← Matrix.mul_assoc _ Y.Λ.ψ, hψl]
  have hcut := pairActLegs_cut M d hpc b _ hZcut
  have key := act_split_unitIns M c₀ hc₀ (realPow n) (pairActLegs M d b) incl Y.Λ.ψ Y.Λ.bim.r ρ (ν : ℂ)
    hψB hψc (fun η => (realisation_comm hR η).2.2.2) hR.2.1 hcut
  rw [Matrix.smul_mul, Matrix.smul_mul, key]
  have hΦ : (legHs (shoreKindCharts M) bundleSort pc ⊗ₖ
      (1 : Matrix (stringWire d (pairWord b)) (stringWire d (pairWord b)) ℂ)) *
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) * Y.Λ.ψ *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) =
      ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) * Y.Λ.ψ *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_comm_oneKron, Matrix.mul_assoc _ _ Y.Λ.ψ, hψl]
  have hlp : liftPastDual Y = Y.Λ.ψ *
      ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false])) := by
    unfold liftPastDual
    rw [freeR_eq_freeRA hM, freeRA, ← Matrix.mul_assoc, hψB]
  have hent : ∀ (p : G × strType q [false]) (w : stringWire d (pairWord b)) (z : Y.Λ.L × strType q [false]),
      (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ incl) * Y.Λ.ψ *
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false]))) (p, w) z =
      ∑ x, incl w x * liftPastDual Y (p, x) z := by
    intro p w z
    rw [hlp, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hp), zero_mul, zero_mul]) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast hR.1.ne'
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, id, smul_eq_mul, legSplit, doubledLegEquiv,
    Equiv.coe_fn_mk]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  erw [sum_pairActLegs_apply M d hpc b c₀ hc₀ _ hΦ o.1 o.2 i.2 (l, (i.1, ()))]
  have hk : ∀ ν X : ℂ, ν ≠ 0 → ν⁻¹ * (ν * X) = X := fun ν X h => by
    rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
  refine Eq.trans ?_ (hk _ _ hν).symm
  simp only [liftPairAct, Matrix.of_apply]
  simp only [hent]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [pairHatAct, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by ring

/-- **Lemma 15.71: the action of the lift of `𝖠₀` on the doubled wire is the action between strings of legs read on the
realisation**: `υ(l)(o, i) = Σ_g (f ε (ρ ⊗ 𝟙))((g, o), (l, i))`, `f` the action `chartActString` on `𝒪 ⊗ T Vᵛ V`, `ε`
the concatenation of `T` and the doubled wire, and `ρ` the realisation of the bundle. -/
theorem chartAction_eq_chartActString (hpc : IsPlace M bundleSort pc) (o i : Fin q × Fin q) (l : (ZA).L) :
    liftPairAct (ZA).base (pairHatAct d true (chartIncl M xfer roots conj keep positive d hpc)) o (l, i) =
      ∑ g : G, (chartActString M xfer roots conj keep positive d hpc *
        strConcat (shoreKindCharts M) bundleSort (chartRealStr M xfer roots conj keep positive d hpc) [false, true] *
        (chartReal M xfer roots conj keep positive d hpc ⊗ₖ
          unitIns (F := shoreFamily M) bundleSort (strType q [false, true])))
        (g, doubledLegEquiv q o) (l, doubledLegEquiv q i) :=
  liftPairAct_eq_actString M d hpc true (ZA).base (chartIncl M xfer roots conj keep positive d hpc)
    (chartReal M xfer roots conj keep positive d hpc) (chartReal_isRealisation M xfer roots conj keep positive d hpc) o i l

end SymPlGH.Paper.Section15Steps
