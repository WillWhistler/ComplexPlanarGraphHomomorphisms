module

public import SymPlGH.Paper.Section15StepsBundlesStringPassAppend
public import SymPlGH.Paper.Section15StepsBundlesEqualRealisable
public import SymPlGH.Paper.Section15StepsLiftsRangeRealisationsConcrete
public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteAssembly
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange
public import SymPlGH.Paper.Section15StepsAssemblyConcreteRealisations

/-!
# Section 15.11, group D10: the bundle is a wire that passes every string of legs (Lemma 15.57)

For an object `X` of grade zero, its bundle `X̲` is its lift over `𝒪 = 𝒞_L ⊗ 𝒞_R` at the one place of `𝒪`, regarded as a
wire. At the passages of Lemma 15.39:

* it is a wire: the realisation read out of its string carries it, up to the positive factor `ν`, isometrically onto
  the range of a realisable projection, and carries its lifted unit to a positive multiple of the realised units;
* it passes every string `T` of legs by the unitary `R̲_{X,T} : X̲ ⊗ T → T ⊗ X̲`, realisable through the realisation,
  made letter by letter, and commuting with the lifts `f̲` of the maps of `𝔉₀`.

* `bundle_strings_statement`, `bundle_strings` (Lemma 15.57, the bundle and its passages through the strings of legs).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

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

namespace Corner

/-- **Lemma 15.57, the bundle as a wire and its passages through the strings of legs**, for the lift `Y` over `𝒪` of an
object `X` of grade zero at the place `p_c` of `𝒪`:
(i) the realisation `ρ` read out of the string of `X` is a realisation of the bundle (`ρ^* ρ = ν > 0`, the idempotent
`ν⁻¹ ρ ρ^*` realisable) carrying its lifted unit to a positive multiple of the realised units;
(ii) every `R̲_{X,T}` is unitary; (iii) read through `ρ` it is realisable; (iv) it is made letter by letter;
(v) it commutes with the lifts `f̲` of the maps `f : X → X'` of `𝔉₀`. -/
def bundle_strings_statement {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) : Prop :=
  IsUnitRealisation Y (X.inclᴴ *ᵥ fun _ => 1) (wordLen X.word)
      (realOf (placeReadout M d bundleSort pc (bothSidesFP M xfer roots conj keep positive d bundleSort hpc)) Y)
      (placeScale pair X.word) ∧
    (∀ T : List Bool, (bundlePass Y T)ᴴ * bundlePass Y T = 1 ∧ bundlePass Y T * (bundlePass Y T)ᴴ = 1) ∧
    (∀ T : List Bool, (shoreKindCharts M).Realisable bundleSort (realPow (wordLen X.word) ++ T)
      (T ++ realPow (wordLen X.word))
      (bundlePassRealised Y T (wordLen X.word)
        (realOf (placeReadout M d bundleSort pc (bothSidesFP M xfer roots conj keep positive d bundleSort hpc)) Y)
        (placeScale pair X.word))) ∧
    (∀ T T' : List Bool, bundlePass Y (T ++ T') = bundleAppendPass Y T T') ∧
    (∀ (X' : GradeZeroRange M d bundleSort pc
        (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) (Y' : Lifted X')
      (f : Matrix X'.Xo X.Xo ℂ) (fl : Matrix Y'.Λ.L Y.Λ.L ℂ), F0Map X X' f → IsLiftOf Y Y' f fl →
      ∀ T : List Bool, bundlePass Y' T * (fl ⊗ₖ (1 : Matrix (strType q T) (strType q T) ℂ)) =
        ((1 : Matrix (strType q T) (strType q T) ℂ) ⊗ₖ fl) * bundlePass Y T)

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.57 ((11b) The bundle), the bundle and its passages through the strings of legs.** -/
theorem bundle_strings {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
    {X : GradeZeroRange M d bundleSort pc
      (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))} (Y : Lifted X) :
    bundle_strings_statement M xfer roots conj keep positive d hpc Y := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hex := bothSides_lifts_exist M xfer roots conj keep positive d hR hC hpc
  obtain ⟨Yw⟩ := hex.2 X.word
  obtain ⟨il, hil⟩ := isLiftOf_incl_exists xfer conj keep hpc Y Yw
  have hrd := bothSides_stringReadout M xfer roots conj keep positive d hpc hex.2
  have hrng := bothSides_realisation_range M xfer roots conj keep positive d hpc hR hC Y Yw il hpc hrd hil
  refine ⟨hrng.2.1, fun T => bundlePass_unitary hM Y T, fun T => ?_, fun T T' => ?_, ?_⟩
  · exact bundlePass_realisable hM Y (range_passagesRealised M xfer roots conj keep d bundleSort positive hpc X Y) T
  · exact bundlePass_append hM Y (bothSides_rule_L1 M xfer roots conj keep positive d hR hC hpc Y) T T'
  · intro X' Y' f fl hf hfl T
    have hL2 := bothSides_rule_L2 M xfer roots conj keep positive d hR hC hpc Y Y'
    exact bundlePass_natural hM Y Y' fl hfl.1 T (hL2.2.2 f fl hf hfl T)

end Corner

end SymPlGH.Paper.Section15Steps
