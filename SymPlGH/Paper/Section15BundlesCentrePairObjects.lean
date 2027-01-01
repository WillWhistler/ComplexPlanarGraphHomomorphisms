module

public import SymPlGH.Paper.Section15BundlesObjectsOfProjections
public import SymPlGH.Paper.Section15LoopsProjectionShore

@[expose] public section

/-!
# Section 15.11, Lemma 15.67 (5c): the centre and the two structures of piece labels as objects of grade zero

The projection of the centre `Z = Q Λ` on the doubled wire `𝖢 = F_R F_L`, and the projections of the pairs of loops
`E_J = P₄ (Λ ⊗ Λ)` on `𝖢 𝖢` (and on `𝖢' 𝖢'`, the two letters of the doubled wire in the other order, for `J′`), are
realisable orthogonal projections below the parts of grade zero that fix `𝟙` (Lemmas 15.63, 15.64, 15.65). So they are
objects of grade zero of the kind (O2), and at the place of `𝒪` they have bundles (Lemma 15.57).

* `centreRange`, `centreRange_range`: **the centre** as an object of grade zero;
* `pairLoopsRange`, `pairLoopsRange_range`: **the structure `J` of piece labels** (`b = true`) and **`J′`**
  (`b = false`) as objects of grade zero;
* `centreBundle`, `pairLoopsBundle`: their bundles.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

variable (M d sort pc FP) in
/-- **The centre as an object of grade zero** (Lemmas 15.63, 15.67): the range of the projection `Z = Q Λ` onto the
span of the units of the summands of the grade-zero algebra, on the doubled wire `F_R F_L`, of the kind (O2). -/
abbrev centreRange (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    GradeZeroRange M d sort pc FP :=
  GradeZeroRange.ofFixedProj M d sort pc FP xfer conj keep (loopWord true) (centreProj d true)
    (centreProj_spec d true).1 (centreProj_spec d true).2.1 (centreProj_spec d true).2.2.1
    (SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (centreProj_spec d true).2.2.2.1)
    (centreProj_spec d true).2.2.2.2

/-- The range of the centre is the range of `Z = Q Λ`. -/
theorem centreRange_range (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)) :
    (centreRange M d sort pc FP xfer conj keep).incl * (centreRange M d sort pc FP xfer conj keep).inclᴴ =
      centreProj d true :=
  GradeZeroRange.ofFixedProj_range xfer conj keep _ _ _ _ _ _ _

variable (M d sort pc FP) in
/-- **The structure `J` of piece labels** (`b = true`, on `F_R F_L F_R F_L`) **and `J′`** (`b = false`, the two
letters of the doubled wire in the other order) **as objects of grade zero** (Lemmas 15.65, 15.67): the range of the
projection `E_J = P₄ (Λ ⊗ Λ)` onto the pairs of loops of total grade zero, of the kind (O2). -/
abbrev pairLoopsRange (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) : GradeZeroRange M d sort pc FP :=
  GradeZeroRange.ofFixedProj M d sort pc FP xfer conj keep (loopWord b ++ loopWord b) (pairLoopsProj d b)
    (pairLoopsProj_spec d b).1 (pairLoopsProj_spec d b).2.1 (pairLoopsProj_spec d b).2.2.1
    (SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (pairLoopsProj_spec d b).2.2.2.1)
    (pairLoopsProj_spec d b).2.2.2.2

/-- The range of the pairs of loops is the range of `E_J = P₄ (Λ ⊗ Λ)`. -/
theorem pairLoopsRange_range (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (b : Bool) :
    (pairLoopsRange M d sort pc FP xfer conj keep b).incl * (pairLoopsRange M d sort pc FP xfer conj keep b).inclᴴ =
      pairLoopsProj d b :=
  GradeZeroRange.ofFixedProj_range xfer conj keep _ _ _ _ _ _ _

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The bundle of the centre** (Lemma 15.67). -/
abbrev centreBundle (hpc : IsPlace M bundleSort pc) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  BundleData.ofObject (centreRange M d bundleSort pc
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep)

/-- **The bundles of `J`** (`b = true`) **and of `J′`** (`b = false`) (Lemma 15.67). -/
abbrev pairLoopsBundle (hpc : IsPlace M bundleSort pc) (b : Bool) :
    BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d)
      hpc :=
  BundleData.ofObject (pairLoopsRange M d bundleSort pc
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep b)

end Bundles

end SymPlGH.Paper.Section15Steps
