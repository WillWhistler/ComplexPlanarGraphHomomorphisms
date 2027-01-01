module

public import SymPlGH.Paper.Section15PiecesChartDomain1572
public import SymPlGH.Paper.Section15NativeCentre
public import SymPlGH.Paper.Section15CentreScaleAtFineCut
public import SymPlGH.Paper.Section15GradeZeroSameCentre

/-!
# The column of the centre of the grade-zero algebra (Lemma 15.63, *Equal dimensions*)

The grade-zero algebra `𝔄`, with its normalised product `m₀` (`zeroAlgMul`), its unit `u₀` (`zeroAlgUnit`) and the
restricted passage `c₀` of `𝔄` through itself (`zeroAlgSelf`), has the separability diagram
`Z = m₀ (1 ⊗ m₀ c₀) α ((m₀^* u₀) ⊗ 1) λ⁻¹` (`zeroAlgSepD₀`, the matrix of `sepMorW`). All summands of `𝔄` have one
dimension as vector spaces, the residual dimension `d`; in the form of the column of the centre:

* `zeroAlgCentreColumnStatement`: the relation `m₀ (1 ⊗ Z) m₀^* = d⁻¹ · 1` on `𝔄`, `d` the dimension of the vacuum
  of any fine cut;
* `zeroAlg_centre_column` (`Section15ZeroAlgCentreColumnProof`): **the column of the centre of `𝔄`**.

Paper: Lemma 15.63 (Step 3, *The centre*: `Z = |G| m (m ⊗ 1)(1 ⊗ c)(𝔴 ⊗ 1)`; *Equal dimensions*: all summands have
the residual dimension); Lemma 15.72 (Step 8, the calculus of the lifts).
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- The coordinates of the grade-zero algebra `𝔄` as a coordinate space. -/
abbrev zeroAlgCoord : Coord := ⟨(BA).X.Xo⟩

/-- **The restricted passage `c₀` of `𝔄` through itself**: `(ι^* ⊗ ι^*) c (ι ⊗ ι)` for the passage `c` of the
doubled wire through itself. -/
abbrev zeroAlgSelf : Matrix ((BA).X.Xo × (BA).X.Xo) ((BA).X.Xo × (BA).X.Xo) ℂ := (BA).X.cross (BA).X

/-- **The separability diagram of `𝔄`** (Lemma 15.63, *The centre*): the matrix of `sepMorW` of the product `m₀`, the
unit `u₀` and the restricted passage `c₀` of `𝔄`, that is `m₀ (1 ⊗ m₀ c₀) α ((m₀^* u₀) ⊗ 1) λ⁻¹`. -/
def zeroAlgSepD₀ : Matrix (BA).X.Xo (BA).X.Xo ℂ :=
  Coord.mat (sepMorW Coord.dagger (X := zeroAlgCoord M xfer roots conj keep positive d hpc)
    (Coord.ofMat (X := zeroAlgCoord M xfer roots conj keep positive d hpc ⊗
      zeroAlgCoord M xfer roots conj keep positive d hpc) (zeroAlgMul M xfer roots conj keep positive d hpc))
    (Coord.ofMat (X := 𝟙_ Coord) (Y := zeroAlgCoord M xfer roots conj keep positive d hpc)
      (zeroAlgUnit M xfer roots conj keep positive d hpc))
    (Coord.ofMat (X := zeroAlgCoord M xfer roots conj keep positive d hpc ⊗
      zeroAlgCoord M xfer roots conj keep positive d hpc)
      (Y := zeroAlgCoord M xfer roots conj keep positive d hpc ⊗ zeroAlgCoord M xfer roots conj keep positive d hpc)
      (zeroAlgSelf M xfer roots conj keep positive d hpc)))

/-- **The column of the centre of `𝔄`, as a statement** (Lemma 15.63, *Equal dimensions*): for every fine cut, with
`d` the dimension of its vacuum (the residual dimension), `m₀ (1 ⊗ Z) m₀^* = d⁻¹ · 1` on `𝔄`. -/
def zeroAlgCentreColumnStatement : Prop :=
  ∀ c : FineCut d, zeroAlgMul M xfer roots conj keep positive d hpc *
      ((1 : Matrix (BA).X.Xo (BA).X.Xo ℂ) ⊗ₖ zeroAlgSepD₀ M xfer roots conj keep positive d hpc) *
      (zeroAlgMul M xfer roots conj keep positive d hpc)ᴴ = ((c.vacuum.V.dB : ℂ))⁻¹ • 1

end SymPlGH.Paper.Section15Steps
