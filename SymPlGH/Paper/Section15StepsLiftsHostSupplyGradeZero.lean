module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyUnit
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps

/-!
# Section 15.11, Lemma 15.43(i): an object of grade zero passes the host

For an object `X` of grade zero at the place, with its passages `X.pass T` through the padded strings:

* `GradeZeroRange.passPaddedUnitary`: the passage through every padded string `T⁺` is unitary on `T⁺`;
* `GradeZeroRange.passHostUnitary`: **(H1)**, the passage through the host is unitary on the host;
* `GradeZeroRange.passHostProduct`: **(H2)**, the object passes the product of the host;
* `GradeZeroRange.passHostLeft`, `GradeZeroRange.passHostRight`: the object passes the two actions of the
  host on every padded string (the two equations of Lemma 17.3);
* `GradeZeroRange.passHostUnit`: **(H3)**, the unit of the host passes the object unchanged.

(H2), (H3) and the two actions use that the fine classes pass the host (`FineHost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

include xfer conj keep

/-- **The passage of an object of grade zero through a padded string is unitary on the string**:
`cᴴ c = 1 ⊗ T⁺`, `c cᴴ = T⁺ ⊗ 1`. -/
theorem GradeZeroRange.passPaddedUnitary (X : GradeZeroRange M d sort pc FP) (T : List Bool) :
    (X.pass T)ᴴ * X.pass T = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) ∧
      X.pass T * (X.pass T)ᴴ = returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ) :=
  GradeZeroRange.pass_unitary (GradeZeroRange.keepsAll xfer conj keep X) T

/-- **(H1)** The passage of an object of grade zero through the host is unitary on the host. -/
theorem GradeZeroRange.passHostUnitary (X : GradeZeroRange M d sort pc FP) : HostUnitary M sort pc (X.pass []) :=
  GradeZeroRange.hostUnitary (GradeZeroRange.keepsAll xfer conj keep X)

/-- **(H2)** An object of grade zero passes the product of the host. -/
theorem GradeZeroRange.passHostProduct (FH : FineHost M d sort pc FP) (X : GradeZeroRange M d sort pc FP) :
    HostProduct M sort pc (X.pass []) :=
  GradeZeroRange.hostProduct FH (GradeZeroRange.keepsAll xfer conj keep X)

/-- **An object of grade zero passes the left action of the host on every padded string** (Lemma 17.3):
`c_{X,T⁺} (1 ⊗ λ_T) = (λ_T ⊗ 1)(1 ⊗ c_{X,T⁺})(c_{X,E} ⊗ 1)`. -/
theorem GradeZeroRange.passHostLeft (FH : FineHost M d sort pc FP) (X : GradeZeroRange M d sort pc FP)
    (T : List Bool) : PassesHostMap (X.pass []) (X.pass T) (X.pass T) (hostLeft M sort pc T) :=
  GradeZeroRange.passesHostLeft FH (GradeZeroRange.keepsAll xfer conj keep X) T

/-- **An object of grade zero passes the right action of the host on every padded string** (Lemma 17.3):
`c_{X,T⁺} (1 ⊗ ρ_T) = (ρ_T ⊗ 1)(1 ⊗ c_{X,E})(c_{X,T⁺} ⊗ 1)`. -/
theorem GradeZeroRange.passHostRight (FH : FineHost M d sort pc FP) (X : GradeZeroRange M d sort pc FP)
    (T : List Bool) : PassesHostMap (X.pass T) (X.pass []) (X.pass T) (hostRight M sort pc T) :=
  GradeZeroRange.passesHostRight FH (GradeZeroRange.keepsAll xfer conj keep X) T

/-- **(H3)** The unit of the host passes an object of grade zero unchanged, by the two unit laws of the
host. -/
theorem GradeZeroRange.passHostUnit (FH : FineHost M d sort pc FP) (X : GradeZeroRange M d sort pc FP)
    (unitLeft : ∀ w, hostMul M sort pc *ᵥ (fun p => hostUnit M sort pc p.1 * w p.2) =
      returning (shoreKindCharts M) sort pc (padded []) *ᵥ w)
    (unitRight : ∀ z, hostMul M sort pc *ᵥ (fun p => z p.1 * hostUnit M sort pc p.2) =
      returning (shoreKindCharts M) sort pc (padded []) *ᵥ z) :
    HostUnit M sort pc (X.pass []) :=
  GradeZeroRange.passesHostUnit FH (GradeZeroRange.keepsAll xfer conj keep X) unitLeft unitRight

end SymPlGH.Paper.Section15Steps
