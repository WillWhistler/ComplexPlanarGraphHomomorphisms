module

public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15DualLegTransport
public import SymPlGH.Paper.Section15BundlesCentrePairObjects

/-!
# Lemma 15.17(a): the object of the pairs of `J′` at the wires of the dual leg

An object of grade zero is given by its string, its inclusion and its part of grade zero; (O1) and (O2) do not depend
on the wires of Part D, so it is read at any wires (`GradeZeroRange.toGen`). The object of the pairs of loops in the
order of `J′` read at the charts with the dual leg in the place of the leg is `pairLoopsRangeK'`, with its passages
through the padded strings of the dual leg (`pairLoopsPassK'`); its wire is that of the bundle of `J′`.

Paper: Lemma 15.17(a); Lemmas 15.65, 15.67.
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

section Reading

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **An object of grade zero read at other wires of Part D**: the same string, inclusion and part of grade zero;
(O1) and (O2) do not depend on the wires. -/
def GradeZeroRange.toGen (X : GradeZeroRange M d sort pc FP)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
    (FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) :
    GradeZeroRangeGen M K d sort pc FP' :=
  ⟨X.word, X.Xo, X.incl, X.iso, X.part, X.admitted⟩

@[simp] theorem GradeZeroRange.toGen_Xo (X : GradeZeroRange M d sort pc FP)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
    (FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) :
    (X.toGen K FP').Xo = X.Xo := rfl

@[simp] theorem GradeZeroRange.toGen_incl (X : GradeZeroRange M d sort pc FP)
    (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q)
    (FP' : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)) :
    (X.toGen K FP').incl = X.incl := rfl

end Reading

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

variable {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The object of the pairs of `J′` at the dual leg** (Lemmas 15.65, 15.67): the object of grade zero of the pairs
of loops in the order of `J′`, read at the charts with the dual leg in the place of the leg. -/
abbrev pairLoopsRangeK' (hpc : IsPlace M bundleSort pc) :
    GradeZeroRangeGen M (dualLegCharts M) d bundleSort pc
      (fun T => bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded T)) :=
  (pairLoopsRange M d bundleSort pc (fun T => bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))
    xfer conj keep false).toGen (dualLegCharts M)
      (fun T => bothSidesFPK' M xfer roots conj keep positive d bundleSort hpc (padded T))

/-- The wire of the object of `J′` at the dual leg is the wire of the bundle of `J′`. -/
theorem pairLoopsRangeK'_Xo (hpc : IsPlace M bundleSort pc) :
    (pairLoopsRangeK' M xfer roots conj keep positive d hpc).Xo =
      (pairLoopsBundle M xfer roots conj keep positive d hpc false).X.Xo := rfl

/-- **The passages of the object of `J′` through the padded strings of the dual leg**. -/
abbrev pairLoopsPassK' (hpc : IsPlace M bundleSort pc) (T : List Bool) :=
  (pairLoopsRangeK' M xfer roots conj keep positive d hpc).pass T

end Corner

end SymPlGH.Paper.Section15Steps
