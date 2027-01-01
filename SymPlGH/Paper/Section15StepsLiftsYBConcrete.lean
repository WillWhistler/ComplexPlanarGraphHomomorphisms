module

public import SymPlGH.Paper.Section15StepsLiftsInverseConcreteFinal
public import SymPlGH.Paper.Section15StepsLiftsYBRange

/-!
# Section 15.11, Lemma 15.49 ((10e)): the Yang–Baxter relation at the passages of Lemma 15.39

At places `p_c`, `p_{c'}` of a list of numbers of both kinds, for the passages `bothSidesFP` of Lemma 15.39, the lift
`X^♮` of an object of grade zero at `c` and the lift `Y^♮` of an object at `c'` with the realisation read out of its
string by the readouts at `c'`:

* `Corner.bothSides_liftYB`: **Lemma 15.49, the Yang–Baxter relation** (15.liftyb), for every string `T` of legs,
  `(R^{c'}_{Y,T} ⊗ 1)(1 ⊗ R^c_{X,T})(c_{X,Y} ⊗ 1) = (1 ⊗ c_{X,Y})(R^c_{X,T} ⊗ 1)(1 ⊗ R^{c'}_{Y,T})`;
* `Corner.bothSides_liftNatural_yb`: **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)**, the three
  statements together.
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
  {N : ℕ} {sort : Fin (N + 1) → Bool}

namespace Corner

variable (hR : CapConcatPasses M (shoreKindCharts M) (listR 1)
    (placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass) (stringPass M 1 0))
  (hC : CapConcatPasses M (shoreKindCharts M) (listL 1) (p1C M) (colCut M))

include hR hC in
/-- **Lemma 15.49 ((10e)), the Yang–Baxter relation** (15.liftyb), at the passages of Lemma 15.39: for the lift `Y`
of an object `X` of grade zero at `c`, the lift `Y₂` of an object `X'` at `c'` with the realisation read out of its
string by the readouts at `c'`, and every string `T` of legs, the passages `c_{X,Y}`, `R^c_{X,T}` and `R^{c'}_{Y,T}`
satisfy the Yang–Baxter relation. -/
theorem bothSides_liftYB (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₂ : Lifted X') :
    liftCross_yb_statement Y Y₂ (wordLen X'.word)
      (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
      (placeScale pair X'.word) := by
  exact bothSides_liftYB_of M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂ fun T =>
    bothSides_anchor_range M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂ T

include hR hC in
/-- **Lemma 15.49 ((10e) Naturality and the Yang–Baxter relation)**, at the passages of Lemma 15.39: the passages
`c_{X,Y}` commute with the lift `f^♮` of a map of `𝔉₀` in either argument, and with `R^c_{X,T}`, `R^{c'}_{Y,T}` they
satisfy the Yang–Baxter relation for every string `T` of legs; the realisations are read out of the strings by the
readouts at the places. -/
theorem bothSides_liftNatural_yb (lxfer : LocalToFine D period M.X hl hr)
    {pc pc' : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) (hpc' : IsPlace M sort pc')
    {X X₁ : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    {X' : GradeZeroRange M d sort pc' (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc' (padded T))}
    (Y : Lifted X) (Y₁ : Lifted X₁) (Y₂ : Lifted X') :
    liftCross_natural_statement Y Y₁ Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) ∧
      liftCross_natural_right_statement (bothSidesFP M xfer roots conj keep positive d sort hpc)
        (bothSidesFP M xfer roots conj keep positive d sort hpc') Y Y₁ Y₂
        (placeReadout M d sort pc (bothSidesFP M xfer roots conj keep positive d sort hpc)) (placeScale pair) ∧
      liftCross_yb_statement Y Y₂ (wordLen X'.word)
        (realOf (placeReadout M d sort pc' (bothSidesFP M xfer roots conj keep positive d sort hpc')) Y₂)
        (placeScale pair X'.word) :=
  ⟨bothSides_liftCross_natural M xfer roots conj keep positive d hR hC hpc Y Y₁ Y₂ _ _ _,
    bothSides_liftNatural_right M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₁ Y₂,
    bothSides_liftYB M xfer roots conj keep positive d hR hC lxfer hpc hpc' Y Y₂⟩

end Corner

end SymPlGH.Paper.Section15Steps
