module

public import SymPlGH.Paper.Section15StepsSymmetryPassages
public import SymPlGH.Paper.Section15StepsAssemblyConcrete

/-!
# Section 15.11, Lemma 15.44(i) and (ii) at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, with the passages `bothSidesFP` of the fine classes of both sides
through the strings returning to the place (Lemma 15.39):

* `Corner.lemma15_44_i_bothSides`: **Lemma 15.44(i)**: if a string `T^c` returning to the place is passed by the fine
  classes in a second way with a nonzero vector transparent for both ways, the two passages of every object of grade
  zero through `T^c` agree;
* `Corner.lemma15_44_ii_bothSides`: **Lemma 15.44(ii)**: for two objects `X`, `X'` of grade zero the passage of `X`
  through `X'` is the inverse of the passage of `X'` through `X`.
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
  (lxfer : LocalToFine D period M.X hl hr) (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)

namespace Corner

/-- A wire `T^c` returning to a place, passed by the fine classes, read as the range of its projection. -/
abbrev placeOn {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    FinePassesOn (shoreKindCharts M) sort (shoreFineWires M d) pc T (returning (shoreKindCharts M) sort pc T) :=
  W.toOn (kindList_returning_realisable M xfer roots conj keep sort positive hpc T) (returning_herm_of hpc T)
    (returning_idem_of hpc T) (fun η => returning_comm (shoreKindCharts M) sort pc T (isPlace_facts hpc).2.2 η)

theorem finePassOfOn_placeOn {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc) {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T) :
    finePassOfOn (placeOn M xfer roots conj keep positive d sort hpc W) = finePassOf W := by
  funext b; cases b <;> rfl

include lxfer in
/-- **Lemma 15.44(i)** at the passages of Lemma 15.39: let a string `T^c` returning to the place `p_c` be passed by
the fine classes also by `W`, with a nonzero vector `y` of `T^c` transparent for the passages of both sides in both
ways. Then the two passages of every object of grade zero `X` through `T^c` agree. -/
theorem lemma15_44_i_bothSides {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T)))
    (T : List Bool) (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T)
    (y : (shoreFamily M).Tup sort × strType q T → ℂ) (hyQ : returning (shoreKindCharts M) sort pc T *ᵥ y = y)
    (hy0 : y ≠ 0) (hy₁ : ∀ b, Transparent (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc T) b) y)
    (hy₂ : ∀ b, Transparent (finePassOf W b) y) :
    X.passAt W = X.passAt (bothSidesFP M xfer roots conj keep positive d sort hpc T) := by
  have h := X.passAtOn_twoWays lxfer
    (placeOn M xfer roots conj keep positive d sort hpc (bothSidesFP M xfer roots conj keep positive d sort hpc T))
    (placeOn M xfer roots conj keep positive d sort hpc W) y hyQ hy0
    (by rw [finePassOfOn_placeOn]; exact hy₁) (by rw [finePassOfOn_placeOn]; exact hy₂)
  unfold GradeZeroRange.passAtOn at h
  rw [finePassOfOn_placeOn, finePassOfOn_placeOn] at h
  exact h

include lxfer in
/-- **Lemma 15.44(ii)** at the passages of Lemma 15.39: for two objects `X`, `X'` of grade zero at the place `p_c`,
the passage of `X` through `X'` is the inverse of the passage of `X'` through `X`. -/
theorem lemma15_44_ii_bothSides {N : ℕ} (sort : Fin (N + 1) → Bool) {pc : (shoreFamily M).Tup sort → ℂ}
    (hpc : IsPlace M sort pc)
    (X X' : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))) :
    X.cross X' * X'.cross X = 1 :=
  GradeZeroRange.cross_symm lxfer X X'

end Corner

end SymPlGH.Paper.Section15Steps
