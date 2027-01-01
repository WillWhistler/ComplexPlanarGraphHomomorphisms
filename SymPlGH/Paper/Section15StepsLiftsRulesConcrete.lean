module

public import SymPlGH.Paper.Section15StepsAssemblyConcrete
public import SymPlGH.Paper.Section15StepsLiftsRuleL5Shore

/-!
# Section 15.11: the rules (L3) and (L5) of lifts at the passages of Lemma 15.39

At a place `p_c` of a list of numbers of both kinds, for the passages `bothSidesFP` of the fine classes through the
strings returning to the place (Lemma 15.39), the unit of the host is transparent for the fine classes of both sides
(7d), and the lifts of the objects of grade zero satisfy:

* `bothSides_host_transparent`: (7d) for the passages of Lemma 15.39;
* `bothSides_rule_L5`: the anchor rule (L5) (Lemma 15.43, (15.anchor)).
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

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)

/-- **(7d) at the passages of Lemma 15.39**: the unit of the host is transparent for the fine classes of both
sides, read on the padded empty string. -/
theorem bothSides_host_transparent (b : Bool) :
    Transparent (finePassOf (bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b)
      (hostUnit M sort pc) := by
  have hSH := bothSidesFP_seedHost M xfer roots conj keep positive d sort hpc
  cases b
  · exact hSH.2.2.2.2.1
  · exact hSH.2.2.2.2.2

include lxfer in
/-- **Rule (L5), the anchor rule** (Lemma 15.43, (15.anchor)), at the passages of Lemma 15.39: for a realisable
map `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` and a map `g : 𝒩 → 𝒩 ⊗ T` that commute with the two actions, with `f g ≠ 0`, such that
the lift passes `g` and `f g` unchanged, `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}`, and the same for `f^*`. -/
theorem bothSides_rule_L5
    {X : GradeZeroRange M d sort pc (fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))}
    (Y : Lifted X) : rule_L5 Y :=
  rule_L5_shore (S := S) (M := M) lxfer xfer roots conj keep positive (d := d) (N := N + 1) (sort := sort) (pc := pc)
    hpc (FP := fun T => bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))
    (fun b => bothSides_host_transparent M xfer roots conj keep positive d hpc b) (X := X) Y

end Corner

end SymPlGH.Paper.Section15Steps
