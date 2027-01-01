module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QPathSigns

/-!
# The bit value of a type Q record after the substitution `c = c' + t` on the paths

At the blocks of type Q, on each closed $X$ path $c=c'+t$ is substituted; the two incident occurrences of $t$
cancel at each vertex; at a source the potentially mixed phase is $i^{\pm c}(-1)^{tc}$, and substitution gives
$i^{\pm c'}i^{\pm t}(-1)^t$ since $[c'+t]=[c']+[t]-2[c'][t]$ modulo four (Lemma 17.27).

The bit value at a twist `t` constant on the paths is a phase sum over the solutions `d` of the bit system. Shifting
the solutions by the homogeneous vector `∑ p, t p • h p` (one homogeneous shift `h p` per path) is a bijection of the
solutions, so the phase sum is unchanged; when the shifted exponent is the exponent with new attachment forms `mE` and
new fixed exponents `κE` (`hstar`), the bit value is the phase sum with these (`bitValue_shift`). With the kernel
condition for the new attachment forms the bit value factors through the path weights (`bitValue_pathWeights_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {O P V W : Type*} [Fintype O] [Fintype P] [DecidableEq P] [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] (pathOf : O → P) {K : Type*} [CommRing K] {ι : K}

/-- **The shift of a twist**: the sum over the paths of the twist times the shift of the path. -/
def twistShift (h : P → V) (t : P → Fin 2) : V := ∑ p, ((t p).val : ZMod 2) • h p

/-- Adding the twist shift twice gives back the value. -/
theorem add_twistShift_twistShift (h : P → V) (t : P → Fin 2) (d : V) : d + twistShift h t + twistShift h t = d := by
  rw [add_assoc, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul, add_zero]

/-- **The phase sum is unchanged by the substitution `c = c' + t`** when the shifts are homogeneous and the shifted
exponent is the exponent with the new attachment forms and fixed exponents. -/
theorem bitValue_shift (m mE : O → V →ₗ[ZMod 2] ZMod 2) (κ κE : O → ZMod 4) (L : V →ₗ[ZMod 2] W) (b : W)
    (Q : V → ZMod 4) (h : P → V) (hh : ∀ p, L (h p) = 0) (t : P → Fin 2)
    (hstar : ∀ d, L d = b → Q (d + twistShift h t) + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf m p (d + twistShift h t)) + pathKappa pathOf κ p) =
      Q d + ∑ p, ((t p).val : ZMod 4) * (evenLift (pathAtt pathOf mE p d) + pathKappa pathOf κE p))
    [Fintype V] [DecidableEq W] :
    ∑ d ∈ Finset.univ.filter (fun d => L d = b), fourthPhase ι (Q d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf m p d) + pathKappa pathOf κ p)) =
      ∑ d ∈ Finset.univ.filter (fun d => L d = b), fourthPhase ι (Q d + ∑ p, ((t p).val : ZMod 4) *
        (evenLift (pathAtt pathOf mE p d) + pathKappa pathOf κE p)) := by
  have hs : L (twistShift h t) = 0 := by
    simp only [twistShift, map_sum, map_smul, hh, smul_zero, Finset.sum_const_zero]
  refine Finset.sum_bij' (fun d _ => d + twistShift h t) (fun d _ => d + twistShift h t) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [map_add, hd, hs, add_zero]
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [map_add, hd, hs, add_zero]
  · intro d _
    exact add_twistShift_twistShift h t d
  · intro d _
    exact add_twistShift_twistShift h t d
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    have hd' : L (d + twistShift h t) = b := by rw [map_add, hd, hs, add_zero]
    rw [← hstar _ hd', add_twistShift_twistShift]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
