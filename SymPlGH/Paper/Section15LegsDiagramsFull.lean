module

public import SymPlGH.Paper.Section15LegsDiagramsValue

/-!
# Lemma 15.6 (legs), with the diagrams of the weighted matrix

* `FramedCyclicPresentation.raysAt_legDiagram_eq`: for every list of sides and of degrees modulo the
  period, the lines of the nonzero values of the diagrams of the normalised block on these legs are
  the lines of the nonzero values of the ordered gadgets with these legs;
* `FramedCyclicPresentation.legs_diagrams_lines`: **Lemma 15.6(a)**, first clause. The values of
  the gadgets with such terminals lie on finitely many lines if and only if the values of the
  diagrams on such legs do;
* `FramedCyclicPresentation.lemma_15_6_diagrams`: the first clause of (a) for the diagrams, the
  two queries between the instances and the closed diagrams in which every wire joins a copying
  tensor to an edge or to a weight, and (b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.ResidueBoundaryGadget
open Section15LegsPerList
open Matrix
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod)

/-- For every list of sides and of degrees modulo the period, the diagrams of the normalised block
on these legs and the ordered gadgets with these legs have the same lines of nonzero values. -/
theorem raysAt_legDiagram_eq {n : ℕ} (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod) :
    LegDiagram.raysAt C.palette C.tagPeriod word tags =
      CyclicBoundaryGadget.raysAt (R := C.palette) (word := word) C.tag_period_positive C.leftDivides'
        C.rightDivides' tags :=
  LegDiagram.raysAt_eq_cyclic C.tag_period_positive C.leftDivides' C.rightDivides' C.bundleIdentity word tags

/-- **Lemma 15.6(a)**, first clause. For every list of sides and of degrees modulo the period, the
values of the gadgets of the weighted matrix with such terminals lie on finitely many lines if and
only if the vectors built on such legs from the edge, the weights and copying do: the values of
the diagrams of the normalised block on these legs. -/
theorem legs_diagrams_lines {n : ℕ} (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod) :
    (unmarkedRaysAt (localPalette D entryPeriod) word
        (tagCharge (localPalette D entryPeriod) word fun i => (tags i).val)).Finite ↔
      (LegDiagram.raysAt C.palette C.tagPeriod word tags).Finite := by
  rw [C.raysAt_legDiagram_eq word tags]
  exact (C.finite_raysAt_iff_local word tags).symm

/-- **Lemma 15.6 (legs).** (a) For every list of sides and of degrees modulo the period, the
values of the gadgets with such terminals lie on finitely many lines if and only if the values of
the diagrams on such legs do; and the instances and the closed diagrams in which every wire joins
a copying tensor to an edge or to a weight are each evaluated by one query to the other. (b) For
a leg of degree `u` and `k ≥ 1` with `k ≡ u` for a left leg, the map `e_x ↦ e_x^{⊗k}`, and with
`k ≡ -u` for a right leg, the map `e_y ↦ (C̃ e_y)^{⊗k}`, `C̃ = C/√n` the normalised weighted matrix,
is an isometry into `k` legs `L_1`. No hypothesis of finite type is used. -/
theorem lemma_15_6_diagrams :
    (∀ (n : ℕ) (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod),
      (unmarkedRaysAt (localPalette D entryPeriod) word
          (tagCharge (localPalette D entryPeriod) word fun i => (tags i).val)).Finite ↔
        (LegDiagram.raysAt C.palette C.tagPeriod word tags).Finite) ∧
    Nonempty (StructuredFiniteQuery C.inputBits (residueInputBits (localPalette D entryPeriod))
      (ValueBits C.field) (ValueBits P.field) C.value (residueValue (localPalette D entryPeriod))) ∧
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod)) C.inputBits
      (ValueBits P.field) (ValueBits C.field) (residueValue (localPalette D entryPeriod)) C.value) ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → k % C.tagPeriod = u.val →
      (copyLeft (q := q) k)ᴴ * copyLeft (q := q) k = (1 : Matrix (Fin q) (Fin q) ℂ)) ∧
    (∀ (u : Fin C.tagPeriod) (k : ℕ), 1 ≤ k → (k + u.val) % C.tagPeriod = 0 →
      (C.copyRight k)ᴴ * C.copyRight k = (1 : Matrix (Fin q) (Fin q) ℂ)) :=
  ⟨fun _ word tags => C.legs_diagrams_lines word tags, C.legs_perList.2.1, C.legs_perList.2.2,
    C.lemma_15_6_full.2⟩

end SymPlGH.TwoSorted.FramedCyclicPresentation
