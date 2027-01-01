module

public import SymPlGH.Paper.Witnesses.PinnedPrimarySplit
public import SymPlGH.Paper.RealHadamard.PrefixSumsPrimaryOdd

/-!
# The value identity of the pinned primary split

Lemma 11.4 with terminals, as used for Lemma 49.4: read the odd
coordinates, keep the twin phases at the pins, and pay the odd quadratic sum with the pinned odd
labels as fixed boundary values. What remains is the value of the two-power datum on the same
graph.

`pinnedPrimarySplit_value`: for the lift of `pinned_primary_split`, the pinned value of every
pinned input is the product of the reference divisors of its free vertices, the odd quadratic
sum (computed by `exists_oddProgram_of_characterMarks`), and the residue value of the projected
input on the same graph. The projected input has at every vertex the projected field of its pin
code and degree residue: at a pin, a nonzero scalar times the point indicator of the two-power
label of the pinned class.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.TwoSorted.TwoPrimaryMarkLift
open SymPlGH SymPlGH.Core SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity.Structured
open SymPlGH.Paper.Witnesses
open scoped Classical BigOperators

abbrev V_prefixSumsPrimaryValue (K : ExactFieldPresentation) := valueBitEncoding K.toValueCodecPresentation


section Split

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
  {m n : ℕ} (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]

set_option backward.isDefEq.respectTransparency false in
/-- **The value identity of the pinned primary split** (Lemma 11.4 with terminals, for Lemma 49.4).
Under the conclusions of Theorem 11.1 at the dephased split
`K = χ ⊗ C`, there is a two-primary lift of the pinned completed palette with retained block `C`
and odd word fields `fields`, such that:

* the induced pin field of a left colour `x` at residue `j` is `(ξ_x^j)^k` at the two-power label
  of the class of `x` and zero elsewhere, and likewise on the right;
* the odd quadratic sum `oddGraphValue fields` of a residue input is computed by a program;
* for every pinned input (pins anywhere, at most one per vertex), the pinned value is the product
  of the reference divisors of the free vertices (`pinnedFactor`), the odd quadratic sum of the
  pinned completed input (the pinned odd labels fixed, possibly zero), and the residue value of
  its projection to the two-power palette on the same graph. -/
theorem pinnedPrimarySplit_value
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (finite : ∀ arity (word : Fin arity → Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette word).Finite) :
    ∃ (lift : TwoPrimaryMarkLift (m := m) (n := n) (pinnedPresentation D) (pinnedPalette D))
      (original : TwoPrimaryOriginalBlock lift) (fields : WholeWordOddFields original),
      lift.projectedBlock = C ∧ (∀ side, ShoreMarkRoots
          (pinnedPresentation D) side lift.period.fullPeriod) ∧
      (∀ (x : Fin l) (j : Fin D.period) (y : Fin n),
        lift.projectedField false (leftMark D x.succ j) y =
          if y = (row (D.leftClass x)).2 then (D.leftPhase x ^ j.val) ^ lift.period.power else 0) ∧
      (∀ (x : Fin r) (j : Fin D.period) (y : Fin n),
        lift.projectedField true (rightMark D x.succ j) y =
          if y = (column (D.rightClass x)).2 then (D.rightPhase x ^ j.val) ^ lift.period.power else
              0) ∧
      (∃ program : Program (ResidueInput (pinnedPalette D)) F.K (residueInputBits (pinnedPalette D))
          (V_prefixSumsPrimaryValue F),
        ∀ input, program.run input = oddGraphValue fields input.val) ∧
      ∀ input : PinnedInput D,
        pinnedPhysicalValue D input =
          pinnedFactor D input * Mul.mul (α := F.K)
              (oddGraphValue fields (pinnedResidueInput D input).val)
            (residueValue (P := lift.inducedPalette) lift.inducedGrading
              (lift.projectInput (pinnedResidueInput D input))) := by
  obtain ⟨lift, original, fields, oddMark, core, fullRoots, leftField, rightField, wide, entry,
      entryRoots, markPeriod, wordRead, left, right⟩ :=
    exists_pinnedPrimarySplitLift D A C row column positive oddPeriod oddPeriodOdd t tensor
      outerRoots innerRoots hadC oddRows oddColumns odd read parentPeriod roots laws finite
  refine ⟨lift, original, fields, core, fullRoots, leftField, rightField,
    exists_oddProgram_of_characterMarks fields oddRows oddColumns wide entry entryRoots fullRoots
      oddMark markPeriod wordRead left right, fun input => ?_⟩
  rw [pinnedValue_eq_factor_mul, pinnedCompletedValue, residueValue_factor fields]

end Split

end SymPlGH.Paper.RealHadamard
