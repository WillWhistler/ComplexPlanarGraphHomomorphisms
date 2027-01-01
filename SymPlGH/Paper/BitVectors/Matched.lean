module

public import SymPlGH.Structure.Sheet.ReverseSorted
public import SymPlGH.Problem.SheetProbeClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reductions by the indicator of matched bit vectors (after Lemma 25.4)

For a block with a reduced presentation (no coupling `± i`), the problem of
the block restricted to the pairs of colours with matched bit vectors, every
other entry replaced by `0`, reduces to the problem of the block.

* `exists_matchedMaskQuery_sorted`: a bipartite block; the bit vectors of `x`
  and `y` are matched if `s'(y) = s(x) + b*` for one fixed `b*`, and the
  problem is the bipartite problem.
* `nonempty_matchedMaskQuery_ordinary`: a nonbipartite block; `b* = 0`, the
  pairs with equal bit vectors, and the problem `Pl-GH` of the symmetric
  matrix.
-/

noncomputable section

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.Assembly (EdgeProblem)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (leftDomainEquiv)
open scoped Classical

variable {l r : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- **The reduction after Lemma 25.4, bipartite block.** For a reduced presentation of a lifted
sorted block `B` there are a bit vector `b*` and the positive table
`Y = 2^{-dist}` of Lemma 25.3, a limit of gadget values between the two sides
with `Y(x, y) = 1` exactly when `s'(y) = s(x) + b*`, such that the block
`B ⊙ [s'(y) = s(x) + b*]` has an exact finite query to the bipartite problem
of `B`. -/
theorem exists_matchedMaskQuery_sorted (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    ∃ (b : G.Axis → Bool) (dist : Fin l → Fin r → ℕ),
      (∀ x y, dist x y = 0 ↔ G.rightWord y = fun k => xor (G.leftWord x k) (b k)) ∧
      (fun p : crossDomains l r 0 × crossDomains l r 1 =>
        (((2⁻¹ : ℚ) ^ dist ((leftDomainEquiv l r).symm p.1)
          ((SymPlGH.TwoSorted.TwinPhaseCompletionData.rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
        polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) ∧
      ∃ (E : ExactFieldPresentation) (block : Fin l → Fin r → E.K),
        (∀ i j, E.intoQbar (block i j) =
          if G.rightWord j = (fun k => xor (G.leftWord i k) (b k)) then F.intoQbar (B i j) else 0) ∧
        Nonempty (PublicFiniteQuery (unmarkedPresentation E block).symmetricBlockPresentation
          (unmarkedPresentation F B).symmetricBlockPresentation) := by
  obtain ⟨hl, hr, live, rowUniform, colUniform, -⟩ := lifted
  let S : EdgeProblem := .sorted F B
  let x0 : Fin l := ⟨0, hl⟩
  let y0 : Fin r := ⟨0, hr⟩
  have left_fibre := leftFibre_card G rowUniform x0
  have rightFibre := rightFibre_card G colUniform y0
  have tLpos : rowClassSize (EdgeProblem.entry S) x0 ≠ 0 := by
    rw [← left_fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have tRpos : rowClassSize (transposeTable (EdgeProblem.entry S)) y0 ≠ 0 := by
    rw [← rightFibre (G.rightCore y0) (G.rightWord y0)]
    exact (Finset.card_pos.mpr ⟨y0, by simp⟩).ne'
  obtain ⟨b, dist, hdist, member⟩ := exists_crossProbe F B G (fun _ _ => rfl) reduced hl _ _
    left_fibre rightFibre tLpos tRpos
  refine ⟨b, dist, hdist, member, ?_⟩
  by_cases empty : IsEmpty G.Axis
  · refine ⟨F, B, fun i j => ?_, ?_⟩
    · have matched : G.rightWord j = (fun k => xor (G.leftWord i k) (b k)) :=
        funext fun k => isEmptyElim k
      rw [ite_eq_left matched]
    · exact Presentation.nonempty_fieldRelabelFiniteQuery _ _ (Equiv.refl _) (fun _ _ => rfl)
  obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
  have large : 1 < Fintype.card (crossDomains l r 0) := by
    rw [Fintype.card_congr (leftDomainEquiv l r).symm, Fintype.card_fin]
    obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
    obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x0) (fun _ => true)
    have ne : x ≠ x' := by
      intro e
      have := congrFun (hx.symm.trans ((congrArg G.leftWord e).trans hx')) j0
      exact Bool.false_ne_true this
    have hxl : (x : ℕ) < l := x.isLt
    have hxl' : (x' : ℕ) < l := x'.isLt
    by_contra small
    exact ne (Fin.ext (by omega))
  obtain ⟨E, block, read, masked⟩ := exists_paidCrossMask F B large dist member
  refine ⟨E, block, fun i j => ?_, masked⟩
  rw [read i j]
  exact if_congr (hdist i j) rfl rfl

/-- **The reduction after Lemma 25.4, nonbipartite block.** For a reduced ordinary presentation of
a lifted ordinary block, the block restricted to the pairs of colours with
equal bit vectors has an exact finite query to `Pl-GH` of the block. -/
theorem nonempty_matchedMaskQuery_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (SymPlGH.SheetSelector.maskedPresentation P G.leftWord) P) := by
  obtain ⟨base, positive, active, distance, zero, member⟩ :=
    SymPlGH.Assembly.ordinaryWordProbe P G lifted ordinary reduced
  exact SymPlGH.SheetSelector.nonempty_maskedQuery_of_sheetProbeClosure P G.leftWord distance zero
    base positive active member

end SymPlGH.Structure
