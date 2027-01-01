module

public import SymPlGH.Paper.CarryBackBipartite

/-!
# Lemma 25.6(ii): carrying a normal form forward to the purification

Lemma 25.6(ii) of the paper. Let `B` be a purification of a block `A`, by the homomorphism `φ`
of Lemma 18.3 (here `Procedure.transfer A B`). If `A` has a normal form `F`, then `B` has a
normal form (`F.forwardForm`) with the same colours, bit vectors, indices, twin numbers and
Hadamard factor, with the couplings `φ(κ_j)`, with positive rational magnitudes `r_k`, and with
the phases `ζ_k θ_x` for `x = (s, a, k)`, where `ζ_k` is a root of unity and `r_k` and `ζ_k`
depend on the magnitude `ρ_k` of `A` alone.

* `NormalForm.carryForward_printed`: nonbipartite blocks;
* `BipartiteNormalForm.carryForward_printed`: bipartite blocks, on each side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.Paper.Procedure SymPlGH.Paper.Choices

namespace NormalForm

variable {q : ℕ} {A B : Fin q → Fin q → ℂ}

/-- **Lemma 25.6(ii)**, nonbipartite blocks. -/
theorem carryForward_printed (F : NormalForm A) (hA : ∀ x y, A x y ≠ 0)
    (hP : IsPurification A B) :
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colour = F.colour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
      (∀ j, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).coupling j =
        Procedure.transfer A B (F.coupling j)) ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k = c) ∧
      (∀ k l, F.magnitude k = F.magnitude l →
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude l) ∧
      ∃ ζ : Fin F.twins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
        (∀ k l, F.magnitude k = F.magnitude l → ζ k = ζ l) ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).phase s a k = ζ k * F.phase s a k := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := F.forwardForm_correspondence hA hP
  exact ⟨h1, h2, fun _ => rfl, h3, fun k l e => (h4 k l).mpr e, h5⟩

end NormalForm

namespace BipartiteNormalForm

variable {l r : ℕ} {A B : Fin l → Fin r → ℂ}

/-- **Lemma 25.6(ii)**, bipartite blocks: the same on each side. -/
theorem carryForward_printed (F : BipartiteNormalForm A) (hA : ∀ x y, A x y ≠ 0)
    (hP : IsPurification A B) :
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowColour = F.rowColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colColour = F.colColour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
      (∀ j, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).coupling j =
        Procedure.transfer A B (F.coupling j)) ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k = c) ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k = c) ∧
      (∀ k k', F.rowMagnitude k = F.rowMagnitude k' →
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowMagnitude k') ∧
      (∀ k k', F.colMagnitude k = F.colMagnitude k' →
        (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colMagnitude k') ∧
      (∃ ζ : Fin F.rowTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
        (∀ k k', F.rowMagnitude k = F.rowMagnitude k' → ζ k = ζ k') ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).rowPhase s a k = ζ k * F.rowPhase s a k) ∧
      ∃ ζ : Fin F.colTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
        (∀ k k', F.colMagnitude k = F.colMagnitude k' → ζ k = ζ k') ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colPhase s a k = ζ k * F.colPhase s a k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := F.forwardForm_correspondence hA hP
  exact ⟨h1, h2, h3, fun _ => rfl, h4, h5, fun k k' e => (h6 k k').mpr e,
    fun k k' e => (h7 k k').mpr e, h8, h9⟩

end BipartiteNormalForm

end SymPlGH.Paper
