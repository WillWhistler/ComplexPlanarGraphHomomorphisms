module

public import SymPlGH.Paper.Section15ReferenceLoops

/-!
# A matrix block of the reference: the vacuum loops are not literally central

Let `e₁₁, e₁₂, e₂₁, e₂₂` be matrix units of an order-two matrix block of the reference `K` (the
relations used are `e₁₂ e₂₁ = e₁₁`, `e₂₁ e₁₂ = e₂₂`, `e₂₁ e₁₁ = e₂₁`, `e₁₁ e₁₂ = e₁₂`, `e₁₂ e₁₁ = 0`).

* `left_matrixUnit_ne_zero`: **if the host is nonzero over the block, the block acts faithfully**:
  `l(e₁₁ + e₂₂) ≠ 0` gives `l(e₁₁) ≠ 0` and `l(e₁₂) ≠ 0`;
* `not_vacuumLoops_central_of_matrixUnits`: **then the vacuum loops of the host are not literally central
  in the vacuum**: `l(e₁₂)` and `l(e₁₁)` are vacuum loops with `l(e₁₁) l(e₁₂) = l(e₁₂) ≠ 0 = l(e₁₂) l(e₁₁)`;
* `FineCut.not_vacuumLoops_central_of_matrixUnits`: the same at a component of the fine opening.

The vacuum loops are central in the sense of the passage, not literally; the grade-zero loops at a
summand are the reference times the block unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine

section Units

variable {K : Type} [Ring K] [Algebra ℂ K] {ι : Type} [Fintype ι] [DecidableEq ι]
  (l : K →ₐ[ℂ] Matrix ι ι ℂ) {e₁₁ e₁₂ e₂₁ e₂₂ : K}

/-- **A matrix block of the reference over which the host is nonzero acts faithfully**: `l(e₁₁) ≠ 0`
and `l(e₁₂) ≠ 0` when `l(e₁₁ + e₂₂) ≠ 0`. -/
theorem left_matrixUnit_ne_zero (h12 : e₁₂ * e₂₁ = e₁₁) (h21 : e₂₁ * e₁₂ = e₂₂) (h2111 : e₂₁ * e₁₁ = e₂₁)
    (hne : l (e₁₁ + e₂₂) ≠ 0) : l e₁₁ ≠ 0 ∧ l e₁₂ ≠ 0 := by
  have h11 : l e₁₁ ≠ 0 := by
    intro h0
    apply hne
    have e22 : l e₂₂ = l e₂₁ * l e₁₁ * l e₁₂ := by rw [← map_mul, ← map_mul, h2111, h21]
    rw [map_add, e22, h0, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  refine ⟨h11, fun h0 => h11 ?_⟩
  rw [← h12, map_mul, h0, Matrix.zero_mul]

end Units

section Host

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {ℓ : Type}
  {Aw : ℓ → BimCat F} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  {Hs : GradedHost (BalObj.monoidalDagger Aw) Γ} (Lp : Hs.LoopProj) (laws : Hs.FrobeniusLaws)
  (hstd : Hs.FlatStandard)

/-- **Over an order-two matrix block of the reference on which the host is nonzero, the vacuum loops of
the host are not literally central in the vacuum.** -/
theorem not_vacuumLoops_central_of_matrixUnits {e₁₁ e₁₂ e₂₁ e₂₂ : K} (h12 : e₁₂ * e₂₁ = e₁₁)
    (h21 : e₂₁ * e₁₂ = e₂₂) (h2111 : e₂₁ * e₁₁ = e₂₁) (h1112 : e₁₁ * e₁₂ = e₁₂) (h1211 : e₁₂ * e₁₁ = 0)
    (hne : Hs.H.bo.bim.left (e₁₁ + e₂₂) ≠ 0) :
    ¬ ∀ z ∈ hostLoopAlgebra Lp laws hstd, z ∈ (hostMatchingCut Hs laws hstd).part 0 →
      (hostMatchingCut Hs laws hstd).Commutes z := by
  intro hcent
  have e := left_mul_comm_of_vacuumLoops_central Lp laws hstd hcent e₁₁ e₁₂
  rw [h1112, h1211, map_zero] at e
  exact (left_matrixUnit_ne_zero Hs.H.bo.bim.left h12 h21 h2111 hne).2 e

end Host

section Fine

open SymPlGH SymPlGH.TwoSorted

attribute [local instance] SymPlGH.Evaluation.Odd.Fine.StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

/-- **At a component of the fine opening whose corner reference has an order-two matrix block over
which the host is nonzero, the vacuum loops are not literally central in the vacuum.** -/
theorem FineCut.not_vacuumLoops_central_of_matrixUnits (c : FineCut d) {e₁₁ e₁₂ e₂₁ e₂₂ : cornerAlg c.hV}
    (h12 : e₁₂ * e₂₁ = e₁₁) (h21 : e₂₁ * e₁₂ = e₂₂) (h2111 : e₂₁ * e₁₁ = e₂₁) (h1112 : e₁₁ * e₁₂ = e₁₂)
    (h1211 : e₁₂ * e₁₁ = 0) (hne : c.strands.host.H.bo.bim.left (e₁₁ + e₂₂) ≠ 0) :
    ¬ ∀ z ∈ c.loopAlg, z ∈ c.cutAlg.part 0 → c.cutAlg.Commutes z :=
  SymPlGH.Paper.Section15.not_vacuumLoops_central_of_matrixUnits c.vacuum.hostLoopProj c.laws c.std h12 h21 h2111 h1112 h1211 hne

end Fine

end SymPlGH.Paper.Section15
