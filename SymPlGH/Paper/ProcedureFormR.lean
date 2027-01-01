module

public import SymPlGH.Paper.ProcedureOrdinary

/-!
# Form (QR) of the steps: quotients of rows, on the block itself (Section 40)

The steps of Form (QR) on a block `B` with complex entries, in the words of the labelling
(`Labelling`) that they produce:

* (R0) the magnitudes `ρ`, `ρ'` (`rowMag`, `colMag`): nonzero numbers whose quotients on twin
  rows are the quotients of the rows modulo roots of unity, which differ by a root of unity only
  when equal, and of which each occurs equally often in every twin class (`AlignedMagnitudes`,
  in `ClassPass`); the twin classes are the sets of colours with one label (`ClassPass`). The
  table `B₀ = B/(ρ ρ')` is `Labelling.K`, and `(B₀ B₀* B₀)/B₀` is `pathRatio`.
* (R1) equal bit vectors: `SameWordRows` of `B₀` (`QuotientSpec.rowWord_iff`, `colWord_iff`).
* (R2) bit vectors one bit apart: `AdjacentRows` (`rowAdj_iff`, `colAdj_iff`); a bit of the left
  side and a bit of the right side are the same bit: `SameRatioClass` (`matching`).
* (R3) equal indices: `SameCoreRows` at a chosen colour (`rowIndex_iff`, `colIndex_iff`).
* (R4) the scalar, the couplings up to sign (square roots of the cross ratios, `crossRatioAt`),
  the Hadamard factor and the phases by quotients of `B₀`, with their tests (`Step8Pass`), and the
  laws for the profiles (`Step9Pass`).

* `formR_bipartite`: a bipartite block has a normal form exactly when magnitudes as in (R0) and a
  labelling exist for which (R1) to (R3) hold and the tests of (R4) pass; and if it has a normal
  form, the tests pass for all such magnitudes and labellings and for every choice of the square
  roots.
* `formR_nonbipartite`: the same for a symmetric block, with one labelling of its colours (the
  data of the columns equal to those of the rows).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices

/-- **Form (QR), for a bipartite block.** A block `A` has a bipartite normal form if and only if
there are magnitudes as in (R0) and a labelling of its colours by bit vectors and indices such
that the twin classes are the sets of colours with one label (`ClassPass`), (R1) to (R3) hold on
`A/(ρ ρ')` (`QuotientSpec`), and, the couplings being square roots of the cross ratios, the tests
of (R4) pass (`Step8Pass`, `Step9Pass`). If the block has a bipartite normal form, the tests pass
for all such magnitudes and labellings and for every choice of the square roots. -/
theorem formR_bipartite {l r : ℕ} {A : Fin l → Fin r → ℂ} [NeZero l] :
    (HasBipartiteNormalForm A ↔ ∃ L : Labelling A, L.ClassPass ∧ L.QuotientSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass) ∧
    (HasBipartiteNormalForm A → ∀ L : Labelling A, L.ClassPass → L.QuotientSpec →
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) → L.Step8Pass ∧ L.Step9Pass) :=
  ⟨hasBipartiteNormalForm_iff_steps, fun ⟨F⟩ L hC hQ hsq => steps_pass_of_form F L hC hQ hsq⟩

/-- **Form (QR), for a nonbipartite block.** A symmetric block `A` has a normal form if and only if
there are magnitudes as in (R0) and one labelling of its colours (the same on rows and columns,
`Symmetric`) such that the twin classes are the sets of colours with one label (`ClassPass`),
(R1) to (R3) hold on `A/(ρ ρ)` (`QuotientSpec`), and, the couplings being square roots of the
cross ratios, the tests of (R4) pass (`Step8Pass`, `Step9Pass`). If the block has a normal form,
the tests pass for all such magnitudes and labellings, symmetric or not, and for every choice of
the square roots. -/
theorem formR_nonbipartite {q : ℕ} {A : Fin q → Fin q → ℂ} [NeZero q]
    (hA : ∀ x y, A x y = A y x) :
    (HasNormalForm A ↔ ∃ L : Labelling A, L.Symmetric ∧ L.ClassPass ∧ L.QuotientSpec ∧
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) ∧ L.Step8Pass ∧ L.Step9Pass) ∧
    (HasNormalForm A → ∀ L : Labelling A, L.ClassPass → L.QuotientSpec →
      (∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) → L.Step8Pass ∧ L.Step9Pass) := by
  refine ⟨⟨fun ⟨F⟩ => ?_, fun ⟨L, hS, hC, _, _, h8, h9⟩ => hasNormalForm_of_steps hA L hS hC h8 h9⟩,
    fun ⟨F⟩ L hC hQ hsq => steps_pass_of_form F.toBipartite L hC hQ hsq⟩
  set Fb := F.toBipartite
  have hC := classPass_ofForm Fb
  have hQ := quotientSpec_ofForm Fb
  have hsq := coupling_sq_ofForm Fb
  exact ⟨labellingOfForm Fb, ⟨rfl, rfl, rfl, rfl, rfl⟩, hC, hQ, hsq,
    steps_pass_of_form Fb _ hC hQ hsq⟩

end SymPlGH.Paper.Procedure
