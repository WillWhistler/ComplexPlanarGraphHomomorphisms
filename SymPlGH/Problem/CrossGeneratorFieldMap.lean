module

public import SymPlGH.Problem.GeneratedEntryFieldEquiv
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Problem.CoefficientFieldBranches

/-!
# Transporting a rectangular generator chart across a field embedding

The chart retains its integer exponent vectors, with only the exact
embedding applied to its phases and generators. This permits a fixed
common field for all coefficients in a given specialization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Problem

variable {l r : ℕ} (P : Presentation l r)
variable (G : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] G.K)

/-- The rectangular table in a fixed extension of its exact field. -/
def mapBlockField : Presentation l r :=
  unmarkedPresentation G (fun x y => φ (P.block x y))

/-- Mapping the block field maps each table entry. -/
theorem mapBlockField_entry (i j : Fin (l + r)) :
    φ (P.symmetricBlockPresentation.interaction.table i j) =
      (mapBlockField P G φ).symmetricBlockPresentation.interaction.table i j := by
  change φ (symmetricBlock P.block i j) =
    symmetricBlock (fun x y => φ (P.block x y)) i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp [symmetricBlock]

private theorem symmetricInteraction_eq_of_table {K : Type} {q : ℕ}
    (A B : SymmetricInteraction K q) (h : A.table = B.table) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Mapping the block field keeps the interaction. -/
theorem mapBlockField_interaction :
    (mapBlockField P G φ).symmetricBlockPresentation.interaction =
      (P.symmetricBlockPresentation.mapField G φ).interaction := by
  apply symmetricInteraction_eq_of_table
  funext i j
  exact (mapBlockField_entry P G φ i j).symm

/-- The symmetric block presentation of the field-mapped presentation is the field map of the
    symmetric block presentation. -/
theorem symmetricBlockPresentation_mapBlockField :
    (mapBlockField P G φ).symmetricBlockPresentation =
      P.symmetricBlockPresentation.mapField G φ := by
  exact congrArg (fun N : SymmetricInteraction G.K (l + r) =>
    ({ field := G, interaction := N } : SymPlGH.GHStatement.Presentation (l + r)))
      (mapBlockField_interaction P G φ)

variable {J : Type} [Fintype J]

end SymPlGH.TwoSorted
