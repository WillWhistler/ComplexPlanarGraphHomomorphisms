module

public import SymPlGH.Problem.DiagonalGauge
public import SymPlGH.Problem.MonomialMatrix
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.PullbackMeasure
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion

/-!
# Twin classes of a phased bipartite block

A surjective colour expansion with nonzero amplitudes preserves
the proportional-row classes of its core. For a reduced core,
this gives the twin-class term of the induction measure directly.
-/

@[expose] public section

namespace SymPlGH.GHStatement

/-- For an amplitude expansion along a surjective class map with nonzero amplitudes, two rows are
    proportional exactly when their classes' rows are. -/
theorem rowProportional_iff_of_amplitudeExpansion
    {K : Type} [Field K] {q m : ℕ}
    (M : SymmetricInteraction K q) (N : SymmetricInteraction K m)
    (classOf : Fin q → Fin m) (classes : Function.Surjective classOf)
    (amplitude : Fin q → K) (nonzero : ∀ i, amplitude i ≠ 0)
    (entry : ∀ i j, M.table i j =
      amplitude i * N.table (classOf i) (classOf j) * amplitude j)
    (i j : Fin q) :
    RowProportional M i j ↔ RowProportional N (classOf i) (classOf j) := by
  let pullback : SymmetricInteraction K q := {
    table := fun a b => N.table (classOf a) (classOf b)
    symmetric := fun a b => N.symmetric (classOf a) (classOf b)
  }
  have same : M = pullback.diagonalGauge amplitude := by
    apply SymmetricInteraction.ext_table
    exact entry
  rw [same, rowProportional_diagonalGauge_iff pullback amplitude nonzero]
  constructor
  · rintro ⟨scalar, hs, row⟩
    refine ⟨scalar, hs, ?_⟩
    intro k
    obtain ⟨col, rfl⟩ := classes k
    exact row col
  · exact rowProportional_of_pullback N pullback classOf (fun _ _ => rfl)

end SymPlGH.GHStatement

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement

variable {F : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

/-- Each shore meets every class, and the symmetric core has distinct
proportional-row classes at distinct colours. -/
structure HasReducedCore : Prop where
  leftSurjective : Function.Surjective D.leftClass
  rightSurjective : Function.Surjective D.rightClass
  reduced : ∀ i j,
    RowProportional D.completedPresentation.symmetricBlockPresentation.interaction i j →
      i = j

/-- Reduced rows and columns of the rectangular core give a reduced
symmetric core when each row and column contains a nonzero entry. -/
theorem hasReducedCore_of_shores
    (leftSurjective : Function.Surjective D.leftClass)
    (rightSurjective : Function.Surjective D.rightClass)
    (nonzeroRow : ∀ i, ∃ k, D.core i k ≠ 0)
    (nonzeroColumn : ∀ j, ∃ k, D.core k j ≠ 0)
    (distinctRows : ∀ i j (scalar : F.K), scalar ≠ 0 →
      (∀ k, D.core i k = scalar * D.core j k) → i = j)
    (distinctColumns : ∀ i j (scalar : F.K), scalar ≠ 0 →
      (∀ k, D.core k i = scalar * D.core k j) → i = j) :
    D.HasReducedCore := by
  refine ⟨leftSurjective, rightSurjective, ?_⟩
  let e : Fin c ⊕ Fin d ≃ Fin (c + d) := finSumFinEquiv
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  change (∃ scalar : F.K, scalar ≠ 0 ∧ ∀ k : Fin (c + d),
    symmetricBlock D.core (e a) k = scalar * symmetricBlock D.core (e b) k) → _
  rintro ⟨scalar, nz, row⟩
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      have h := distinctRows i j scalar nz (fun k => by
        simpa [e]
          using row (e (Sum.inr k)))
      simp [h]
    | inr j =>
      obtain ⟨k, hk⟩ := nonzeroRow i
      have h := row (e (Sum.inr k))
      simp [e] at h
      exact (hk h).elim
  | inr i =>
    cases b with
    | inl j =>
      obtain ⟨k, hk⟩ := nonzeroColumn i
      have h := row (e (Sum.inl k))
      simp [e] at h
      exact (hk h).elim
    | inr j =>
      have h := distinctColumns i j scalar nz (fun k => by
        simpa [e]
          using row (e (Sum.inl k)))
      simp [h]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
