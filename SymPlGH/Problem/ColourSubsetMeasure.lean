module

public import SymPlGH.Problem.PullbackMeasure

/-!
# Fixed colour-subset presentations and their induction measure

Any finite colour subset has a fixed `Fin` indexing and an exact
restricted interaction over the original number field. A proper subset
has strictly smaller twin-class/colour measure. The value and reduction
claims for individual restriction gadgets are separate.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {q : ℕ}

/-- The colours in a subset. -/
abbrev SubsetColour (q : ℕ) (S : Finset (Fin q)) :=
  {colour : Fin q // colour ∈ S}

/-- A numbering of the colours in a subset. -/
noncomputable def subsetIndexEquiv (S : Finset (Fin q)) :
    Fin (Fintype.card (SubsetColour q S)) ≃ SubsetColour q S :=
  (Fintype.equivFin (SubsetColour q S)).symm

/-- The embedding of the numbered subset colours into all colours. -/
noncomputable def subsetColourEmbedding (S : Finset (Fin q)) :
    Fin (Fintype.card (SubsetColour q S)) ↪ Fin q where
  toFun i := (subsetIndexEquiv S i).val
  inj' := by
    intro i j h
    exact (subsetIndexEquiv S).injective (Subtype.ext h)

/-- The embedding of a proper colour subset is not surjective. -/
theorem subsetColourEmbedding_not_surjective
    (S : Finset (Fin q)) (hproper : S ≠ Finset.univ) :
    ¬ Function.Surjective (subsetColourEmbedding S) := by
  intro hsurj
  apply hproper
  apply Finset.eq_univ_of_forall
  intro colour
  obtain ⟨index, hindex⟩ := hsurj colour
  change (subsetIndexEquiv S index).val = colour at hindex
  rw [← hindex]
  exact (subsetIndexEquiv S index).property

/-- A fixed subset retains the exact field presentation and all
matrix entries at its chosen colour names. -/
noncomputable def Presentation.restrictToFinset
    (P : Presentation q) (S : Finset (Fin q)) :
    Presentation (Fintype.card (SubsetColour q S)) where
  field := P.field
  interaction := {
    table := fun i j =>
      P.interaction.table (subsetColourEmbedding S i)
        (subsetColourEmbedding S j)
    symmetric := by
      intro i j
      exact P.interaction.symmetric _ _
  }

/-- The presentation restricted to a colour set `S` has the interaction table of `P` at the
    embedded colours. -/
@[simp] theorem Presentation.restrictToFinset_table
    (P : Presentation q) (S : Finset (Fin q))
    (i j : Fin (Fintype.card (SubsetColour q S))) :
    (P.restrictToFinset S).interaction.table i j =
      P.interaction.table (subsetColourEmbedding S i)
        (subsetColourEmbedding S j) := rfl

/-- This is the strict-measure part of every branch that passes to a
proper fixed colour subset, including split-support blocks. -/
theorem Presentation.restrictToFinset_twinMeasure_lt
    (P : Presentation q) (S : Finset (Fin q))
    (hproper : S ≠ Finset.univ) :
    twinMeasure (P.restrictToFinset S).interaction <
      twinMeasure P.interaction :=
  twinMeasure_lt_of_proper_colour_embedding
    P.interaction (P.restrictToFinset S).interaction
    (subsetColourEmbedding S)
    (fun _ _ => rfl)
    (subsetColourEmbedding_not_surjective S hproper)

end SymPlGH.GHStatement
