module

public import SymPlGH.Problem.Twin.TwinMeasure

/-!
# Twin-class measure under colour pullback

Restricting or duplicating colours by a fixed map cannot create new
proportional-row classes. The result supplies the measure inequality for
genuine descents that query a proper colour subset. It is independent of
the graph transformations and oracle reductions used by those descents.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q r : ℕ}

/-- A proportional-row equation remains true after pulling both matrix
coordinates through the same colour map. -/
theorem rowProportional_of_pullback
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (colour : Fin r → Fin q)
    (hentry : ∀ i j, N.table i j = M.table (colour i) (colour j))
    {i j : Fin r}
    (hrow : RowProportional M (colour i) (colour j)) :
    RowProportional N i j := by
  obtain ⟨scalar, hscalar, hrow⟩ := hrow
  refine ⟨scalar, hscalar, ?_⟩
  intro column
  rw [hentry, hentry]
  exact hrow (colour column)

/-- The quotient classes of a pulled-back matrix inject into the
original quotient classes by choosing a representative colour. -/
noncomputable def twinClassPullbackEmbedding
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (colour : Fin r → Fin q)
    (hentry : ∀ i j, N.table i j = M.table (colour i) (colour j)) :
    TwinClass N ↪ TwinClass M where
  toFun bucket :=
    twinClassOf M (colour (twinRepresentative N bucket))
  inj' := by
    intro first second heq
    have hrow : RowProportional N
        (twinRepresentative N first)
        (twinRepresentative N second) :=
      rowProportional_of_pullback M N colour hentry
        (Quotient.exact heq)
    have hclasses :
        twinClassOf N (twinRepresentative N first) =
          twinClassOf N (twinRepresentative N second) :=
      Quotient.sound hrow
    simpa only [twinClassOf_representative] using hclasses

/-- A colour pullback has at most as many twin classes. -/
theorem twinClass_card_le_of_pullback
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (colour : Fin r → Fin q)
    (hentry : ∀ i j, N.table i j = M.table (colour i) (colour j)) :
    Fintype.card (TwinClass N) ≤ Fintype.card (TwinClass M) :=
  Fintype.card_le_of_injective
    (twinClassPullbackEmbedding M N colour hentry)
    (twinClassPullbackEmbedding M N colour hentry).injective

/-- A pullback to fewer colours is a strict lexicographic descent even
when the number of proportional-row classes is unchanged. -/
theorem twinMeasure_lt_of_pullback_fewer_colours
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (colour : Fin r → Fin q)
    (hentry : ∀ i j, N.table i j = M.table (colour i) (colour j))
    (hcolours : r < q) :
    twinMeasure N < twinMeasure M := by
  have hclasses := twinClass_card_le_of_pullback
    M N colour hentry
  rcases hclasses.eq_or_lt with heq | hlt
  · exact twinMeasure_lt_of_fewer_colours N M heq hcolours
  · exact twinMeasure_lt_of_fewer_classes N M hlt

/-- A proper embedded colour subset supplies the strict size premise
for the pullback descent. -/
theorem twinMeasure_lt_of_proper_colour_embedding
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction K r)
    (colour : Fin r ↪ Fin q)
    (hentry : ∀ i j,
      N.table i j = M.table (colour i) (colour j))
    (hproper : ¬ Function.Surjective colour) :
    twinMeasure N < twinMeasure M := by
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin q) :=
    Fintype.card_lt_of_injective_not_surjective
      colour colour.injective hproper
  exact twinMeasure_lt_of_pullback_fewer_colours
    M N colour hentry (by simpa using hcard)

end SymPlGH.GHStatement
