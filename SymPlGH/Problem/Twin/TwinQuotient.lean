module

public import SymPlGH.Problem.Twin.TwinContraction

/-!
# Canonical proportional-row classes for symmetric GH matrices

Two colours share a class when their rows differ by a nonzero scalar.
All zero rows share one class, while no zero row is identified with a
nonzero row. A representative and its row factor are chosen for each
class. The factorization below supplies the hypotheses of the exact
contraction theorem without dividing matrix entries.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type} [Field K] {q : ℕ}

/-- Proportionality uses a nonzero scalar, so it is an equivalence
relation even when a matrix has a zero row. -/
def RowProportional (M : SymmetricInteraction K q)
    (i j : Fin q) : Prop :=
  ∃ scalar : K, scalar ≠ 0 ∧
    ∀ k : Fin q, M.table i k = scalar * M.table j k

/-- Row proportionality is reflexive. -/
theorem rowProportional_refl (M : SymmetricInteraction K q)
    (i : Fin q) : RowProportional M i i := by
  refine ⟨1, one_ne_zero, ?_⟩
  intro k
  simp

/-- Row proportionality is symmetric. -/
theorem rowProportional_symm (M : SymmetricInteraction K q)
    {i j : Fin q} (h : RowProportional M i j) :
    RowProportional M j i := by
  obtain ⟨scalar, hscalar, hrow⟩ := h
  refine ⟨scalar⁻¹, inv_ne_zero hscalar, ?_⟩
  intro k
  calc
    M.table j k = scalar⁻¹ * (scalar * M.table j k) := by
      simp [hscalar]
    _ = scalar⁻¹ * M.table i k := by rw [← hrow k]

/-- Row proportionality is transitive. -/
theorem rowProportional_trans (M : SymmetricInteraction K q)
    {i j k : Fin q}
    (hij : RowProportional M i j)
    (hjk : RowProportional M j k) :
    RowProportional M i k := by
  obtain ⟨left, hleft, hleftRow⟩ := hij
  obtain ⟨right, hright, hrightRow⟩ := hjk
  refine ⟨left * right, mul_ne_zero hleft hright, ?_⟩
  intro column
  calc
    M.table i column = left * M.table j column := hleftRow column
    _ = left * (right * M.table k column) := by rw [hrightRow column]
    _ = (left * right) * M.table k column := by ring

/-- The equivalence on colours given by proportionality of their rows. -/
def rowProportionalSetoid (M : SymmetricInteraction K q) :
    Setoid (Fin q) where
  r := RowProportional M
  iseqv := ⟨rowProportional_refl M,
    rowProportional_symm M, rowProportional_trans M⟩

/-- The number of these classes is the first coordinate of the GH
induction measure. -/
def TwinClass (M : SymmetricInteraction K q) : Type :=
  Quotient (rowProportionalSetoid M)

/-- `TwinClass M` is finite. -/
noncomputable instance twinClassFintype
    (M : SymmetricInteraction K q) : Fintype (TwinClass M) := by
  classical
  exact Quotient.fintype (rowProportionalSetoid M)

/-- The twin class of a colour. -/
def twinClassOf (M : SymmetricInteraction K q)
    (i : Fin q) : TwinClass M :=
  Quotient.mk (rowProportionalSetoid M) i

/-- A chosen representative colour of a twin class. -/
noncomputable def twinRepresentative
    (M : SymmetricInteraction K q) (c : TwinClass M) : Fin q :=
  Quotient.out c

/-- The twin class of the representative of a class is that class. -/
theorem twinClassOf_representative
    (M : SymmetricInteraction K q) (c : TwinClass M) :
    twinClassOf M (twinRepresentative M c) = c :=
  Quotient.out_eq c

/-- The twin class map is surjective. -/
theorem twinClassOf_surjective
    (M : SymmetricInteraction K q) :
    Function.Surjective (twinClassOf M) := by
  intro c
  exact ⟨twinRepresentative M c,
    twinClassOf_representative M c⟩

/-- Every colour is proportional to its class representative. -/
theorem rowProportional_representative
    (M : SymmetricInteraction K q) (i : Fin q) :
    RowProportional M i
      (twinRepresentative M (twinClassOf M i)) := by
  change (rowProportionalSetoid M).r i
    (twinRepresentative M (twinClassOf M i))
  exact Quotient.exact
    (twinClassOf_representative M (twinClassOf M i)).symm

/-- The row factor of a colour relative to its class representative.
It is nonzero even for a zero row, where any nonzero factor works. -/
noncomputable def twinAmplitude
    (M : SymmetricInteraction K q) (i : Fin q) : K :=
  Classical.choose (rowProportional_representative M i)

/-- Every twin amplitude is nonzero. -/
theorem twinAmplitude_ne_zero
    (M : SymmetricInteraction K q) (i : Fin q) :
    twinAmplitude M i ≠ 0 :=
  (Classical.choose_spec
    (rowProportional_representative M i)).1

/-- Each row of the interaction is its twin amplitude times the row of its class representative. -/
theorem twinAmplitude_row
    (M : SymmetricInteraction K q) (i k : Fin q) :
    M.table i k = twinAmplitude M i *
      M.table (twinRepresentative M (twinClassOf M i)) k :=
  (Classical.choose_spec
    (rowProportional_representative M i)).2 k

/-- The quotient interaction on twin classes, read at the representatives. -/
noncomputable def twinQuotientInteraction
    (M : SymmetricInteraction K q) :
    TwinClass M → TwinClass M → K :=
  fun c d => M.table (twinRepresentative M c)
    (twinRepresentative M d)

/-- The twin quotient interaction is symmetric. -/
theorem twinQuotientInteraction_symmetric
    (M : SymmetricInteraction K q) (c d : TwinClass M) :
    twinQuotientInteraction M c d =
      twinQuotientInteraction M d c :=
  M.symmetric _ _

private theorem twinAmplitude_column
    (M : SymmetricInteraction K q) (i k : Fin q) :
    M.table i k = twinAmplitude M k *
      M.table i (twinRepresentative M (twinClassOf M k)) := by
  calc
    M.table i k = M.table k i := M.symmetric i k
    _ = twinAmplitude M k *
        M.table (twinRepresentative M (twinClassOf M k)) i :=
      twinAmplitude_row M k i
    _ = twinAmplitude M k *
        M.table i (twinRepresentative M (twinClassOf M k)) := by
      rw [M.symmetric]

/-- The quotient has no distinct proportional rows, including zero
rows: the latter already form one original equivalence class. -/
theorem twinQuotient_proportional_rows_eq
    (M : SymmetricInteraction K q)
    (c d : TwinClass M)
    (h : ∃ scalar : K, scalar ≠ 0 ∧
      ∀ x : TwinClass M,
        twinQuotientInteraction M c x =
          scalar * twinQuotientInteraction M d x) :
    c = d := by
  obtain ⟨scalar, hscalar, hrow⟩ := h
  have hrepresentatives :
      RowProportional M
        (twinRepresentative M c)
        (twinRepresentative M d) := by
    refine ⟨scalar, hscalar, ?_⟩
    intro k
    calc
      M.table (twinRepresentative M c) k =
          twinAmplitude M k *
            M.table (twinRepresentative M c)
              (twinRepresentative M (twinClassOf M k)) :=
        twinAmplitude_column M _ _
      _ = twinAmplitude M k *
          twinQuotientInteraction M c (twinClassOf M k) := rfl
      _ = twinAmplitude M k *
          (scalar * twinQuotientInteraction M d (twinClassOf M k)) := by
        rw [hrow]
      _ = scalar *
          (twinAmplitude M k *
            twinQuotientInteraction M d (twinClassOf M k)) := by
        ring
      _ = scalar * M.table (twinRepresentative M d) k := by
        change scalar *
          (twinAmplitude M k *
            M.table (twinRepresentative M d)
              (twinRepresentative M (twinClassOf M k))) = _
        rw [← twinAmplitude_column M (twinRepresentative M d) k]
  have hclasses :
      twinClassOf M (twinRepresentative M c) =
        twinClassOf M (twinRepresentative M d) :=
    Quotient.sound hrepresentatives
  simpa only [twinClassOf_representative] using hclasses

/-- Every entry factors through the chosen row classes and amplitudes.
Symmetry supplies the second amplitude. -/
theorem twinMatrix_factorization
    (M : SymmetricInteraction K q) (i j : Fin q) :
    M.table i j =
      twinAmplitude M i * twinAmplitude M j *
        twinQuotientInteraction M
          (twinClassOf M i) (twinClassOf M j) := by
  calc
    M.table i j = twinAmplitude M i *
        M.table (twinRepresentative M (twinClassOf M i)) j :=
      twinAmplitude_row M i j
    _ = twinAmplitude M i *
        M.table j (twinRepresentative M (twinClassOf M i)) := by
      rw [M.symmetric]
    _ = twinAmplitude M i *
        (twinAmplitude M j *
          M.table (twinRepresentative M (twinClassOf M j))
            (twinRepresentative M (twinClassOf M i))) := by
      rw [twinAmplitude_row M j]
    _ = twinAmplitude M i * twinAmplitude M j *
        twinQuotientInteraction M
          (twinClassOf M i) (twinClassOf M j) := by
      rw [M.symmetric]
      simp [twinQuotientInteraction, mul_assoc]

/-- The canonical moment of one proportional-row class. -/
noncomputable def twinMoment
    (M : SymmetricInteraction K q)
    (weight : Fin q → ℕ → K)
    (c : TwinClass M) (degree : ℕ) : K := by
  classical
  exact ∑ i : Fin q,
    if twinClassOf M i = c then
      twinAmplitude M i ^ degree * weight i degree
    else 0

/-- Enumerate the finite class type by its exact cardinality. -/
noncomputable def twinClassEquivFin
    (M : SymmetricInteraction K q) :
    TwinClass M ≃ Fin (Fintype.card (TwinClass M)) :=
  Fintype.equivFin _

/-- The number of the twin class of a colour. -/
noncomputable def twinClassIndex
    (M : SymmetricInteraction K q) (i : Fin q) :
    Fin (Fintype.card (TwinClass M)) :=
  (twinClassEquivFin M) (twinClassOf M i)

/-- The quotient interaction as an ordinary fixed-field GH
presentation on `Fin m` colours. -/
noncomputable abbrev twinQuotientPresentation
    (P : Presentation q) :
    Presentation (Fintype.card (TwinClass P.interaction)) where
  field := P.field
  interaction := {
    table := fun c d =>
      twinQuotientInteraction P.interaction
        ((twinClassEquivFin P.interaction).symm c)
        ((twinClassEquivFin P.interaction).symm d)
    symmetric := by
      intro c d
      exact twinQuotientInteraction_symmetric P.interaction _ _
  }

/-- The indexed quotient has no two distinct rows related by a
nonzero scalar. In particular its zero rows form at most one class. -/
theorem twinQuotientPresentation_reduced
    (P : Presentation q)
    (c d : Fin (Fintype.card (TwinClass P.interaction)))
    (h : ∃ scalar : P.field.K, scalar ≠ 0 ∧
      ∀ x : Fin (Fintype.card (TwinClass P.interaction)),
        (twinQuotientPresentation P).interaction.table c x =
          scalar *
            (twinQuotientPresentation P).interaction.table d x) :
    c = d := by
  obtain ⟨scalar, hscalar, hrow⟩ := h
  let equiv := twinClassEquivFin P.interaction
  have hclasses := twinQuotient_proportional_rows_eq
    P.interaction (equiv.symm c) (equiv.symm d)
    (by
      refine ⟨scalar, hscalar, ?_⟩
      intro x
      have hinstance := hrow (equiv x)
      simpa [twinQuotientPresentation, equiv] using hinstance)
  exact equiv.symm.injective hclasses

/-- The interaction factors as the two twin amplitudes times the quotient interaction. -/
theorem twinQuotientPresentation_factorization
    (P : Presentation q) (i j : Fin q) :
    P.interaction.table i j =
      twinAmplitude P.interaction i *
        twinAmplitude P.interaction j *
        (twinQuotientPresentation P).interaction.table
          (twinClassIndex P.interaction i)
          (twinClassIndex P.interaction j) := by
  simpa [twinQuotientPresentation, twinClassIndex] using
    twinMatrix_factorization P.interaction i j

/-- The canonical quotient has an official `Fin m` presentation, and
its degree moments reproduce every planar GH value exactly. -/
theorem value_eq_indexedTwinQuotient
    (P : Presentation q)
    (input : PlanarCounting.Statement.PlaneGraphInput) :
    value P input =
      degreeWeightedValue (twinQuotientPresentation P)
        (contractedWeight P
          (twinClassIndex P.interaction)
          (twinAmplitude P.interaction)
          (fun _ _ => 1)) input := by
  rw [← degreeWeightedValue_one_eq_value P input]
  exact degreeWeightedValue_contraction P
    (twinQuotientPresentation P).interaction
    (twinClassIndex P.interaction)
    (twinAmplitude P.interaction)
    (fun _ _ => 1)
    (twinQuotientPresentation_factorization P) input

end SymPlGH.GHStatement
