module

public import SymPlGH.Problem.CrossMinorTwinClasses
public import SymPlGH.Problem.CaiChen.CaiChenJointPrimeTableTests
public import SymPlGH.Problem.PrimePurificationRange
public import PlanarHom.ProductCompatibility

/-!
# Prime purification of a GH matrix

The finite-family prime-coordinate construction already provides a
purification of a binary table. Its zero and minor tests preserve the
GH induction measure, and its product tests supply the interpolation
collision invariant. Every purified entry lies in the original exact
number field. Costed public interpolation is formalized separately.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH.Problem
open Classical

/-- The interaction table of a symmetric interaction as a function of a two-pin assignment. -/
def binaryTable {K : Type} {q : ℕ}
    (M : SymmetricInteraction K q) :
    (Fin (1 + 1) → Fin q) → K :=
  fun assignment => M.table (assignment 0) (assignment 1)

/-- The one-member family consisting of the binary table of an interaction. -/
def binaryFamily {K : Type} {q : ℕ}
    (M : SymmetricInteraction K q) :
    (i : Unit) →
      (Fin ((fun _ : Unit => 1) i + 1) → Fin q) → K :=
  fun _ => binaryTable M

private def binaryFactor {q : ℕ}
    (pair : Fin q × Fin q) :
    FamilyFactor q (fun _ : Unit => 1) :=
  ⟨(), Fin.snoc (fun _ : Fin 1 => pair.1) pair.2⟩

/-- The statement presentation underlying a GH presentation, used for prime purification. -/
def purificationPresentation {q : ℕ}
    (P : Presentation q) :
    SymPlGH.Statement.Presentation q where
  K := P.field.K
  field := P.field.field
  algebra := P.field.algebra
  dimension := P.field.dimension
  coordinates := P.field.coordinates
  intoQbar := P.field.intoQbar
  palette := ⟨[], []⟩

private theorem purificationPresentation_field {q : ℕ}
    (P : Presentation q) :
    (purificationPresentation P).field = P.field.field := rfl

/-- Apply a prime-coordinate map entrywise to a symmetric matrix. -/
def purifiedInteraction {q : ℕ} (P : Presentation q)
    (pure : P.field.K → ℂ) : SymmetricInteraction ℂ q where
  table i j := pure (P.interaction.table i j)
  symmetric i j := congrArg pure (P.interaction.symmetric i j)

/-- The intrinsic table tests of a prime purification preserve the
canonical twin-class count, including zero rows. -/
theorem primePurification_twinMeasure_eq {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (htests : PrimePurificationTableTests
      (purificationPresentation P) 1
      (binaryTable P.interaction) pure) :
    twinMeasure P.interaction =
      twinMeasure (purifiedInteraction P pure) := by
  apply twinMeasure_eq_of_zeroAndCrossMinors
  · intro i j
    have h := htests.zero_iff
      (Fin.snoc (fun _ : Fin 1 => i) j)
    have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
    simp only [binaryTable, Fin.snoc_apply_zero,
      hlast, Fin.snoc_last] at h
    rw [← purificationPresentation_field P]
    convert h.symm using 1 <;> rfl
  · intro i j a b
    have h := htests.minor_eq_iff
      (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) a b
    have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
    simp only [binaryTable, Fin.snoc_apply_zero,
      hlast, Fin.snoc_last] at h
    rw [← purificationPresentation_field P]
    convert h using 1 <;> rfl

/-- The generated value group supplies a prime purification with the
same GH twin measure. The map is not asserted to be an encoded
polynomial-time computation. -/
theorem exists_primePurification_twinMeasure_eq {q : ℕ}
    (P : Presentation q) :
    ∃ pure : P.field.K → ℂ,
      IsPrimeGroupPurification
        (purificationPresentation P)
        (presentationComplexEmbedding (purificationPresentation P))
        (fun _ : Unit => 1) (binaryFamily P.interaction) pure ∧
      twinMeasure P.interaction =
        twinMeasure (purifiedInteraction P pure) := by
  obtain ⟨pure, hpure⟩ := exists_primeGroupPurification
    (purificationPresentation P)
    (presentationComplexEmbedding (purificationPresentation P))
    (fun _ : Unit => 1) (binaryFamily P.interaction)
  refine ⟨pure, hpure, ?_⟩
  apply primePurification_twinMeasure_eq P pure
  simpa [binaryFamily] using
    (primeGroupPurification_component_tableTests
      (purificationPresentation P)
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      pure hpure ())

/-- Prime purification preserves and reflects equality of every two
products of GH edge entries. The products may have different lengths
and may vanish. -/
theorem primePurification_edgeProducts_eq_iff {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (first second : List (Fin q × Fin q)) :
    (first.map (fun pair =>
      P.interaction.table pair.1 pair.2)).prod =
      (second.map (fun pair =>
        P.interaction.table pair.1 pair.2)).prod ↔
    (first.map (fun pair =>
      pure (P.interaction.table pair.1 pair.2))).prod =
      (second.map (fun pair =>
        pure (P.interaction.table pair.1 pair.2))).prod := by
  have h := primeGroupPurification_allProducts_eq_iff
    (purificationPresentation P)
    (presentationComplexEmbedding (purificationPresentation P))
    (fun _ : Unit => 1) (binaryFamily P.interaction)
    pure hpure (first.map binaryFactor) (second.map binaryFactor)
  have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
  simp only [familySourceProduct, familyFactorValue,
    binaryFamily, binaryTable, binaryFactor, List.map_map,
    Function.comp_def, Fin.snoc_apply_zero,
    hlast, Fin.snoc_last] at h
  convert h using 1; rfl

private theorem primePurification_entry_in_range {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (i j : Fin q) :
    ∃ value : P.field.K,
      presentationComplexEmbedding (purificationPresentation P) value =
        pure (P.interaction.table i j) := by
  have h := primeGroupPurification_family_in_range
    (purificationPresentation P)
    (presentationComplexEmbedding (purificationPresentation P))
    (fun _ : Unit => 1) (binaryFamily P.interaction)
    pure hpure () (Fin.snoc (fun _ : Fin 1 => i) j)
  have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
  simp only [binaryFamily, binaryTable,
    Fin.snoc_apply_zero, hlast, Fin.snoc_last] at h
  convert h using 1 <;> rfl

/-- Choose a source-field preimage when a complex value has one. -/
def liftPurifiedValue {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (value : P.field.K) : P.field.K :=
  if h : ∃ result : P.field.K,
      presentationComplexEmbedding (purificationPresentation P) result =
        pure value then Classical.choose h else 0

private theorem liftPurifiedValue_spec {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (value : P.field.K)
    (h : ∃ result : P.field.K,
      presentationComplexEmbedding (purificationPresentation P) result =
        pure value) :
    presentationComplexEmbedding (purificationPresentation P)
      (liftPurifiedValue P pure value) = pure value := by
  simp only [liftPurifiedValue, dite_eq_left h]
  exact Classical.choose_spec h

/-- The purified binary table represented in the same exact number
field and rational-coordinate basis as the original GH problem. -/
def primePurifiedExactInteraction {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ) :
    SymmetricInteraction P.field.K q where
  table i j := liftPurifiedValue P pure (P.interaction.table i j)
  symmetric i j := congrArg (liftPurifiedValue P pure)
    (P.interaction.symmetric i j)

/-- The GH presentation with the prime-purified interaction of the given purification map. -/
def primePurifiedExactPresentation {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ) :
    Presentation q where
  field := P.field
  interaction := primePurifiedExactInteraction P pure

/-- The prime-purified exact interaction embeds into the complex numbers through the purification. -/
theorem primePurifiedExactInteraction_embeds {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (i j : Fin q) :
    presentationComplexEmbedding (purificationPresentation P)
      ((primePurifiedExactPresentation P pure).interaction.table i j) =
        (purifiedInteraction P pure).table i j := by
  exact liftPurifiedValue_spec P pure
    (P.interaction.table i j)
    (primePurification_entry_in_range P pure hpure i j)

/-- Prime purification preserves the twin measure of the interaction. -/
theorem primePurifiedExact_twinMeasure_eq {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    twinMeasure P.interaction =
      twinMeasure (primePurifiedExactPresentation P pure).interaction := by
  have htests : PrimePurificationTableTests
      (purificationPresentation P) 1
      (binaryTable P.interaction) pure := by
    simpa [binaryFamily] using
      (primeGroupPurification_component_tableTests
        (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        pure hpure ())
  have hcomplex := primePurification_twinMeasure_eq P pure htests
  have hmap := twinMeasure_eq_of_embeddingTable
    (primePurifiedExactPresentation P pure).interaction
    (purifiedInteraction P pure)
    (presentationComplexEmbedding (purificationPresentation P))
    (primePurifiedExactInteraction_embeds P pure hpure)
  exact hcomplex.trans hmap.symm

private theorem primePurifiedExact_edgeProduct_embeds {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (edges : List (Fin q × Fin q)) :
    presentationComplexEmbedding (purificationPresentation P)
      ((edges.map (fun pair =>
        (primePurifiedExactPresentation P pure).interaction.table
          pair.1 pair.2)).prod) =
    (edges.map (fun pair =>
      pure (P.interaction.table pair.1 pair.2))).prod := by
  let embedding := presentationComplexEmbedding
    (purificationPresentation P)
  have hproduct := map_list_prod embedding
    (edges.map (fun pair =>
      (primePurifiedExactPresentation P pure).interaction.table
        pair.1 pair.2))
  change embedding
      ((edges.map (fun pair =>
        (primePurifiedExactPresentation P pure).interaction.table
          pair.1 pair.2)).prod) =
    (edges.map (fun pair =>
      pure (P.interaction.table pair.1 pair.2))).prod
  refine hproduct.trans ?_
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro pair _
  exact primePurifiedExactInteraction_embeds
    P pure hpure pair.1 pair.2

/-- The exact purified table meets the zero-support and product-map
hypotheses of fixed-field binary interpolation. -/
theorem primePurifiedExact_hasProductMaps {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        (primePurifiedExactPresentation P pure).interaction.table
          pair.1 pair.2) := by
  apply PlanarHom.ProductCompatibility.hasProductMaps_of_compatible
  intro first second _ _ _ hsource
  have hpureProducts :=
    (primePurification_edgeProducts_eq_iff
      P pure hpure first second).mp hsource
  apply (presentationComplexEmbedding
    (purificationPresentation P)).injective
  convert hpureProducts using 1
  · exact primePurifiedExact_edgeProduct_embeds
      P pure hpure first
  · exact primePurifiedExact_edgeProduct_embeds
      P pure hpure second

/-- Injectivity of prime purification also supplies the reverse
product-collision condition, with the purified exact table as source. -/
theorem primePurifiedExact_hasProductMaps_reverse {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure) :
    PlanarHom.ProductCompatibility.HasProductMaps
      (fun pair : Fin q × Fin q =>
        (primePurifiedExactPresentation P pure).interaction.table
          pair.1 pair.2)
      (fun pair : Fin q × Fin q =>
        P.interaction.table pair.1 pair.2) := by
  apply PlanarHom.ProductCompatibility.hasProductMaps_of_compatible
  intro first second _ _ _ htarget
  have hcomplex :
      (first.map (fun pair =>
        pure (P.interaction.table pair.1 pair.2))).prod =
      (second.map (fun pair =>
        pure (P.interaction.table pair.1 pair.2))).prod := by
    calc
      _ = presentationComplexEmbedding (purificationPresentation P)
          ((first.map (fun pair =>
            (primePurifiedExactPresentation P pure).interaction.table
              pair.1 pair.2)).prod) :=
        (primePurifiedExact_edgeProduct_embeds
          P pure hpure first).symm
      _ = presentationComplexEmbedding (purificationPresentation P)
          ((second.map (fun pair =>
            (primePurifiedExactPresentation P pure).interaction.table
              pair.1 pair.2)).prod) := by
        exact congrArg
          (presentationComplexEmbedding (purificationPresentation P)) htarget
      _ = _ := primePurifiedExact_edgeProduct_embeds
        P pure hpure second
  exact (primePurification_edgeProducts_eq_iff
    P pure hpure first second).mpr hcomplex

/-- Prime purification preserves the binary table's zero support in
the original exact field. -/
theorem primePurifiedExact_zero_iff {q : ℕ}
    (P : Presentation q) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (i j : Fin q) :
    P.interaction.table i j = 0 ↔
      (primePurifiedExactPresentation P pure).interaction.table i j = 0 := by
  have htests := primeGroupPurification_component_tableTests
    (purificationPresentation P)
    (fun _ : Unit => 1) (binaryFamily P.interaction)
    pure hpure ()
  have hzero := htests.zero_iff
    (Fin.snoc (fun _ : Fin 1 => i) j)
  have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
  simp only [binaryFamily, binaryTable,
    Fin.snoc_apply_zero, hlast, Fin.snoc_last] at hzero
  have hzero' :
      pure (P.interaction.table i j) = 0 ↔
      P.interaction.table i j = 0 := by
    convert hzero using 1; rfl
  have hEmbed :
      presentationComplexEmbedding (purificationPresentation P)
        ((primePurifiedExactPresentation P pure).interaction.table i j) =
      pure (P.interaction.table i j) := by
    convert primePurifiedExactInteraction_embeds
      P pure hpure i j using 1; rfl
  constructor
  · intro hz
    apply (presentationComplexEmbedding
      (purificationPresentation P)).injective
    rw [hEmbed]
    exact (hzero'.mpr hz).trans (map_zero _).symm
  · intro hz
    apply hzero'.mp
    have htarget :
        presentationComplexEmbedding (purificationPresentation P)
          ((primePurifiedExactPresentation P pure).interaction.table i j) = 0 := by
      calc
        _ = presentationComplexEmbedding (purificationPresentation P) 0 :=
          congrArg
            (presentationComplexEmbedding (purificationPresentation P)) hz
        _ = 0 := by
          convert map_zero
            (presentationComplexEmbedding (purificationPresentation P)) using 1
    exact hEmbed.symm.trans htarget

/-- Every fixed exact GH presentation has a prime-purified presentation
over the same coordinate field, with the same induction measure. The
statement does not assert a reduction between the two problems. -/
theorem exists_primePurifiedExactPresentation {q : ℕ}
    (P : Presentation q) :
    ∃ pure : P.field.K → ℂ,
      IsPrimeGroupPurification
        (purificationPresentation P)
        (presentationComplexEmbedding (purificationPresentation P))
        (fun _ : Unit => 1) (binaryFamily P.interaction) pure ∧
      twinMeasure P.interaction =
        twinMeasure (primePurifiedExactPresentation P pure).interaction ∧
      ∀ i j : Fin q,
        presentationComplexEmbedding (purificationPresentation P)
          ((primePurifiedExactPresentation P pure).interaction.table i j) =
          pure (P.interaction.table i j) := by
  obtain ⟨pure, hpure, _⟩ :=
    exists_primePurification_twinMeasure_eq P
  exact ⟨pure, hpure,
    primePurifiedExact_twinMeasure_eq P pure hpure,
    primePurifiedExactInteraction_embeds P pure hpure⟩

end SymPlGH.GHStatement
