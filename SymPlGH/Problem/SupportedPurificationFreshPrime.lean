module

public import SymPlGH.Problem.SplitPrimeFreshWitness
public import SymPlGH.Problem.LaurentGeneratorModel
public import SymPlGH.Problem.SupportedGeneratorPhase
public import SymPlGH.Core.SupportedProductHom
public import SymPlGH.Problem.SeparatedPrimeProductMaps
/-!
# Fresh-prime separation for a prime-purified GH table with zeros

The prime-purification character prints every nonzero entry of a
symmetric GH table as a finite-order phase times old prime
coordinates. Zero entries contribute the unit one to the product
independence test. This includes off-diagonal bipartite matrices.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Classical
open SymPlGH.Problem
open SymPlGH.Core
open PlanarHom.Complexity

variable {q : ℕ}

/-- A locally nonzero entry of the purified table is the value of the
split-prime character on its original entry. -/
theorem primePurifiedExact_table_eq_character_at
    (P : Presentation q)
    (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (J T : Type) [Fintype J] [CommGroup T]
    (split : ghBinaryValueGroup P ≃*
      (J → Multiplicative ℤ) × T)
    (hcharacter : pure = purificationOfValueGroup
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      (SymPlGH.Core.splitPrimeCharacter J split
        (embeddedValueGroupCharacter
          (purificationPresentation P)
          (presentationComplexEmbedding (purificationPresentation P))
          (fun _ : Unit => 1) (binaryFamily P.interaction))))
    (i j : Fin q) (hne : P.interaction.table i j ≠ 0) :
    (primePurifiedExactPresentation P pure).interaction.table i j =
      ((fieldPrimeValueGroupCharacter
        (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        J T split (ghBinaryEntryAt P i j hne)).val : P.field.K) := by
  let embedding := presentationComplexEmbedding
    (purificationPresentation P)
  have hfield :
    (primePurifiedExactPresentation P pure).interaction.table i j =
      fieldPrimePurification (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        J T split (P.interaction.table i j) := by
    apply embedding.injective
    rw [primePurifiedExactInteraction_embeds P pure hpure i j]
    change pure (P.interaction.table i j) =
      embedding (fieldPrimePurification
        (purificationPresentation P) (fun _ : Unit => 1)
        (binaryFamily P.interaction) J T split
        (P.interaction.table i j))
    rw [hcharacter]
    exact (fieldPrimePurification_toComplex
      (purificationPresentation P) embedding
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      J T split (P.interaction.table i j)).symm
  rw [hfield]
  let assignment : Fin (1 + 1) → Fin q :=
    Fin.snoc (fun _ : Fin 1 => i) j
  have hsource : binaryFamily P.interaction () assignment =
      P.interaction.table i j := by
    have hlast : (1 : Fin (1 + 1)) = Fin.last 1 := by decide
    simp only [binaryFamily, binaryTable, assignment,
      Fin.snoc_apply_zero, hlast, Fin.snoc_last]
  have hnonzero : binaryFamily P.interaction () assignment ≠ 0 := by
    rw [hsource]
    exact hne
  have hentry :
      (⟨Units.mk0 (binaryFamily P.interaction () assignment)
          hnonzero,
        familyValue_mem_group (purificationPresentation P)
          (fun _ : Unit => 1) (binaryFamily P.interaction)
          () assignment hnonzero⟩ : ghBinaryValueGroup P) =
        ghBinaryEntryAt P i j hne := by
    apply Subtype.ext
    apply Units.val_injective
    change binaryFamily P.interaction () assignment =
      ((ghBinaryEntryAt P i j hne).val :
        (purificationPresentation P).K)
    exact hsource.trans (ghBinaryEntryAt_val P i j hne).symm
  have hlookup := fieldPurificationOfValueGroup_family_nonzero
    (purificationPresentation P)
    (fun _ : Unit => 1) (binaryFamily P.interaction)
    (fieldPrimeValueGroupCharacter
      (purificationPresentation P)
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      J T split) () assignment hnonzero
  change fieldPurificationOfValueGroup
      (purificationPresentation P)
      (fun _ : Unit => 1) (binaryFamily P.interaction)
      (fieldPrimeValueGroupCharacter
        (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        J T split) (P.interaction.table i j) = _
  calc
    _ = fieldPurificationOfValueGroup
        (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        (fieldPrimeValueGroupCharacter
          (purificationPresentation P)
          (fun _ : Unit => 1) (binaryFamily P.interaction)
          J T split)
        (binaryFamily P.interaction () assignment) := by
          exact congrArg _ hsource.symm
    _ = ((fieldPrimeValueGroupCharacter
        (purificationPresentation P)
        (fun _ : Unit => 1) (binaryFamily P.interaction)
        J T split)
        ⟨Units.mk0 (binaryFamily P.interaction () assignment)
          hnonzero,
          familyValue_mem_group (purificationPresentation P)
            (fun _ : Unit => 1) (binaryFamily P.interaction)
            () assignment hnonzero⟩).val := hlookup
    _ = _ := congrArg
      (fun g : ghBinaryValueGroup P =>
        (fieldPrimeValueGroupCharacter
          (purificationPresentation P)
          (fun _ : Unit => 1) (binaryFamily P.interaction)
          J T split g).val) hentry

end SymPlGH.GHStatement
