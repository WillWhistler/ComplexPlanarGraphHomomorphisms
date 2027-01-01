module

public import SymPlGH.Bridge.PaletteActual.PaletteActualNumericRouteTranscript
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintScheduleProgram

/-!
# Public scope rows as physical permutation tables

The public compiler emits numeric rows. A typed schedule certifies each
row as a finite permutation, and those certificates are erased from the
output encoding. Consequently the same costed numeric transcript can
be transported to a typed row list and mapped to physical route tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_paletteActualPublicCertifiedRouteTranscript := natBitEncoding
abbrev L_paletteActualPublicCertifiedRouteTranscript := listBitEncoding N_paletteActualPublicCertifiedRouteTranscript
abbrev PaletteActualPublicCertifiedRouteTranscript.LL := listBitEncoding L_paletteActualPublicCertifiedRouteTranscript
open PaletteActualPublicCertifiedRouteTranscript
private abbrev State := prodBitEncoding (prodBitEncoding N_paletteActualPublicCertifiedRouteTranscript L_paletteActualPublicCertifiedRouteTranscript) LL

/-- Erased schedule witnesses type the already printed public rows. -/
noncomputable def publicConstraintCertifiedRouteRows
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) : List CertifiedNumericRouteRow :=
  (Classical.choose
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)).certifiedStepRouteRows

/-- Forgetting row certificates recovers the exact public numeric
transcript; no route search is hidden in the typed output. -/
theorem publicConstraintCertifiedRouteRows_val
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    (publicConstraintCertifiedRouteRows F d item).map
        Subtype.val =
      (publicConstraintIdentificationScheduleProgram.run item).2 := by
  let schedule := Classical.choose
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)
  have hrun := (Classical.choose_spec
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)).2
  change schedule.certifiedStepRouteRows.map Subtype.val = _
  rw [hrun]
  exact schedule.certifiedStepRouteRows_val

theorem publicConstraintCertifiedRouteRows_encode
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    LL.encode
        ((publicConstraintIdentificationScheduleProgram.run item).2) =
      (listBitEncoding certifiedNumericRouteRowBitEncoding).encode
        (publicConstraintCertifiedRouteRows F d item) := by
  rw [← publicConstraintCertifiedRouteRows_val F d item]
  exact listBitEncoding_encode_map_of_encode_eq
    certifiedNumericRouteRowBitEncoding L_paletteActualPublicCertifiedRouteTranscript Subtype.val
    (by intro row; rfl)
    (publicConstraintCertifiedRouteRows F d item)

/-- Project the public numeric row list out of the complete numeric
transcript. -/
noncomputable def publicConstraintRawRouteRowsProgram :
    Program RawConstraint (List (List ℕ))
      RawConstraint.bitEncoding LL :=
  (projectSecond (prodBitEncoding N_paletteActualPublicCertifiedRouteTranscript L_paletteActualPublicCertifiedRouteTranscript) LL).comp
    publicConstraintIdentificationScheduleProgram

/-- The route rows program computes the route rows of the identification schedule of a constraint. -/
@[simp] theorem publicConstraintRawRouteRowsProgram_run
    (item : RawConstraint) :
    publicConstraintRawRouteRowsProgram.run item =
      (publicConstraintIdentificationScheduleProgram.run item).2 := rfl

/-- Costed public conversion to a list of certified numeric rows.
The certificate is represented by no additional bits. -/
noncomputable def publicConstraintCertifiedRouteRowsProgram
    (F : Type) [Field F] (d : ℕ) :
    Program RawConstraint (List CertifiedNumericRouteRow)
      RawConstraint.bitEncoding
      (listBitEncoding certifiedNumericRouteRowBitEncoding) := by
  let raw := publicConstraintRawRouteRowsProgram
  exact {
    run := publicConstraintCertifiedRouteRows F d
    outputSize := PolynomialOutputSize.transport_encoding
      id (publicConstraintCertifiedRouteRows F d)
      (fun _ => rfl)
      (publicConstraintCertifiedRouteRows_encode F d)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (publicConstraintCertifiedRouteRows F d)
      (fun _ => rfl)
      (publicConstraintCertifiedRouteRows_encode F d)
      raw.polytime }

/-- `publicConstraintCertifiedRouteRowsProgram` computes `publicConstraintCertifiedRouteRows`. -/
@[simp] theorem publicConstraintCertifiedRouteRowsProgram_run
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    (publicConstraintCertifiedRouteRowsProgram F d).run item =
      publicConstraintCertifiedRouteRows F d item := rfl

/-- The public scope compiler feeds the physical route-table list
through standard TM2 composition and framed-list mapping. -/
noncomputable def publicConstraintPermutationTablesProgram
    (F : Type) [Field F] (d : ℕ) :
    Program RawConstraint (List FinitePermutationTable)
      RawConstraint.bitEncoding
      (listBitEncoding finitePermutationTableBitEncoding) :=
  certifiedNumericRouteTranscriptProgram.comp
    (publicConstraintCertifiedRouteRowsProgram F d)

/-- The permutation tables program computes the permutation tables of a constraint. -/
@[simp] theorem publicConstraintPermutationTablesProgram_run
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    (publicConstraintPermutationTablesProgram F d).run item =
      (publicConstraintCertifiedRouteRows F d item).map
        CertifiedNumericRouteRow.toFinitePermutationTable := by
  simp [publicConstraintPermutationTablesProgram]

/-- The costed public compiler prints exactly the physical route
permutation tables of a typed identification schedule, along with its
independent diagonal pullback semantics. -/
theorem exists_publicConstraintPermutationTables
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    ∃ schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length,
      (publicConstraintPermutationTablesProgram F d).run item =
        schedule.stepRouteTables ∧
      (∀ table : (Fin item.scope.length → Domain d) → F,
        schedule.applyTable table =
          fun assignment => table
            (assignment ∘ item.occurrenceToFirst)) := by
  let schedule := Classical.choose
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)
  have hspec := Classical.choose_spec
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)
  refine ⟨schedule, ?_, hspec.1⟩
  rw [publicConstraintPermutationTablesProgram_run]
  change schedule.certifiedStepRouteRows.map
      CertifiedNumericRouteRow.toFinitePermutationTable =
        schedule.stepRouteTables
  exact schedule.certifiedStepRouteRows_tables

end SymPlGH.Bridge
