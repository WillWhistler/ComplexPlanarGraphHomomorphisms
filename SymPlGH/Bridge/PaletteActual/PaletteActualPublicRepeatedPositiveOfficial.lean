module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveOutput

/-!
# Official value of a public repeated-scope physical route

The public source emits an actual closed gadget and its matching
palette-label bytes. The labelled source is constructed from the
chosen fixed seed and the typed identification schedule. The final
equation is the exact physical-route recovery theorem applied
to that constructed source.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

private theorem castRepeatedSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

private theorem castRepeatedSchedule_terminal
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).terminalPermutation =
      (h ▸ schedule.terminalPermutation :
        Equiv.Perm (Fin second)) := by
  cases h
  rfl

/-- The chosen canonical schedule matches the separately costed
public physical shrinking-table writer. -/
theorem public_constraint_canonical_route_tables
    (F : Type) [Field F] (d : ℕ)
    (item : RawConstraint) :
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      Classical.choose
        (exists_publicConstraintIdentificationSchedule
          (F := F) (d := d) item)
    (publicConstraintPermutationTablesProgram F d).run item =
      schedule.stepRouteTables := by
  dsimp only
  rw [publicConstraintPermutationTablesProgram_run]
  exact (Classical.choose
    (exists_publicConstraintIdentificationSchedule
      (F := F) (d := d) item)).certifiedStepRouteRows_tables

set_option maxHeartbeats 600000 in
/-- The public physical output is a genuine labelled fixed-palette
closed source and satisfies the exact identified-sum equation. The
factors record projective crossing and shrinking corrections, while
free circles retain their exact domain factor. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedPositiveOfficialValue
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedPositiveInput L) :
    let item := input.val.val.val.1
    let n := item.firstScope.length - 1
    let hwidth : item.firstScope.length = n + 1 :=
      (Nat.sub_add_cancel input.property).symm
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      Classical.choose
        (exists_publicConstraintIdentificationSchedule
          (F := P.K) (d := d) item)
    let routed : DiagonalIdentificationSchedule
        item.scope.length (n + 1) := hwidth ▸ schedule
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val =
        (R.publicRepeatedPositiveOutputProgram P
          signatureEncoding).run input ∧
      ((R.inverseCrossingScalar ^
        (adjacentWordOfTable n
          routed.terminalPermutation).length : P.Kˣ) : P.K) *
        routed.physicalStepScalar R *
          ∑ assignment : Fin (n + 1) → Domain d,
            routed.applyTable input.val.seedTable assignment =
        (d : P.K) ^ labelled.val.1.val.shape.circles *
          holant P.palette
            ((labelledActualClosedOfficialQueryProgram P
              signatureEncoding).run labelled).val := by
  dsimp only
  let item := input.val.val.val.1
  let n := item.firstScope.length - 1
  let hwidth : item.firstScope.length = n + 1 :=
    (Nat.sub_add_cancel input.property).symm
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    Classical.choose
      (exists_publicConstraintIdentificationSchedule
        (F := P.K) (d := d) item)
  let routed : DiagonalIdentificationSchedule
      item.scope.length (n + 1) := hwidth ▸ schedule
  obtain ⟨chosen, hcode, hlabels, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedPositiveSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedPositiveSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
            chosen.actual.asAnyWidth), tables))
      (castRepeatedSchedule_tables hwidth schedule).symm
  have hterminal :
      (publicRepeatedTerminalTableProgram L).run input =
        (⟨n, (routed.terminalPermutation :
          Fin (n + 1) → Fin (n + 1))⟩ :
          FinitePermutationTable) := by
    have h := input.terminalTable_eq_schedule
    dsimp only at h
    have hperm : routed.terminalPermutation =
        (hwidth ▸ schedule.terminalPermutation :
          Equiv.Perm (Fin (n + 1))) :=
      castRepeatedSchedule_terminal hwidth schedule
    rw [hperm]
    exact h
  have hlabelRun :
      (R.publicRepeatedPositiveSeedLabelsProgram P).run input =
        chosen.labelWords := by
    rw [R.publicRepeatedPositiveSeedLabelsProgram_run]
    exact hlabels
  have htableRun :
      (publicRepeatedPositiveTablesProgram L).run input =
        routed.stepRouteTables := by
    rw [publicRepeatedPositiveTablesProgram_run,
      hroute]
    exact (castRepeatedSchedule_tables hwidth schedule).symm
  obtain ⟨labelled, hclosed, hbytes, hscalar⟩ :=
    R.exists_routedFullOfficialValue P signatureEncoding
      n routed input.val.seedTable chosen hdiagonal
      chosen.actual.val.itemCount le_rfl
  refine ⟨labelled, ?_, hscalar⟩
  apply Prod.ext
  · rw [R.publicRepeatedPositiveOutputProgram_run,
      hsource, hterminal]
    exact hclosed
  · rw [R.publicRepeatedPositiveOutputProgram_run,
      hlabelRun, htableRun, hterminal]
    exact hbytes

end SymPlGH.Bridge
