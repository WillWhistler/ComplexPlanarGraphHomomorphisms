module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroOutput

/-!
# Exact official value for a public zero-width repeated scope

The public zero-width route has no terminal permutation. Its closed
actual gadget and label bytes are the two costed outputs, and the
typed-schedule recovery theorem constructs their matching
official query and exact scalar equation.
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

private theorem castZeroSchedule_tables
    {source first second : ℕ}
    (h : first = second)
    (schedule : DiagonalIdentificationSchedule source first) :
    (h ▸ schedule).stepRouteTables =
      schedule.stepRouteTables := by
  cases h
  rfl

/-- The costed public zero-width output is a genuine labelled source.
Its official query satisfies the exact identified-sum equation, with
all shrinking-route scalar and free-circle factors visible. -/
theorem FixedActualCSPRoutingResources.exists_publicRepeatedZeroOfficialValue
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedZeroInput L) :
    let item := input.val.val.val.1
    let schedule : DiagonalIdentificationSchedule
        item.scope.length item.firstScope.length :=
      Classical.choose
        (exists_publicConstraintIdentificationSchedule
          (F := P.K) (d := d) item)
    let routed : DiagonalIdentificationSchedule
        item.scope.length 0 := input.property ▸ schedule
    ∃ labelled : LabelledActualClosedSource P,
      labelled.val =
        (R.publicRepeatedZeroOutputProgram P
          signatureEncoding).run input ∧
      routed.physicalStepScalar R *
          ∑ assignment : Fin 0 → Domain d,
            routed.applyTable input.val.seedTable assignment =
        (d : P.K) ^ labelled.val.1.val.shape.circles *
          holant P.palette
            ((labelledActualClosedOfficialQueryProgram P
              signatureEncoding).run labelled).val := by
  dsimp only
  let item := input.val.val.val.1
  let schedule : DiagonalIdentificationSchedule
      item.scope.length item.firstScope.length :=
    Classical.choose
      (exists_publicConstraintIdentificationSchedule
        (F := P.K) (d := d) item)
  let routed : DiagonalIdentificationSchedule
      item.scope.length 0 := input.property ▸ schedule
  obtain ⟨chosen, hcode, hlabels, hdiagonal, hbudget⟩ :=
    input.val.exists_chosenSeed R.seed signatureEncoding
  have hroute :
      (publicConstraintPermutationTablesProgram P.K d).run item =
        schedule.stepRouteTables :=
    public_constraint_canonical_route_tables P.K d item
  have hsource :
      (R.publicRepeatedZeroSeedRouteProgram P
        signatureEncoding).run input =
          ((chosen.actual.val.itemCount,
              chosen.actual.asAnyWidth),
            routed.stepRouteTables) := by
    rw [R.publicRepeatedZeroSeedRouteProgram_run,
      publicRepeatedSeedRouteProgram_run,
      hbudget, hcode, hroute]
    exact congrArg
      (fun tables : List FinitePermutationTable =>
        ((chosen.actual.val.itemCount,
            chosen.actual.asAnyWidth), tables))
      (castZeroSchedule_tables input.property schedule).symm
  have hlabelRun :
      (R.publicRepeatedZeroSeedLabelsProgram P).run input =
        chosen.labelWords := by
    rw [R.publicRepeatedZeroSeedLabelsProgram_run]
    exact hlabels
  have htableRun :
      (publicRepeatedZeroTablesProgram L).run input =
        routed.stepRouteTables := by
    rw [publicRepeatedZeroTablesProgram_run, hroute]
    exact (castZeroSchedule_tables input.property schedule).symm
  obtain ⟨labelled, hclosed, hbytes, hscalar⟩ :=
    R.exists_routedZeroOfficialValue P signatureEncoding
      routed input.val.seedTable chosen hdiagonal
      chosen.actual.val.itemCount le_rfl
  refine ⟨labelled, ?_, hscalar⟩
  apply Prod.ext
  · rw [R.publicRepeatedZeroOutputProgram_run, hsource]
    exact hclosed
  · rw [R.publicRepeatedZeroOutputProgram_run,
      hlabelRun, htableRun]
    exact hbytes

end SymPlGH.Bridge
