module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityFirstPhysicalSourceStep

/-!
# A complete equality scan on certified planar sources

The trace retains the physical raw incidence certificate at each step.
Its numeric projection is exactly the source-paid counted scanner.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- One physical first-occurrence deletion with its accumulated
distinct-endpoint count. -/
noncomputable def rightEqualityPhysicalCountStep
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ) :
    FixedLanguageRawPlanarIncidenceSource P L × ℕ :=
  let next := rightEqualityFirstPhysicalSourceStep P L data hplane state.1
  (next.1, state.2 + next.2.toNat)

/-- The counted physical step has the same numeric code and counter
as the paid numeric step. -/
theorem rightEqualityPhysicalCountStep_numeric
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ) :
    let result := rightEqualityPhysicalCountStep P L data hplane state
    (result.1.val.1, result.2) =
      rightEqualityCountStep data.label.val (state.1.val.1, state.2) := by
  have hnext := rightEqualityFirstPhysicalSourceStep_numeric
    P L data hplane state.1
  let next := rightEqualityFirstPhysicalSourceStep
    P L data hplane state.1
  have hnext' : (next.1.val.1, next.2) =
      rightEqualityFirstRawNumericStep data.label.val state.1.val.1 := hnext
  change ((next.1.val.1, state.2 + next.2.toNat) =
    ((rightEqualityFirstRawNumericStep data.label.val state.1.val.1).1,
      state.2 +
        (rightEqualityFirstRawNumericStep data.label.val state.1.val.1).2.toNat))
  exact congrArg (fun x : RawInstance × Bool =>
    (x.1, state.2 + x.2.toNat)) hnext'

/-- The complete physical trace; the marker list is only a clock.
The state itself carries all selected source rows and proof erasure. -/
noncomputable def rightEqualityPhysicalTrace
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ) :
    List Unit → FixedLanguageRawPlanarIncidenceSource P L × ℕ
  | [] => state
  | _ :: tail =>
      rightEqualityPhysicalTrace P L data hplane
        (rightEqualityPhysicalCountStep P L data hplane state) tail

/-- The physical source trace of no markers is the initial state. -/
@[simp] theorem rightEqualityPhysicalTrace_nil
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ) :
    rightEqualityPhysicalTrace P L data hplane state [] = state := rfl

/-- The physical trace of `marker :: tail` is the trace of `tail` from the state after one count
    step. -/
@[simp] theorem rightEqualityPhysicalTrace_cons
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ)
    (marker : Unit) (tail : List Unit) :
    rightEqualityPhysicalTrace P L data hplane state (marker :: tail) =
      rightEqualityPhysicalTrace P L data hplane
        (rightEqualityPhysicalCountStep P L data hplane state) tail := rfl

/-- Each certified physical trace projects to the same numeric
counted trace as the standard-TM2 fold, for every clock word. -/
theorem rightEqualityPhysicalTrace_numeric
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (state : FixedLanguageRawPlanarIncidenceSource P L × ℕ)
    (markers : List Unit) :
    let result := rightEqualityPhysicalTrace P L data hplane state markers
    (result.1.val.1, result.2) =
      rightEqualityCountTrace data.label.val
        (state.1.val.1, state.2) markers := by
  induction markers generalizing state with
  | nil => rfl
  | cons marker tail ih =>
      rw [rightEqualityPhysicalTrace_cons,
        rightEqualityCountTrace_cons]
      have hstep := rightEqualityPhysicalCountStep_numeric
        P L data hplane state
      rw [← hstep]
      exact ih (rightEqualityPhysicalCountStep P L data hplane state)

/-- Source-length scanning contains no literal temporary equality
row, and its numeric output is the paid output. -/
theorem rightEqualityPhysicalTrace_sourceComplete
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let final := rightEqualityPhysicalTrace P L data hplane (input, 0)
      (List.replicate input.val.1.constraints.length ())
    (final.1.val.1, final.2) =
        (rightEqualitySourceCountProgram L data).run input.val.1 ∧
      rightEqualityFirstRawIndex data.label.val final.1.val.1 =
        final.1.val.1.constraints.length := by
  have htrace := rightEqualityPhysicalTrace_numeric P L data hplane
    (input, 0) (List.replicate input.val.1.constraints.length ())
  rw [← rightEqualitySourceCountProgram_exact L data input.val.1
    input.property.wellFormed] at htrace
  constructor
  · exact htrace
  · have hcode :
        (rightEqualityPhysicalTrace P L data hplane (input, 0)
          (List.replicate input.val.1.constraints.length ())).1.val.1 =
          ((rightEqualitySourceCountProgram L data).run input.val.1).1 :=
      congrArg Prod.fst htrace
    rw [hcode]
    exact rightEqualitySourceCountProgram_complete L data
      input.val.1 input.property.wellFormed

end SymPlGH.Bridge
