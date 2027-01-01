module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedRecords
public import SymPlGH.Evaluation.Summation.Direct

/-!
# The overlap program of a resolution step

See Section 15.

`overlapProgram_of_records`: the five hypotheses of Theorem 12.10 for the records of a resolution
step (`Resolved.record`), in the direct form (`exists_program_of_directEntries`), give the overlap
program over the corner field; `overlapProgram_of_records'` reads it over the record field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- **The overlap program of a resolution step**, from the family of the records, a support
witness, a program for complete entries and a program for the factor. -/
theorem overlapProgram_of_records (K : ResCorners.Corners C m r)
    (hres : ∀ t, IsResolution C t (m t) (r t)) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (family : ClosedRecordFamily (K.E.toMatrixValuePresentation (labelCount m)))
    (finite : (projectiveRay (K.E.toMatrixValuePresentation (labelCount m)).K ''
      family.functions (labelCount m * labelCount m)).Finite)
    (member : ∀ x, record K spinors c0 x = 0 ∨
      record K spinors c0 x ∈ family.scaled.functions x.val.1.length)
    (witness : Program (OverlapInstance (spinors.map K.ι)) (List Unit × List (List (Fin (labelCount m))))
      (overlapInstanceBits (spinors.map K.ι)) (physicalTypeSearchSourceEncoding (labelCount m)))
    (witness_sound : ∀ x, IsSupportWitness K.E (record K spinors c0 x) (witness.run x))
    (entry : Program (RecordEntryQuery (OverlapInstance (spinors.map K.ι)) (labelCount m)) K.E.K
      (recordEntryQueryBits (overlapInstanceBits (spinors.map K.ι))) K.E.toValueCodecPresentation.bitEncoding)
    (entry_eq : ∀ x (z : Fin x.val.1.length → Fin (labelCount m)),
      entry.run (x, List.ofFn z) = record K spinors c0 x z)
    (factor : Program (OverlapInstance (spinors.map K.ι)) K.E.K (overlapInstanceBits (spinors.map K.ι))
      K.E.toValueCodecPresentation.bitEncoding)
    (factor_eq : ∀ x, factor.run x = scale K x.val.1) :
    Nonempty (OverlapProgram (spinors.map K.ι) K.conjE) := by
  obtain ⟨program, h⟩ := exists_program_of_directEntries K.E
    (value := fun x : OverlapInstance (spinors.map K.ι) => overlapValue (spinors.map K.ι) K.conjE x.val)
    (labelCount_pos m) (fun x => x.val.1.length) (record K spinors c0) (fun x => scale K x.val.1)
    (Program.identity _) (fun x => overlapValue_eq_sum_record K hres spinors c0 x) family finite member
    witness witness_sound entry entry_eq factor factor_eq
  exact ⟨⟨program, h⟩⟩

/-- The same program read over the record field. -/
theorem overlapProgram_of_records' (K : ResCorners.Corners C m r) (spinors : SpinorList L S)
    (h : Nonempty (OverlapProgram (spinors.map K.ι) K.conjE)) : Nonempty (OverlapProgram spinors conj) :=
  ⟨overlapProgramOfMap spinors conj K.ι K.conjE K.hι h.some⟩

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
