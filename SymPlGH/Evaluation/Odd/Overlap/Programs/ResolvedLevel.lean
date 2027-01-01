module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordFamily
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedRawProgram

/-!
# One level of the recursion of (Section 15)

See Section 15.

`overlapProgram_of_level`: the overlap program of the data from an overlap program for the compressed
spinors at the next level, the pins of the resolutions with equal traces (`PinHyp`), the records as
pin evaluations (`f(z) conj f(z₀)`), and a support witness of the records.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- **One level of the recursion.** -/
theorem overlapProgram_of_level (K : ResCorners.Corners C m r) (hres : ∀ t, IsResolution C t (m t) (r t))
    (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (hq : PinHyp (fun t d => (r t d).map K.ι) (C.map K.ι K.conjE K.hι K.hconjE))
    (hmember : ∀ (x : OverlapInstance (spinors.map K.ι)) (z₀ : Fin x.val.1.length → Fin (labelCount m)),
      (fun z => record K spinors c0 x z * K.conjE (record K spinors c0 x z₀)) ∈
        pinFunctions (C.map K.ι K.conjE K.hι K.hconjE) (fun t d => (r t d).map K.ι) x.val.1.length)
    (witness : Program (OverlapInstance (spinors.map K.ι)) (List Unit × List (List (Fin (labelCount m))))
      (overlapInstanceBits (spinors.map K.ι)) (physicalTypeSearchSourceEncoding (labelCount m)))
    (witness_sound : ∀ x, IsSupportWitness K.E (record K spinors c0 x) (witness.run x))
    (next : OverlapProgram (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE) :
    Nonempty (OverlapProgram spinors conj) :=
  overlapProgram_of_records' K spinors
    (overlapProgram_of_records K hres spinors c0 (recordFamily hq) (recordFamily_finite hq _)
      (fun x => member_of_mul_conj hq _ K.conjE (hmember x)) witness witness_sound
      (entryProgram K spinors c0 next) (entryProgram_run K spinors c0 next)
      (factorProgram K spinors) (factorProgram_run K spinors))

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
