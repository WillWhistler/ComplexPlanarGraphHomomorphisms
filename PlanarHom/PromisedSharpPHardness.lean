/-
Adapted from `planar-homomorphisms-lean/PlanarHom/PromisedSharpPHardness.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.SingleTapeSharpPBridge
public import PlanarHom.OracleReductionComposition
public import PlanarHom.PromiseReductionTransport
public import PlanarHom.PromisedFPReductionClosure
public import PlanarHom.PromisedSharpP

/-!
# Promised counting hardness with actual oracle machines

The source is the established independent nondeterministic accepting-path #P
class. A single concrete reduction per source counting function must succeed
against every oracle extension and make only promised queries.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.Complexity

/-- Equivalent conventional single-tape accepting-path source formulation. -/
def PromisedSingleTapeSharpPHard (P : PromiseProblem) : Prop :=
  ∀ f : Bits → ℕ, SingleTapeNondeterministic.SingleTapeSharpP f →
    Nonempty (PromisePolyTimeTuringReduction (countingProblem f) P)

theorem promisedSharpPHard_iff_certificate (P : PromiseProblem) :
    PromisedSharpPHard P ↔ PromisedCertificateSharpPHard P := by
  constructor
  · exact fun h f hf => h f hf.sharpP
  · exact fun h f hf => h f hf.certificateSharpP

theorem promisedSharpPHard_iff_singleTape (P : PromiseProblem) :
    PromisedSharpPHard P ↔ PromisedSingleTapeSharpPHard P := by
  constructor
  · exact fun h f hf => h f hf.sharpP
  · exact fun h f hf => h f hf.singleTapeSharpP

/-- Hardness propagates through the existing real oracle-subroutine compiler.
The composed witnesses retain every query promise and charge all answer bits. -/
theorem PromisedSharpPHard.trans {P Q : PromiseProblem} (h : PromisedSharpPHard P)
    (r : PromisePolyTimeTuringReduction P Q) : PromisedSharpPHard Q := by
  intro f hf
  obtain ⟨s⟩ := h f hf
  exact ⟨s.trans r⟩

/-- If a promised-hard problem has an actual promised polynomial-time solver,
every #P count has an actual solver on its original total raw input words. -/
theorem PromisedSharpPHard.counting_inFP {P : PromiseProblem} (h : PromisedSharpPHard P)
    (hP : P.InFP) (f : Bits → ℕ) (hf : SharpP f) : (countingProblem f).InFP := by
  obtain ⟨r⟩ := h f hf
  exact r.inFP hP

end PlanarHom.Complexity
