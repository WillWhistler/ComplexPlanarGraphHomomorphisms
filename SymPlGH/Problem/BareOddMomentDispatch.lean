module

public import SymPlGH.Problem.Odd.OddTwinMomentZero
public import SymPlGH.Problem.BlackFace.BlackFaceEvenPublicRecovery
public import SymPlGH.Problem.EvenDegreeMachine

/-!
# Costed dispatch at the actual source degrees

The public degree machine tests the same bipartite graph. An
odd-degree input needs no query when its original moments vanish.
An even input keeps its complete bit word and uses the supplied
ordered even-degree query with its original recovery.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation PlaneGraphInput)
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Record
open scoped Classical

/-- Plane inputs all of whose vertex degrees are even. -/
abbrev EvenBareInput := {input : PlaneInput // input.AllDegreesEven}
/-- The bit encoding of `EvenBareInput`. -/
abbrev evenBareInputBits : BitEncoding EvenBareInput :=
  BitEncoding.restrict publicInputBits PlaneInput.AllDegreesEven

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
    {T A : Type} {TB : BitEncoding T} {AB : BitEncoding A} {target : T → A}

abbrev V_bareOddMomentDispatch (E : ExactFieldPresentation) : BitEncoding E.K := valueBitEncoding E.toValueCodecPresentation
private abbrev oddBits := BitEncoding.restrict publicInputBits (fun x => ¬x.AllDegreesEven)
private abbrev Pair {A : Type} (B : BitEncoding A) := prodBitEncoding publicInputBits (listBitEncoding B)

variable (native : StructuredFiniteQuery evenBareInputBits TB (V_bareOddMomentDispatch F) AB
    (fun input : EvenBareInput => bareValue D.originalPresentation input.val) target)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
