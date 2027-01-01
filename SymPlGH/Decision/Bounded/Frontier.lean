module

public import SymPlGH.Decision.Bounded.Test
public import SymPlGH.Decision.Run.SupportRun

/-!
# The decision frontier from the bounded test

Theorems 40.1 and 45.2: the block algorithm of Theorem 40.1 produces the sheet codes, and the finite
disjunction of Theorem 45.2 (`boundedTest`) decides finite raw type at each of them. This proves termination on
each of the finitely many sheets.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Bounded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Branch

/-- **The decision frontier** from the block algorithm, the gate on its outputs, and the bounded test
with soundness and bounded completeness of every branch (Lemma 45.3). -/
def decisionFrontierBounded (H : Frontier) (hFRT : ∀ S, H.FRT S ↔ S.FRT) (A : BlockAlgorithm)
    (gate : SheetCode → Bool) (gate_run : ∀ b c, A.run b = some c → gate c = true)
    (spec : Branch → BoundedSpec)
    (pc : SheetCode → PrimCert → Bool) (hpcC : Computable₂ pc)
    (primCands : SheetCode → List PrimCert) (hcands : Computable primCands)
    (relCands : SheetCode → List (SheetCode × NumC)) (hrel : Computable relCands)
    (h2 : BranchSoundB spec .ordinaryOdd) (h3 : BranchSoundBP spec .sortedOdd)
    (h4 : BranchSoundBP spec .sortedEven)
    (c2 : BranchCompleteB spec .ordinaryOdd) (c3 : BranchCompleteB spec .sortedOdd)
    (c4 : BranchCompleteB spec .sortedEven)
    (hps : PrimarySoundC pc) (hpc : PrimaryCompleteB pc primCands)
    (rs : RelSound relB) (rc : RelCompleteB relCands) : DecisionFrontier H :=
  decisionFrontierOf H hFRT A gate gate_run (boundedTest spec pc primCands relCands)
    (boundedTest_computable spec pc primCands relCands hpcC hcands hrel)
    (fun c S _ hd hS => boundedTest_correct h2 h3 h4 c2 c3 c4 hps hpc rs rc c S hd hS)

end SymPlGH.Decision.Bounded
