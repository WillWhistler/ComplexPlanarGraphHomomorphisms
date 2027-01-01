module

public import SymPlGH.Paper.Section15CentreBlockUnits
public import SymPlGH.Paper.Section15CentreCopyUnitsNorm

/-!
# Lemma 15.17(b) at the cell: the grades with a loop are the stabiliser

At the cut of the cell refined by the numbered centre, with the block units `k⁻¹ c_i` of the vacuum
(`copyBlockUnits`, with the centre decomposition `RNatCell.centreCut_centre` and the norms
`RNatCell.centreCut_norm`), the end cut is the diagonal cut over the summands, so every grade fixing a summand has a loop
there:

* `RNatCell.centreCut_gradesWithLoop_eq_stabilizer`: `Γ_a` is the stabiliser of the summand `a`;
* `RNatCell.centreCut_gradesWithLoop_group`: **Lemma 15.17(b)**: the groups `Γ_a` are one group, of
  order the number `n` of the
  comparison code, and `Γ_a` is the set of the grades fixing `a`.

Paper: Lemma 15.17(b), Section 15.12, Step 4 and (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- **The grades with a loop at a summand are the grades fixing it** at the refined cut of the cell. -/
theorem centreCut_gradesWithLoop_eq_stabilizer
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      summandStabilizer (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)) a :=
  summandBlocks_gradesWithLoop_eq_stabilizer (centreCut Yc).hostLaws (centreCut Yc).hostStd
    (FineCut.centreCutCopiesAt Yc.jFineCut).hnat (FineCut.centreCutCopiesAt Yc.jFineCut).hvac
    (FineCut.centreCutCopiesAt Yc.jFineCut).hloop (FineCut.centreCutCopiesAt Yc.jFineCut).hvv
    (FineCut.centreCutCopiesAt Yc.jFineCut).hv1 (centreCut_closedScalar _ _ _)
    (FineCut.centreCutCopiesAt Yc.jFineCut).hlines (FineCut.centreCutCopiesAt Yc.jFineCut).hpass
    (centreCut_norm Yc) (centreCut_centre Yc)
    (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
    (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a

/-- **Lemma 15.17(b)**: at the cut of the cell refined by the numbered centre, the grades with a loop at a summand
form a group `Γ_a`, the same for every summand, the number of the comparison code is its order, `n = |Γ_a|`, and
`Γ_a` is the set of the grades fixing the summand. -/
theorem centreCut_gradesWithLoop_group (a b : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b ∧
    (Yc.jCutLawInputsOf.n : ℂ) = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut))
        ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
          ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
          (FineCut.summandBalanced Yc.jFineCut)).loopAlg a g ≠ ⊥).card : ℂ) ∧
    gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      summandStabilizer (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)) a :=
  ⟨centreCut_gradesWithLoop_eq Yc (FineCut.centreCutCopiesAt Yc.jFineCut) a b,
    centreCut_jCutLawInputs_n Yc (FineCut.centreCutCopiesAt Yc.jFineCut) a,
    centreCut_gradesWithLoop_eq_stabilizer Yc a⟩

end RNatCell

end SymPlGH.Paper.Section15
