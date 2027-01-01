module

public import SymPlGH.Paper.Section15StepsLoops
public import SymPlGH.Paper.Section15GradesStabAt

/-!
# Lemma 15.65 ((5a) pairs of loops) at the cells

At the cut of a cell refined by the numbered centre:

* `pairsOfLoops_at_cells`: **all the groups `Γ_i` are one group `Γ₀`** (the grades with a nonzero loop at the
  summand `i`, which are the grades fixing `i`), its order is the number `n` of the comparison code, every count
  `|Γ_i ∩ Γ_j|` is `n`, and the product of pairs of loops has the Gram `g_L² n` on the part over every pair of summands
  `i`, `j`, with `g_L = 1/(|Γ| b)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Paper.Section15 SymPlGH.Assembly.Final
open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric

attribute [local instance] StrandComponent.positionGroup

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ACY" => (FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _)) (FineCut.summandBalanced Yc.jFineCut)

set_option hygiene false in
local notation "ZCY" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.65 ((5a) pairs of loops) at the cells**: the groups `Γ_i` of the grades with a nonzero loop at the
summand `i` are one group, which is the stabiliser of every summand; its order is the number `n` of the comparison code,
`|Γ_i ∩ Γ_j| = n` for all summands `i`, `j`; and the product of pairs of loops has the Gram `g_L² n` on the part over
`i` and `j`, `g_L = 1/(|Γ| b)`. -/
theorem pairsOfLoops_at_cells_core :
    (∀ a b, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b ∧
      gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) a = summandStabilizer (ZCY) a) ∧
    (∀ i j, (LoopSystem.pairCount (ZCY) (ACY).loopAlg i j : ℂ) = (Yc.jCutLawInputsOf.n : ℂ)) ∧
    ∀ (n : ℕ) (e : Fin n → Matrix ((ACY).cutAlg.ι × (ACY).cutAlg.ι) ((ACY).cutAlg.ι × (ACY).cutAlg.ι) ℂ),
      (∀ k l, ((e k)ᴴ * e l).trace = if k = l then 1 else 0) →
      Submodule.span ℂ (Set.range e) = pairRangeAll (ZCY) (ACY).loopAlg → ∀ (i j : Fin (ZCY).r)
      (z : Matrix ((ACY).cutAlg.ι × (ACY).cutAlg.ι) ((ACY).cutAlg.ι × (ACY).cutAlg.ι) ℂ),
      z ∈ pairRange (ZCY) (ACY).loopAlg i j →
      ∑ k, ∑ l, (((e k * e l)ᴴ * z).trace) • (e k * e l) =
        ((((Yc.jFineCut.vacuum.V.dB * (Fintype.card (Yc.jFineCut.strands.KR.ι × Yc.jFineCut.strands.KL.ι) : ℝ))⁻¹
          : ℝ) : ℂ) ^ 2 * (Yc.jCutLawInputsOf.n : ℂ)) • z := by
  have hcount : ∀ i j, (LoopSystem.pairCount (ZCY) (ACY).loopAlg i j : ℂ) = (Yc.jCutLawInputsOf.n : ℂ) := by
    intro i j
    obtain ⟨hij, hn, -⟩ := RNatCell.centreCut_gradesWithLoop_group Yc i j
    rw [hn]
    refine (congrArg (fun m : ℕ => (m : ℂ)) (pairCount_eq_inter _ _ i j)).trans ?_
    congr 2
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hg
    have : g ∈ gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) i := hg
    rw [hij] at this
    exact this
  refine ⟨fun a b => ⟨(RNatCell.centreCut_gradesWithLoop_group Yc a b).1,
    (RNatCell.centreCut_gradesWithLoop_group Yc a b).2.2⟩, hcount, fun n e he hspan i j z hz => ?_⟩
  rw [pairsOfLoops_gram Yc.jFineCut n e he hspan i j z hz, hcount]

end SymPlGH.Paper.Section15Steps
