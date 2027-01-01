module

public import SymPlGH.Paper.Section15CellGrades
public import SymPlGH.Paper.Section15CentreRefinement

/-!
# Lemma 15.17(b) at the cut refined by the numbered centre

At a corner `K` of the numbered centre-refined reference of the fine cut of a cell, with a realization `B` of the words
of the fine strands under which the structure maps of the fine cut are realizable, and the summand columns balanced,
the cut `A = K.centreRefinedCut hB hbal` has the summand states as its copies of the centre.

* `CentreCutCopies K hB hbal`: **the facts of the copies at the refined cut** that the block units and the counts use:
  natural for both strands, in the vacuum and fixed by the loops, orthogonal idempotents with sum `1`, each numbered
  summand of the centre a line over the corner centre, and passed literally by the host in the passing slot
  (15.summandpass for `X = C`);
* `centreCutBlocks`: the block units of `A` (`refinedBlocks`), the closed arrows natural for both strands being
  scalars there (`Refinement.cut_closedScalar`);
* `centreCut_jCutLawInputs_n`: **the number of the comparison code of the cell is the number of grades with a loop at
  every summand**, `n = |Γ_a|`;
* `centreCut_gradesWithLoop_eq`: **the groups of the grades with a loop at the summands are one group**.

Paper: Lemma 15.17(b), Section 15.12, steps 15.p.4 and (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

section Corner

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (K : FineCut.CentreCorner c)
  {B : c.Bridge K.letters K.hk} (hB : c.Realizable B) (hbal : FineCut.SummandBalanced c)

/-- **The facts of the copies of the centre at the cut refined by the numbered centre** (Lemma 15.17(b),
step 15.p.4): the summand states are natural for both strands, lie in the vacuum, are fixed by the loops, are
orthogonal idempotents with sum `1`, each numbered summand of the centre is a line over the corner centre, and the host
passes each summand state literally in the passing slot (15.summandpass for `X = C`). -/
structure CentreCutCopies : Prop where
  hnat : ∀ i, NaturalStateC (K.centreRefinedCut hB hbal).Cr ((K.centreRefinedCut hB hbal).copy i)
  hvac : ∀ i, vacF (K.centreRefinedCut hB hbal).W *
      hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i) =
    hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)
  hloop : ∀ i, loopF (K.centreRefinedCut hB hbal).W *
      hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i) =
    hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)
  hvv : ∀ i j, frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) *
      frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy j)) =
    if i = j then frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
        (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i))
    else 0
  hv1 : ∑ i, frobeniusLeftAction (hostFlatMul (K.centreRefinedCut hB hbal).Ks.host)
      (hostStateVec (K.centreRefinedCut hB hbal).Ks.host ((K.centreRefinedCut hB hbal).copy i)) = 1
  hlines : CentreLinesC (K.centreRefinedCut hB hbal).W (K.centreRefinedCut hB hbal).copy
  hpass : ∀ i, (λ_ (K.centreRefinedCut hB hbal).Ks.hostObj).inv ≫
      ((K.centreRefinedCut hB hbal).copy i ▷ (K.centreRefinedCut hB hbal).Ks.hostObj) ≫
        (K.centreRefinedCut hB hbal).Cr.hostCable =
    (ρ_ (K.centreRefinedCut hB hbal).Ks.hostObj).inv ≫
      ((K.centreRefinedCut hB hbal).Ks.hostObj ◁ (K.centreRefinedCut hB hbal).copy i)

/-- The closed arrows natural for both strands are scalars at the cut refined by the numbered centre. -/
theorem centreCut_closedScalar : ClosedScalarC (K.centreRefinedCut hB hbal).Cr :=
  (K.refinement hB).cut_closedScalar _ _

variable {K hB hbal}

/-- **The block units of the cut refined by the numbered centre**: the nonzero summand states. -/
abbrev centreCutBlocks (E : CentreCutCopies K hB hbal) : CentralBlocks (K.centreRefinedCut hB hbal).cutAlg :=
  refinedBlocks (K.centreRefinedCut hB hbal) E.hnat E.hvac E.hloop E.hvv E.hv1 (centreCut_closedScalar K hB hbal)
    E.hlines

/-- The block units of the cut refined by the numbered centre are loops. -/
theorem centreCutBlocks_mem_loop (E : CentreCutCopies K hB hbal) (a : Fin (centreCutBlocks E).r) :
    (centreCutBlocks E).p a ∈ (K.centreRefinedCut hB hbal).loopAlg :=
  refinedBlocks_mem_loop (K.centreRefinedCut hB hbal) E.hnat E.hvac E.hloop E.hvv E.hv1
    (centreCut_closedScalar K hB hbal) E.hlines a

/-- The loops of the cut refined by the numbered centre are full. -/
theorem centreCut_fullLoops (E : CentreCutCopies K hB hbal) :
    FullLoops (centreCutBlocks E) (K.centreRefinedCut hB hbal).loopAlg :=
  (refinedBlocks_frameLoops (K.centreRefinedCut hB hbal) E.hnat E.hvac E.hloop E.hvv E.hv1
    (centreCut_closedScalar K hB hbal) E.hlines).full_loops (supportScale_pos (K.centreRefinedCut hB hbal).W)

end Corner

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  {K : FineCut.CentreCorner Yc.jFineCut} {B : Yc.jFineCut.Bridge K.letters K.hk} {hB : Yc.jFineCut.Realizable B}
  {hbal : FineCut.SummandBalanced Yc.jFineCut}

/-- **The number of the comparison code of the cell is the number of grades with a loop at every summand**
(Lemma 15.17(b)): at the cut refined by the numbered centre, `n = |{g : L_{ag} ≠ 0}|` for every block unit `p_a`. -/
theorem centreCut_jCutLawInputs_n (E : CentreCutCopies K hB hbal) (a : Fin (centreCutBlocks E).r) :
    (Yc.jCutLawInputsOf.n : ℂ) = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace (centreCutBlocks E) (K.centreRefinedCut hB hbal).loopAlg a g ≠ ⊥).card : ℂ) :=
  cell_jCutLawInputs_n Yc (K.refinement hB) _ E.hnat E.hvac E.hloop E.hvv E.hv1
    (centreCut_closedScalar K hB hbal) E.hlines E.hpass a

/-- **The groups of the grades with a loop at the summands are one group** (Lemma 15.17(b)): at the cut refined by
the numbered centre, `Γ_a = Γ_b` for all block units `p_a`, `p_b`. -/
theorem centreCut_gradesWithLoop_eq (E : CentreCutCopies K hB hbal) (a b : Fin (centreCutBlocks E).r) :
    gradesWithLoopFull (centreCutBlocks_mem_loop E) (centreCut_fullLoops E) a =
      gradesWithLoopFull (centreCutBlocks_mem_loop E) (centreCut_fullLoops E) b :=
  cell_gradesWithLoop_eq Yc (K.refinement hB) _ E.hnat E.hvac E.hloop E.hvv E.hv1
    (centreCut_closedScalar K hB hbal) E.hlines E.hpass a b

end RNatCell

end SymPlGH.Paper.Section15
