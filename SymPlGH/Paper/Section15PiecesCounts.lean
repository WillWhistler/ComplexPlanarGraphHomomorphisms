module

public import SymPlGH.Paper.Section15GradesStabAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCutClose
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFineCutCard
public import SymPlGH.Evaluation.Odd.Selection.CentralBlocksPin
public import SymPlGH.Evaluation.Odd.Structure.CellPadPinCount
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockCountFine

/-!
# Lemma 15.17(b) at the cell: the grades on the summands and the first count

At the cut of a cell refined by the numbered centre, with the summands `p_a` of the grade-zero algebra (the block
units `centreCutBlocks`):

* `CentralBlocks.grades_permute`: an element of the grade `γ` carries each summand to one summand,
  `x p_a = p_(γ a) x`, and every grade permutes the summands;
* `RNatCell.firstCount`: **the first count** `Σ_a |tr A_a|² = d ct`, with `A_a` the matrix by which the label `a` of
  the centre, in an orthonormal basis of the centre, acts on the wire (through the head action of the centre), `d` the
  block dimension of the host and `ct = n |S| |T| / (d s_R s_L)`, where `n` is the number of the comparison code,
  `|S|`, `|T|` are the two supports and `s_R`, `s_L` the numbers of grades of the two sides;
* `RNatCell.pieces_b_grades`: **Lemma 15.17(b), the grades and the count**: the grades permute the summands, the
  grades fixing a summand form one group `Γ₀` (the grades with a loop there, the same for every summand), and
  `Σ_a |tr A_a|² = d ct` with `ct = |Γ₀| |S| |T| / (d |Γ|)`, `|Γ| = s_R s_L` (`RNatCell.card_grades_centreCut`).

Paper: Lemma 15.17(b); Section 15.12, Step 4 and Step 6 (the first count).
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
open scoped Kronecker

/-- **The grades permute the summands** of a matching cut: an element `x` of the grade `g` carries the summand `p_a`
to the summand `p_(g a)`, `x p_a = p_(g a) x`; the move of every grade is a permutation of the summands, the move of
`0` is the identity and the moves compose as the grades add. -/
theorem CentralBlocks.grades_permute {A : MatchingCutAlgebra} (Z : CentralBlocks A) :
    (∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ A.part g → ∀ a, x * Z.p a = Z.p (Z.move g a) * x) ∧
    (∀ g a, (A.split g).theta (Z.p a) = Z.p (Z.move g a)) ∧
    (∀ g, Function.Bijective (Z.move g)) ∧ (∀ a, Z.move 0 a = a) ∧
    (∀ g h a, Z.move g (Z.move h a) = Z.move (g + h) a) := by
  refine ⟨fun g x hx a => Z.mul_p hx a, Z.theta_eq, fun g => ?_, Z.move_zero, Z.move_add⟩
  have hl : Function.LeftInverse (Z.move (-g)) (Z.move g) := fun a => by
    rw [Z.move_add, neg_add_cancel, Z.move_zero]
  have hr : Function.RightInverse (Z.move (-g)) (Z.move g) := fun a => by
    rw [Z.move_add, add_neg_cancel, Z.move_zero]
  exact ⟨hl.injective, hr.surjective⟩

attribute [local instance] StrandComponent.positionGroup

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

/-- **The number of grades** of the cut of the cell refined by the numbered centre is `|Γ| = s_R s_L`, the product of
the numbers of grades of the two sides. -/
theorem card_grades_centreCut :
    Fintype.card ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
        ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
        (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G =
      cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false :=
  (FineCut.card_cutAlg_G Yc.jFineCut).trans (Yc.scales_fineCut _)

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "AH" => centreHeadAct (Dt := DtS) rfl (centreKappa Yc) (zWordCode Yc).eOf

set_option hygiene false in
local notation "KZ" => (openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)

/-- **The first count** (Lemma 15.17(b)): for the labels `a` of the centre, in an orthonormal basis of the centre,
and the matrices `A_a` by which they act on the wire on either fused letter,
`Σ_a |tr A_a|² = d · ct` with `ct = n |S| |T| / (d s_R s_L)`. -/
theorem firstCount (L : CrossLaws (DtS)) (j : Fin 2) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
        (Yc.hostDB : ℂ) * ((Yc.jCutLawInputsOf.n : ℂ) * ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * ((cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ)))) := by
  have h := Yc.cellsJ_endMoment_eig hper Hg Hz comp kc Dd L j (Yc.cellsJ_hbr_cut)
  rw [h, endScale, Yc.jFineCut_card_cHost_supports]
  push_cast
  ring

open Classical in
/-- **Lemma 15.17(b), the grades and the first count**, at the cut of the cell refined by the numbered centre: an
element of the grade `g` carries each summand to one summand and every grade permutes the summands; the grades fixing
a summand form a group `Γ₀ = Γ_a`, the same for every summand, which is the group of the grades with a loop at the
summand; the grading group has `|Γ| = s_R s_L` elements, `s_R`, `s_L` the numbers of grades of the two sides; and for
the labels of the centre, in an orthonormal basis, acting on the wire by `A_a`, `Σ_a |tr A_a|² = d · ct` with
`ct = |Γ₀| |S| |T| / (d |Γ|)`. -/
theorem pieces_b_grades (L : CrossLaws (DtS)) (a : Fin (ZB).r) :
    (∀ g (x : Matrix _ _ ℂ), x ∈ ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
        ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
        (FineCut.summandBalanced Yc.jFineCut)).cutAlg.part g → ∀ b, x * (ZB).p b = (ZB).p ((ZB).move g b) * x) ∧
    (∀ g, Function.Bijective ((ZB).move g)) ∧
    (∀ b, summandStabilizer (ZB) b = summandStabilizer (ZB) a) ∧
    (∀ b, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b = summandStabilizer (ZB) b) ∧
    Fintype.card ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
        ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
        (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G =
      cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false ∧
    ∀ j : Fin 2,
      ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
        (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
          (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
            ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
            ((Yc.hostDB : ℂ) * (Fintype.card ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
              ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
              (FineCut.summandBalanced Yc.jFineCut)).cutAlg.G : ℂ))) := by
  have hstab := centreCut_gradesWithLoop_eq_stabilizer Yc
  have hG := centreCut_gradesWithLoop_group Yc
  refine ⟨(CentralBlocks.grades_permute (ZB)).1, (CentralBlocks.grades_permute (ZB)).2.2.1, fun b => ?_, hstab,
    card_grades_centreCut Yc, fun j => ?_⟩
  · rw [← hstab b, ← hstab a]
    exact (hG b a).1
  · have hc : ((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) =
        (Yc.jCutLawInputsOf.n : ℂ) := by
      rw [(hG a a).2.1]
      congr 2
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hstab a]
      exact Iff.rfl
    rw [firstCount Yc hper Hg Hz comp kc Dd L j, hc, card_grades_centreCut Yc, Nat.cast_mul]

end RNatCell

end SymPlGH.Paper.Section15
