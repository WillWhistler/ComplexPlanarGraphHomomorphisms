module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKEmpty
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKPlace
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKSimple
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKRotate

/-!
# One charge per reference for the program of a key row (Lemma 14.36)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram_run inProgram_run)
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run
  isNatProgram isNatProgram_run boundedFold boundedFold_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (CP : Cat.Programs) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (lensI : Program I (List ℕ) eI LNB)
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (gapP : Program I (List ℕ) eI LNB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (detSrcP : Program (I × ℕ) (Option (Bool × ℕ)) (prodBitEncoding eI NB) (optionBitEncoding (prodBitEncoding BB NB)))
  (cntP lcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB)
  (rotMapP : Program (I × ℕ) (Option (List Item × Bool × Bool × ℕ)) (prodBitEncoding eI NB)
    (optionBitEncoding (prodBitEncoding ItemsB (prodBitEncoding BB (prodBitEncoding BB NB)))))

set_option maxHeartbeats 1400000 in
theorem kLocalBill_step (tab : List KK) (y : KElem I) :
    kkCost ((keyNodeP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run (tab, y)) ≤
      kLocalBill Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP y +
        ((discUsedRefs y.1).map fun j => kkCost (tab.getD j ([], []))).sum := by
  rcases y with ⟨⟨_ | _, i, E⟩, x⟩
  · simp only [keyNodeP, nodeKKP_false, kkCost_nil, Nat.zero_le]
  have hsel (l : List KK) : ∀ n : ℕ, (isNatProgram (kTagP (I := I) (eI := eI)) n).run (l, ((true, (i, E)), x)) = decide (E.fields.1 = n) := by
    intro n; simp [kTagP, isNatProgram_run, enodeFieldsP_run]; exact decide_eq_decide.mpr Iff.rfl
  simp only [kLocalBill, kOffset, discUsedRefs, keyNodeP, nodeKKP, ifProgram_run, hsel]
  simp only [kMarkP, Program.comp_run, projectFirst_run, projectSecond_run, ite_true]
  rcases E with ⟨⟩ | ⟨p⟩ | ⟨a, b⟩ | ⟨p, a, n⟩ | ⟨a, k⟩ | ⟨a, n, p⟩ | ⟨m, a⟩ | ⟨c, a⟩ | ⟨⟩ | ⟨⟩ | ⟨t, w⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, k⟩ | ⟨⟩ | ⟨tR, tL, j, k⟩
  all_goals simp [ENode.fields, ENode.refs, constant_run]
  · rw [cupKKP_empty Cat CP recP tab]
    omega
  · have := juxtKKP_cost offP bodyP tab i x a b
    simp at this
    omega
  · have := placeKKP_cost Cat CP recP lensI offP gapP tracesP tab i x p a n
    simp at this
    omega
  · have := rotateKKP_cost Cat CP recP offP rotItemsP tab i x a k
    simp at this
    omega
  · have := closeKKP_cost offP tab i x a n p
    simp at this
    omega
  · have := applyKKP_cost offP tab i x m a
    simp at this
    omega
  · have := scalarKKP_cost offP tab i x c a
    simp at this
    omega
  · rw [detKKP_empty Cat CP recP lensI gapP detSrcP cntP lcP _ _ tab]
    omega
  · have := mtensorKKP_cost offP bodyP tab i x a b
    simp at this
    omega
  · have := mcompKKP_cost offP mcompP tab i x a b
    simp at this
    omega
  · have := bendKKP_cost offP tab i x a k
    simp at this
    omega
  · have := rotMapKKP_cost Cat CP recP offP rotMapP tab i x tR tL j k
    simp at this
    omega

end SymPlGH.Paper.Section14Composite
