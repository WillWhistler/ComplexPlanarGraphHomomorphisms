module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKStep
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKFoldCost
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyMarked

/-!
# The key table fits a single polynomial cap (Lemma 14.36)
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

include CP in
/-- Uniform over all successful runs, all leg functions and every prefix of the fold. -/
theorem keyFits_exists :
    ∃ C e : ℕ, ∀ (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (x : I),
    let mk := keyMark (recP.run x)
    RunInv K (recP.run x) →
    ((recP.run x).below ((recP.run x).exprs.length + 1) (recP.run x).rootNode).Nodup →
    (lensI.run x = wordLens (Cat.plusProgram (recP.run x).program)) →
    (gapP.run x = Record.gapPlan Cat K (recP.run x)) →
    (Backward (recP.run x).program) →
    (∀ i s t c, cntP.run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c) →
    (∀ i s t c, lcP.run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c) →
    (∀ j, j < (recP.run x).exprs.length → mk j = true →
      KData Cat K leg recP offP bodyP tracesP rotItemsP mcompP detSrcP rotMapP j x ((recP.run x).exprs.getD j (.cup 0))) →
    ∀ k ≤ (recP.run x).exprs.length,
      (listBitEncoding kkB).size ((keyTab Cat K leg (recP.run x) mk).take k) ≤
        C * ((prodBitEncoding (listBitEncoding kkB) (listBitEncoding (kelemB eI))).size
          ([], (keyElems (recP.run x) mk).map fun y => (y, x)) + 1) ^ e := by
  obtain ⟨C, e, h⟩ := kkFold_fit (kelemB eI)
    (fun l a => (keyNodeP Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP).run (l, a))
    (fun a => discUsedRefs a.1) (kLocalBill Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP)
    (kLocalBill_bound Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP)
    (kLocalBill_step Cat CP recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP)
  refine ⟨C, e, ?_⟩
  intro K leg x mk hi hn hl hg hb hcnt hlc hdata k hk
  have hd : (((keyElems (recP.run x) mk).map fun y => (y, x)).flatMap
      fun a => discUsedRefs a.1).Nodup := by
    rw [List.flatMap_map]
    exact discMarkedRows_nodup hi hn
  have hs := h _ hd k
  have hf := foldl_keyStep Cat CP K leg recP lensI offP gapP bodyP tracesP rotItemsP mcompP detSrcP cntP lcP rotMapP
    x mk hl hg hb hcnt hlc (keyMark_child _ hi) hdata k hk
  simp only [keyTabStepP, appP_run, singleProgram_run, kTabP, projectFirst_run] at hf
  rw [← List.map_take, hf] at hs
  exact hs

end SymPlGH.Paper.Section14Composite
