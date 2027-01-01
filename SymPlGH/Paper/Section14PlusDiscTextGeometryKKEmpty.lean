module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKBill

/-!
# The key-row programs of a cup and of a detached tree ignore the table (Lemma 14.36)

The key-row programs of a cup and of a detached tree give the same result on any table as on the empty one
(`cupKKP_empty`, `detKKP_empty`).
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

theorem cupKKP_empty (tab : List KK) (y : KElem I) :
    (cupKKP Cat CP recP).run (tab, y) = (cupKKP Cat CP recP).run ([], y) := by
  simp only [cupKKP, Program.fanout_run, singleProgram_run, constant_run, Program.comp_run, kXP,
    kArgP, kNodeEP, getDP_run, enodeFieldsP_run, projectFirst_run, projectSecond_run, natProgram_run, flatAddrP_run,
    programP_run]

theorem detKKP_empty (C e : ℕ) (tab : List KK) (y : KElem I) :
    (detKKP Cat CP recP lensI gapP detSrcP cntP lcP C e).run (tab, y) =
      (detKKP Cat CP recP lensI gapP detSrcP cntP lcP C e).run ([], y) := by
  simp only [detKKP, ifProgram_run, kDiscP, kPref_run, detKeysP, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, detInitP, singleProgram_run, kDetA, kDetD, kDetY, kXP, kIP, kNodeEP,
    kTreeP, enodeFieldsP_run, optionGetD_run, SymPlGH.Evaluation.Odd.Record.EvenProg.addP_run, natProgram_run,
    constant_run, detEntriesP, mapWithProgram_run, inProgram_run, List.map_const', detTicksP_length]

end SymPlGH.Paper.Section14Composite
