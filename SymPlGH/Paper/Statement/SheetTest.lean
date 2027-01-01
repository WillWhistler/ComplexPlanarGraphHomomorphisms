module

public import SymPlGH.Assembly.OpenInputs
public import SymPlGH.Decision.Run.SupportRun
public import SymPlGH.Evaluation.Odd.Record.OddSheetSupply

/-!
# A test of finite raw type on sheet codes, and the codes of whole blocks

Section 40 and Theorem 45.2. The finite disjunction of Theorem 45.2 (`boundedTest`, with
the specification, lists and checks of the decision of the dichotomy) decides
finite raw type at every sheet code that describes a sheet
(`boundedTest_correct`; no admissibility of the code enters). The code of a
whole matrix as one ordinary block, and of the rectangular block of a
bipartite double between its first `l` colours and the others, is computed
from the matrix code (`blockCode`, the entries as fractions over the selected
embedding of Section 40).
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
open SymPlGH.Assembly.OuterJoin SymPlGH.Decision.Bounded SymPlGH.Decision.Run
  SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert SymPlGH.Algorithm.Language

/-- **Finite raw type is decidable at every described sheet** (Theorem 39.1):
one computable test on sheet codes decides finite raw type of every sheet that
a code describes. -/
theorem exists_sheetTest : ∃ test : SheetCode → Bool, Computable test ∧
    ∀ (c : SheetCode) (S : EdgeProblem), Denotes c S → S.IsSheet → (test c = true ↔ S.FRT) := by
  obtain ⟨xo, hxo, co⟩ := ordinaryOddCovered_of_completeB ordinaryRows_completeB
  obtain ⟨so, xso, hxso, h3, c3⟩ := sortedOddSpecified_of_completeB
    SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete.1
    SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete.2
  obtain ⟨xe, hxe, ce⟩ := SymPlGH.Decision.Even.Exist.sortedEvenCovered
  have hx := joinLists_computable hxo hxso hxe
  have h2 : BranchSoundB (seedSpec so) .ordinaryOdd :=
    branchSoundB_of (size := fun _ => 0) (hsize := Computable.const 0) rfl
      (ordOdd_branchSound_more (fun _ => ordinaryRows) rfl)
  have h3' : BranchSoundBP (seedSpec so) .sortedOdd := h3
  have h4 := evenSpecQ_soundBP (κ := 0) (seedSpec so) rfl
    SymPlGH.Decision.Even.Open.evenMovesAt_moreQ
  have c2 : Covered (seedSpec so) (joinLists so xo xso xe) .ordinaryOdd := co
  have c3' : Covered (seedSpec so) (joinLists so xo xso xe) .sortedOdd := c3
  have c4 : Covered (seedSpec so) (joinLists so xo xso xe) .sortedEven := ce
  exact ⟨boundedTest (resize (seedSpec so) _ hx) primaryCertFull primCands relCands,
    boundedTest_computable _ _ _ _ primaryCertFull_computable primCands_computable
      relCands_computable,
    boundedTest_correct (resize_soundB _ _ hx h2) (resize_soundBP _ _ hx h3')
      (resize_soundBP _ _ hx h4)
      (resize_completeB _ _ hx c2) (resize_completeB _ _ hx c3') (resize_completeB _ _ hx c4)
      primaryCertFull_soundC primaryCertFull_completeB (relB_relSound allEvenSortedReverse)
      relCands_complete⟩

/-! ### The code of a whole matrix as one block -/

open SymPlGH.Decision.Run.Prog SymPlGH.Decision.RealTest.Prog in
/-- The code of a block is computable from the embedding, the matrix code and
the block. -/
theorem blockCode_computable :
    Computable fun x : List Iso × Code × Block => blockCode x.1 x.2.1 x.2.2 := by
  have total : Prog.blockCodeP.isTotal = true := by
    simp [Prog.blockCodeP, entryNumP, clearDenP, linP, cpInt, natDiv, Prog.append, Prog.replicate,
      Prog.nil, Expr.isTotal, Expr.isTotal_rename, Expr.weaken1, Expr.call, Expr.v0, Expr.v1,
      Expr.v2, Expr.fst, Expr.snd, Expr.getD, Expr.length, Expr.range, Expr.cons, Expr.map,
      Expr.natAdd, Expr.natMul, Expr.intMul, Expr.intOfNat, Expr.prim₂, Expr.concat]
  exact (computable_closed Prog.blockCodeP total).of_eq fun x => Prog.eval_blockCodeP (x, ())

/-- The number of rows of a matrix code. -/
def codeRows (c : Code) : ℕ := c.2.2.length

theorem codeRows_matrixCode {q : ℕ} (P : Presentation q) : codeRows (matrixCode P) = q := by
  simp [codeRows, matrixCode]

/-- The whole matrix as one ordinary block. -/
def wholeBlock (c : Code) : Block := (true, List.range (codeRows c), List.range (codeRows c))

/-- The rectangular block between the first `l` colours and the others. -/
def splitBlock (l : ℕ) (c : Code) : Block :=
  (false, List.range l, (List.range (codeRows c - l)).map (l + ·))

theorem codeRows_computable : Computable codeRows :=
  Computable.list_length.comp (Computable.snd.comp Computable.snd)

theorem wholeBlock_computable : Computable wholeBlock := by
  have hr : Computable fun c : Code => List.range (codeRows c) :=
    Primrec.list_range.to_comp.comp codeRows_computable
  exact (Computable.const true).pair (hr.pair hr)

theorem splitBlock_computable : Computable fun x : ℕ × Code => splitBlock x.1 x.2 := by
  have hl : Computable fun x : ℕ × Code => List.range x.1 :=
    Primrec.list_range.to_comp.comp Computable.fst
  have hn' : Primrec fun x : ℕ × Code => codeRows x.2 - x.1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      Primrec.fst
  have hm : Computable fun x : ℕ × Code => (List.range (codeRows x.2 - x.1)).map (x.1 + ·) :=
    (Primrec.list_map (Primrec.list_range.comp hn')
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to_comp
  exact (Computable.const false).pair (hl.pair hm)

/-- The code of a whole matrix as one ordinary block. -/
noncomputable def wholeCode (c : Code) : SheetCode := blockCode (selectEmbedding c) c (wholeBlock c)

/-- The code of the rectangular block of a bipartite double with `l` rows. -/
noncomputable def splitCode (x : ℕ × Code) : SheetCode :=
  blockCode (selectEmbedding x.2) x.2 (splitBlock x.1 x.2)

theorem wholeCode_computable : Computable wholeCode :=
  blockCode_computable.comp (selectEmbedding_computable.pair
    (Computable.id.pair wholeBlock_computable))

theorem splitCode_computable : Computable splitCode :=
  blockCode_computable.comp ((selectEmbedding_computable.comp Computable.snd).pair
    (Computable.snd.pair splitBlock_computable))

end SymPlGH.Paper
