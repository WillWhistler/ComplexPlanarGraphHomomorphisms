module

public import SymPlGH.Evaluation.Odd.Record.BlockIndexPrinted
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingParts
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsRead
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeDensity
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# The phase data with the block indices of the groups

Theorem 15.20 and Lemma 15.24.

The block of every vertex of the tree state and of every cap of the cap system of a shaped input is given by an index
function of the whole labelled input (`InputIdxFn`); for a family of verification components, the index functions of
the member of the top label (`selTreeIdx`, `selCapIdx`). The product pair of a shaped input has the blocks of these
indices at the positions of the vertices and caps (`pairOfIdx`); its blocks fit the pieces when the density
statements hold at every member (`blocksFitIdx_family`), and then it covers the word (`overlapValid_pairOfIdx`). It is
printed from the token word and the labels when the indices are (`VerShared.exists_pairProgramIdxAt`, over any table
of pieces: the word and the positions from the pair with one block everywhere, read by the piece table and constant
block tables, the indices from `IdxPrinted`; `exists_pairProgramIdx` at the table of the datum). The pair of the cap
tests has the vertices at
the indices and the caps keyed at their gaps (`pairOfIdxKeyed`): it covers the word when the keyed cap blocks fit
(`CapFitP`, `overlapValid_pairOfIdxKeyed`), and it is printed in the same way (`exists_pairProgramIdxKeyed`). A block
read with a nonzero density is a diagram block (`diagramBlock_of_readIdx`). The phase data of the verification data at
these indices (`PhaseRecipe.ofVerificationIdx`), the tree part of the entry calculation (`treeParts_ofVerificationIdx`)
and the realization condition from its remaining fields (`PhaseRecipe.realizes_ofVerificationIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SpinorList RawProductPair rawProductPairBits OverlapValid
  ActualCollection Block)
open RecordDatum Bend
open VerShared (TreeIndexFn CapIndexFn blocksIdx capBlocksIdx)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

/-! ## The density statements at the block indices -/

variable {V}

/-! ## The blocks read with a nonzero density -/

variable (V)

/-- **The blocks read with a nonzero density at the indices** (Section 15): a block of the tree
state of a shaped input whose compressed tree density is nonzero, or of its cap system whose compressed cap density is
nonzero, at the indices `Jt`, `Jc`. -/
def ReadBlockIdx (Jt : V.TreeIndexFn) (Jc : V.CapIndexFn) (k : Fin V.blockCount) : Prop :=
  ∃ x : ShapedInput R,
    (V.stateDensity (V.pieceWordOf x) (ocast R rfl (V.pieceWordOf_base x).symm (termOf R laws x.tree x.treeLabels)) ≠
        0 ∧ ∃ kp ∈ V.blocksIdx Jt (V.pieceWordOf x) x.tree x.treeLabels, kp.1 = k) ∨
    (V.costateDensity (V.pieceWordOf x) (ocast R (V.pieceWordOf_base x).symm rfl (termOf R laws x.caps x.capLabels)) ≠
        0 ∧ ∃ kp ∈ V.capBlocksIdx Jc (V.pieceWordOf x) x.caps x.capLabels, kp.1 = k)

variable {V}

variable (V)

/-! ## The product pair of a shaped input at block indices -/

end VerificationData

namespace VerShared

variable (V : VerShared R laws)

/-- **Block indices on the shaped inputs** (Lemma 15.24): the block of every vertex (or every cap) of a
shaped input, by its index. -/
abbrev InputIdxFn := ShapedInput R → ℕ → Fin V.blockCount

end VerShared

namespace VerificationData

variable (V : VerificationData R laws)

/-- **The product pair of a shaped input at block indices** (Lemma 15.24): its word of pieces, the blocks of
the vertices of its tree state at the indices `Jx` and the blocks of the caps of its cap system at the indices `Jcx`,
at their positions. -/
def pairOfIdx (Jx Jcx : V.InputIdxFn) (x : ShapedInput R) : RawProductPair V.pieceAlphabet V.blockCount :=
  (V.pieceWordOf x, (treeBlockListP R.slotAct (fun n _ => Jx x n) x.tree x.treeLabels,
    capBlockListTwP (fun n _ => Jcx x n) x.caps x.capLabels))

/-- **The blocks of every shaped input at the indices fit its word of pieces** (Section 15). -/
def BlocksFitIdx (Jx Jcx : V.InputIdxFn) : Prop :=
  ∀ x : ShapedInput R,
    (∀ kp ∈ (V.pairOfIdx Jx Jcx x).2.1, kp.2.map (fun q => (V.pieceWordOf x)[q]?) = (V.blockSites kp.1).map some) ∧
    ∀ kp ∈ (V.pairOfIdx Jx Jcx x).2.2, kp.2.map (fun q => (V.pieceWordOf x)[q]?) = (V.blockSites kp.1).map some

/-! ## The pair of the cap tests: the vertices at block indices, the caps keyed at their gaps -/

/-- **The keyed cap blocks fit their pieces** (Section 15): on every word of pieces, every block of every
cap system keyed with the tables `Kc`, `Ec` at the components chosen by `Gc` lies on the pieces of its positions. -/
def CapFitP (Kc : V.CapKeyTableP) (Ec : V.CapParityTable) (Gc : V.CapGapFn) : Prop :=
  ∀ (U : List (Fin V.pieces)) (c : Expr R.signature (U.map V.base) []), IsCapSystem c →
    ∀ ℓ : Expr.Labels R.Perms R.readerCount c,
      ∀ kp ∈ V.capBlocksP Kc Ec U c ℓ (Gc U c ℓ), kp.2.map (fun q => U[q]?) = (V.blockSites kp.1).map some

/-! ## The indices of a family of verification components -/

/-- **The indices of the vertices of a shaped input from a member chosen by its top label** (Section 15): the
index function of the member `sel g` read on the word of pieces, the tree state and the labels of a shaped input of
top label `g`. -/
def selTreeIdx (Fam : VerFamily V.toLetters) (Jt : ∀ i, (V.memberOf Fam i).TreeIndexFn) (sel : R.Perms → Fam.ι) :
    V.InputIdxFn := fun x =>
  Jt (sel (R.topLabel x.tree x.treeLabels)) (V.pieceWordOf x) x.tree x.treeLabels

/-- **The indices of the caps of a shaped input from a member chosen by its top label**. -/
def selCapIdx (Fam : VerFamily V.toLetters) (Jc : ∀ i, (V.memberOf Fam i).CapIndexFn) (sel : R.Perms → Fam.ι) :
    V.InputIdxFn := fun x =>
  Jc (sel (R.topLabel x.tree x.treeLabels)) (V.pieceWordOf x) x.caps x.capLabels

end VerificationData

/-! ## The program of the pair at block indices -/

/-- **The index of a natural among the first `m`**, `b₀` past them. -/
def blockOfNatProgram {m : ℕ} (b₀ : Fin m) : Program ℕ (Fin m) natBitEncoding (finBitEncoding m) :=
  (selectFramedListGetD (finBitEncoding m) b₀).comp
    ((Program.identity natBitEncoding).fanout
      (constant natBitEncoding (listBitEncoding (finBitEncoding m)) (List.finRange m)))

/-- The block program sends a number below `m` to that block. -/
theorem blockOfNatProgram_run {m : ℕ} (b₀ : Fin m) (i : ℕ) (hi : i < m) :
    (blockOfNatProgram b₀).run i = ⟨i, hi⟩ := by
  change (List.finRange m)[i]?.getD b₀ = ⟨i, hi⟩
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- The encoding of a block. -/
abbrev blockBits (m : ℕ) : BitEncoding (Block m) := prodBitEncoding (finBitEncoding m) (listBitEncoding natBitEncoding)

/-- **The blocks of a list with the indices of printed naturals**, in order. -/
def reindexBlocksProgram {m : ℕ} (b₀ : Fin m) :
    Program (List ℕ × List (Block m)) (List (Block m))
      (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (blockBits m)))
      (listBitEncoding (blockBits m)) :=
  (mapFramedList (((blockOfNatProgram b₀).comp (projectFirst natBitEncoding (blockBits m))).fanout
      ((projectSecond (finBitEncoding m) (listBitEncoding natBitEncoding)).comp
        (projectSecond natBitEncoding (blockBits m))))).comp
    (zipFramedListsWithDefault natBitEncoding (blockBits m) (b₀, []))

/-- The reindexing program replaces the blocks by those of the given indices. -/
theorem reindexBlocksProgram_run {m : ℕ} (b₀ : Fin m) (is : List ℕ) (bs : List (Block m))
    (hlen : is.length = bs.length) :
    (reindexBlocksProgram b₀).run (is, bs) =
      (is.zip bs).map fun p => ((blockOfNatProgram b₀).run p.1, p.2.2) := by
  change ((zipFramedListsWithDefault natBitEncoding (blockBits m) (b₀, [])).run (is, bs)).map _ = _
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hlen]
  rfl

/-- **The product pair at block indices from a printed product pair and printed indices**: the word and the positions
of the printed pair, the indices printed for the vertices and then the caps. -/
def pairIdxProgram {In : Type} {inBits : BitEncoding In} {S : SiteAlphabet} {m : ℕ} (b₀ : Fin m)
    (keyed : Program In (RawProductPair S m) inBits (rawProductPairBits S m))
    (idx : Program In (List ℕ) inBits (listBitEncoding natBitEncoding)) :
    Program In (RawProductPair S m) inBits (rawProductPairBits S m) :=
  let WB := listBitEncoding (finBitEncoding S.types)
  let BB := listBitEncoding (blockBits m)
  let NL := listBitEncoding natBitEncoding
  let word : Program In (List (Fin S.types)) inBits WB := (projectFirst WB (prodBitEncoding BB BB)).comp keyed
  let lists : Program In (List (Block m) × List (Block m)) inBits (prodBitEncoding BB BB) :=
    (projectSecond WB (prodBitEncoding BB BB)).comp keyed
  let A : Program In (List (Block m)) inBits BB := (projectFirst BB BB).comp lists
  let B : Program In (List (Block m)) inBits BB := (projectSecond BB BB).comp lists
  let split : Program In (List ℕ × List ℕ) inBits (prodBitEncoding NL NL) :=
    (splitAtFramedList natBitEncoding).comp (((lengthFramedList (blockBits m)).comp A).fanout idx)
  let It : Program In (List ℕ) inBits NL := (projectFirst NL NL).comp split
  let Ic : Program In (List ℕ) inBits NL := (projectSecond NL NL).comp split
  word.fanout (((reindexBlocksProgram b₀).comp (It.fanout A)).fanout ((reindexBlocksProgram b₀).comp (Ic.fanout B)))

/-- The pair-index program computes the indexed product pair. -/
theorem pairIdxProgram_run {In : Type} {inBits : BitEncoding In} {S : SiteAlphabet} {m : ℕ} (b₀ : Fin m)
    (keyed : Program In (RawProductPair S m) inBits (rawProductPairBits S m))
    (idx : Program In (List ℕ) inBits (listBitEncoding natBitEncoding)) (x : In) :
    (pairIdxProgram b₀ keyed idx).run x =
      ((keyed.run x).1,
        ((reindexBlocksProgram b₀).run (((idx.run x).take (keyed.run x).2.1.length), (keyed.run x).2.1),
          (reindexBlocksProgram b₀).run (((idx.run x).drop (keyed.run x).2.1.length), (keyed.run x).2.2))) :=
  rfl

namespace VerShared

variable (S : VerShared R laws) (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)

/-- **The word of pieces of a shaped input read by a table of pieces** (Lemma 15.17): the piece selected on each
letter by its reader slots. -/
abbrev pieceWordAt (x : ShapedInput R) : List (Fin S.pieces) :=
  treeSel R.slotAct (R.pieceOfTable pa) x.tree x.treeLabels

/-- **The product pair of a shaped input at block indices**, its word read by a table of pieces. -/
def pairOfIdxAt (Jx Jcx : S.InputIdxFn) (x : ShapedInput R) : RawProductPair S.pieceAlphabet S.blockCount :=
  (S.pieceWordAt pa x, (treeBlockListP R.slotAct (fun n _ => Jx x n) x.tree x.treeLabels,
    capBlockListTwP (fun n _ => Jcx x n) x.caps x.capLabels))

/-- **The word of pieces and the positions of the vertices and caps of a shaped input are printed** from the token word
and the labels (Lemma 15.24): the product pair of the input with the one block `b₀` at every vertex and cap,
read by the table of pieces and constant block tables, with no gap functions. -/
theorem exists_pairProgramConstAt {d : ℕ} (code : R.Perms ↪ Fin d) (b₀ : Fin S.blockCount) :
    ∃ program : Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (rawProductPairBits S.pieceAlphabet S.blockCount),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = (S.pieceWordAt pa x,
            (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels,
              capBlockListTw (fun _ => b₀) x.caps x.capLabels)) := by
  classical
  obtain ⟨X, M, tb, hout, hact, hin, hT⟩ := TreeFold.exists_xtables (S := R.signature) code R.slotAct
    (∑ b, R.readerCount b) fun g a i hi => VerificationData.slotAct_of_le g a i hi
  obtain ⟨Tw, M', tb', hinT, hmul, hone, hTw⟩ := TreeFold.exists_twtables (S := R.signature) code
  obtain ⟨pk, pv, hp⟩ := TreeFold.exists_pieceTable_record R pa
  obtain ⟨tk, tv, hbt⟩ := TreeFold.exists_blockTableX_words X.toFoldTables Tw code hout hmul hone
    (fun _ _ _ => b₀)
  obtain ⟨ck, cv, hbc⟩ := CapFold.exists_capBlockTable_words Tw code hinT (fun _ _ _ => b₀)
  refine ⟨(PairFin.finPairProgram S.pieces S.blockCount).comp
    ((TreeFold.overlapTokProgram X hT Tw hTw pk pv tk tv ck cv (code 1).val).comp (PairFin.tokensLabelsProgram d)),
    fun hr x z hdec => ?_⟩
  have hz : List.ofFn z = Expr.encode code hr x.expr x.labels := by
    simpa using Expr.eq_encode_of_decode code hr x.expr (List.ofFn z) x.labels [] hdec
  have h1 := TreeFold.overlapTokProgram_run X hT Tw hTw pk pv tk tv ck cv (code 1).val code hr hout hact hin hinT
    hmul hone (R.pieceOfTable pa) hp (fun _ => b₀) (fun _ => b₀) x.isTree x.isCaps x.labels (hbt _) (hbc _)
  rw [Program.comp_run, Program.comp_run, PairFin.tokensLabelsProgram_run, hz]
  change (PairFin.finPairProgram S.pieces S.blockCount).run ((TreeFold.overlapTokProgram X hT Tw hTw pk pv tk tv ck cv
    (code 1).val).run ((Expr.comp x.tree x.caps).tokens,
      (Expr.encode code hr (Expr.comp x.tree x.caps) x.labels).map Fin.val)) = _
  rw [h1]
  exact PairFin.finPairProgram_run _ _ _ _ _

/-- The piece word of a shaped input has the length of its word. -/
theorem pieceWordAt_length (x : ShapedInput R) : (S.pieceWordAt pa x).length = x.word.length := by
  simp [pieceWordAt, treeSel]

/-- **The blocks of every shaped input at the indices fit its word of pieces read by the table** (Section 15). -/
def BlocksFitIdxAt (Jx Jcx : S.InputIdxFn) : Prop :=
  ∀ x : ShapedInput R,
    (∀ kp ∈ (S.pairOfIdxAt pa Jx Jcx x).2.1,
      kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some) ∧
    ∀ kp ∈ (S.pairOfIdxAt pa Jx Jcx x).2.2,
      kp.2.map (fun q => (S.pieceWordAt pa x)[q]?) = (S.blockSites kp.1).map some

/-- **The two block lists of a shaped input at the indices cover its word of pieces read by the table** (Section 15). -/
theorem overlapValid_pairOfIdxAt {L' : ExactFieldPresentation} (coeff : Fin S.blockCount → List ℕ → L'.K)
    {Jx Jcx : S.InputIdxFn} (hfit : S.BlocksFitIdxAt pa Jx Jcx) (x : ShapedInput R) :
    OverlapValid (S.blockSpinors coeff) (S.pairOfIdxAt pa Jx Jcx x) := by
  have hlen := S.pieceWordAt_length pa x
  have eP : Overlap.positions (S.pairOfIdxAt pa Jx Jcx x).2.1 =
      Overlap.positions (treeBlockList R.slotAct (fun _ => (0 : Fin 1)) x.tree x.treeLabels) := by
    apply VerificationData.positions_eq_of_snd
    simp only [pairOfIdxAt, treeBlockListP, treeBlockList, VerificationData.mapIdx_map_snd, List.map_map]
    rfl
  have eQ : Overlap.positions (S.pairOfIdxAt pa Jx Jcx x).2.2 =
      Overlap.positions (capBlockListTw (fun _ => (0 : Fin 1)) x.caps x.capLabels) := by
    apply VerificationData.positions_eq_of_snd
    simp only [pairOfIdxAt, capBlockListTwP, capBlockListTw, VerificationData.mapIdx_map_snd, List.map_map]
    rfl
  have hP := treeBlockList_positions_flat R.slotAct (fun _ => (0 : Fin 1)) x.isTree x.treeLabels
  have hQ := capBlockListTw_positions (fun _ => (0 : Fin 1)) x.isCaps x.capLabels
  rw [← eP] at hP
  rw [← eQ] at hQ
  refine ⟨⟨⟨hP.nodup_iff.mpr List.nodup_range, ?_⟩, fun p => ?_⟩,
    ⟨⟨hQ.nodup_iff.mpr List.nodup_range, ?_⟩, fun p => ?_⟩⟩
  · exact (hfit x).1
  · exact hP.mem_iff.trans (List.mem_range.trans (iff_of_eq (congrArg (fun k => p < k) hlen.symm)))
  · exact (hfit x).2
  · exact hQ.mem_iff.trans (List.mem_range.trans (iff_of_eq (congrArg (fun k => p < k) hlen.symm)))

/-- **The block indices are printed on a domain** (Lemma 15.24): for every coding of the labels, one program
reads, from the token word and the codes of the labels of every shaped input of `D`, the block indices of its vertices
and then of its caps, in their order. -/
def IdxPrintedOn (D : ShapedInput R → Prop) (Jx Jcx : ShapedInput R → ℕ → Fin S.blockCount) : Prop :=
  ∀ {d : ℕ} (code : R.Perms ↪ Fin d),
    ∃ program : Program (List ExprToken × List (Fin d)) (List ℕ)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding natBitEncoding),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d), D x →
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = S.idxNat Jx Jcx x

/-- **The product pair at block indices is printed on a domain** (Lemma 15.24): one program for the shaped
inputs of `D` when the indices are printed on `D`; the word of pieces and the positions come from the pair with one
block everywhere. -/
theorem exists_pairProgramIdxAtOn {D : ShapedInput R → Prop} {Jx Jcx : S.InputIdxFn} (hip : S.IdxPrintedOn D Jx Jcx)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ program : Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (rawProductPairBits S.pieceAlphabet S.blockCount),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d), D x →
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) = S.pairOfIdxAt pa Jx Jcx x := by
  by_cases hb : 0 < S.blockCount
  swap
  · refine ⟨constant _ _ ([], ([], [])), fun _ x _ _ _ => ?_⟩
    exact absurd (Jx x 0).isLt (by omega)
  let b₀ : Fin S.blockCount := ⟨0, hb⟩
  obtain ⟨keyed, hkeyed⟩ := S.exists_pairProgramConstAt pa code b₀
  obtain ⟨idx, hidx⟩ := hip code
  refine ⟨pairIdxProgram b₀ keyed idx, fun hr x z hD hdec => ?_⟩
  rw [pairIdxProgram_run, hkeyed hr x z hdec, hidx hr x z hD hdec]
  have hPt : (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels).length =
      (treeVertices R.slotAct x.tree x.treeLabels).length := by
    simp [treeBlockList]
  have hPc : (capBlockListTw (fun _ => b₀) x.caps x.capLabels).length =
      (capVerticesTw x.caps x.capLabels (List.range x.word.length) (List.replicate x.word.length 1)).length := by
    simp [capBlockListTw]
  have htake : (S.idxNat Jx Jcx x).take (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels).length =
      (List.range (treeVertices R.slotAct x.tree x.treeLabels).length).map fun k => (Jx x k).val := by
    unfold idxNat
    rw [hPt]
    exact List.take_left' (by simp)
  have hdrop : (S.idxNat Jx Jcx x).drop (treeBlockList R.slotAct (fun _ => b₀) x.tree x.treeLabels).length =
      (List.range (capVerticesTw x.caps x.capLabels (List.range x.word.length)
        (List.replicate x.word.length 1)).length).map fun k => (Jcx x k).val := by
    unfold idxNat
    rw [hPt]
    exact List.drop_left' (by simp)
  simp only
  rw [htake, hdrop]
  rw [reindexBlocksProgram_run b₀ _ _ (by rw [List.length_map, List.length_range, hPt]),
    reindexBlocksProgram_run b₀ _ _ (by rw [List.length_map, List.length_range, hPc])]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change _ = treeBlockListP R.slotAct (fun n _ => Jx x n) x.tree x.treeLabels
    apply List.ext_getElem (by simp [hPt, treeBlockListP])
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, treeBlockListP, List.getElem_mapIdx]
    rw [blockOfNatProgram_run b₀ _ (Jx x n).isLt]
    simp [treeBlockList]
  · change _ = capBlockListTwP (fun n _ => Jcx x n) x.caps x.capLabels
    apply List.ext_getElem (by simp [hPc, capBlockListTwP])
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range, capBlockListTwP, List.getElem_mapIdx]
    rw [blockOfNatProgram_run b₀ _ (Jcx x n).isLt]
    simp [capBlockListTw]

end VerShared

namespace VerificationData
open VerShared (idxNat)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The two block lists of a shaped input at the indices cover its word of pieces** (Section 15). -/
theorem overlapValid_pairOfIdx {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K)
    {Jx Jcx : V.InputIdxFn} (hfit : V.BlocksFitIdx Jx Jcx) (x : ShapedInput R) :
    OverlapValid (V.blockSpinors coeff) (V.pairOfIdx Jx Jcx x) :=
  V.toShared.overlapValid_pairOfIdxAt V.pieceAt coeff hfit x

/-- The two block lists at the indices cover the word, for the block spinors in the live alphabet. -/
theorem overlapValid_pairOfIdx_live {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K)
    {Jx Jcx : V.InputIdxFn} (hfit : V.BlocksFitIdx Jx Jcx) (x : ShapedInput R) :
    OverlapValid (V.liveBlockSpinors coeff) (V.pairOfIdx Jx Jcx x) :=
  V.overlapValid_pairOfIdx coeff hfit x

end VerificationData

/-! ## The phase data at block indices -/

/-- **The phase data of a record from its verification data at block indices** (Theorem 15.20 and
Lemma 15.24): the sites
are the pieces with their spin dimensions at the member, zero on the dead pieces; the product pair is `pairOfIdx`, the
blocks fitting the pieces. -/
def PhaseRecipe.ofVerificationIdx (V : VerificationData R laws) (Jx Jcx : V.InputIdxFn) (hfit : V.BlocksFitIdx Jx Jcx)
    (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
    (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' V.liveAlphabet conj')
    (spinorsActual : collection.SpinorsActual (V.liveBlockSpinors coeff)) : PhaseRecipe R laws where
  L' := L'
  ι := ι
  conj' := conj'
  sites := V.liveAlphabet
  spinors := V.liveBlockSpinors coeff
  collection := collection
  spinorsActual := spinorsActual
  overlapInput := V.pairOfIdx Jx Jcx
  overlapValid := V.overlapValid_pairOfIdx_live coeff hfit
  siteLetter := V.base
  overlap_word x _ := V.pieceWordOf_base x

/-! ## The realization at the blocks read at its member, at block indices -/

section Read

variable (V : VerificationData R laws) (Jx Jcx : V.InputIdxFn) (hfit : V.BlocksFitIdx Jx Jcx)
  (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
  (coeff : Fin V.blockCount → List ℕ → L'.K) (collection : ActualCollection L' V.liveAlphabet conj')
  (spinorsActual : collection.SpinorsActual (V.liveBlockSpinors coeff))

end Read

end SymPlGH.Evaluation.Odd.Record
