module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection
public import SymPlGH.Complexity.Structured.FramedOptionCompact

/-!
# The word of pieces of a tree state as a program

See Section 15.

From the word and the coded vertices of a tree state, the piece at every position is read from a
finite table at the letter and the code of the last recorded reader slot (`selNat`): `0` when no slot
was recorded, `i + 1` for the slot `i` (`lastCode`). When the table reads the piece of every letter
and slot list in this way (`PieceTable`), this is the word of pieces `treeSel`
(`selNat_treeVertices`); `selProgram` computes it (`selProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- The reader slots recorded at a position among coded vertices. -/
def readerAtC (vs : List XCode) (q : ℕ) : List ℕ :=
  (((vs.flatMap fun x => x.1.2.2.filterMap id).find? fun y => y.1 = q).map Prod.snd).getD []

/-- The reader at `q` of coded vertices is the tree reader of the vertices. -/
theorem readerAtC_codeX {n : ℕ} {S : CouponSignature n} {G : Type} {d : ℕ} (code : G ↪ Fin d)
    (vs : List (TreeVertex S G)) (q : ℕ) : readerAtC (vs.map (codeX code)) q = treeReaderAt vs q := by
  unfold readerAtC treeReaderAt
  rw [List.flatMap_map]
  rfl

/-- The code of the last recorded slot: `0` when none, `i + 1` for the slot `i`. -/
def lastCode (rs : List ℕ) : ℕ := match rs.getLast? with
  | none => 0
  | some i => i + 1

/-- The piece at a letter and a slot code, from a finite table: the entry at the slot code, else the
entry at the code `0`, else `0`. -/
def pieceNat (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) (a j : ℕ) : ℕ :=
  if (a, j) ∈ keys then val (a, j) else if (a, 0) ∈ keys then val (a, 0) else 0

/-- **The pieces of a tree state from its word and its coded vertices.** -/
def selNat (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) (w : List ℕ) (vs : List XCode) : List ℕ :=
  (List.range w.length).map fun q => pieceNat keys val (w.getD q 0) (lastCode (readerAtC vs q))

/-- **A table of the pieces**: the piece of a letter and a slot list is read at the letter and the
code of the last slot. -/
def PieceTable {n p : ℕ} (pieceOf : Fin n → List ℕ → Fin p) (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) :
    Prop :=
  ∀ (a : Fin n) (rs : List ℕ), pieceNat keys val a.val (lastCode rs) = (pieceOf a rs).val

/-- **The table reads the word of pieces.** -/
theorem selNat_treeVertices {n p : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
    (code : G ↪ Fin d) (act : G → Fin n → ℕ → ℕ) (pieceOf : Fin n → List ℕ → Fin p)
    (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) (hp : PieceTable pieceOf keys val) {w : List (Fin n)}
    (t : Expr S [] w) (ℓ : Expr.Labels G readers t) :
    selNat keys val (w.map Fin.val) ((treeVertices act t ℓ).map (codeX code)) =
      (treeSel act pieceOf t ℓ).map Fin.val := by
  unfold selNat treeSel
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, readerAtC_codeX]
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map, hp]
    rfl

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "GB" => prodBitEncoding (optionBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding natBitEncoding))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))

/-- The present outputs of a coded vertex. -/
def presentOutputs : Program XCode (List (ℕ × List ℕ)) XB (listBitEncoding PB) :=
  (compactOptionFramedList PB (0, [])).comp ((projectSecond NL OL).comp
    ((projectSecond NB (prodBitEncoding NL OL)).comp (projectFirst VB GB)))

/-- Running `presentOutputs` lists the filled outputs. -/
@[simp] theorem presentOutputs_run (x : XCode) : presentOutputs.run x = x.1.2.2.filterMap id := by
  simp only [presentOutputs, Program.comp_run, projectSecond_run, projectFirst_run,
    compactOptionFramedList_run]

/-- `(y, q) ↦ [y.1 = q]`. -/
def atPos : Program ((ℕ × List ℕ) × ℕ) Bool (prodBitEncoding PB NB) boolBitEncoding :=
  equal.comp (((projectFirst NB NL).comp (projectFirst PB NB)).fanout (projectSecond PB NB))

/-- Running `atPos` tests whether an output is at `q`. -/
@[simp] theorem atPos_run (y : ℕ × List ℕ) (q : ℕ) : atPos.run (y, q) = decide (y.1 = q) := by
  simp [atPos, equal_run]

/-- **The reader slots at a position** among coded vertices. -/
def readerAtProgram : Program (ℕ × List XCode) (List ℕ) (prodBitEncoding NB XL) NL := by
  let I := prodBitEncoding NB XL
  let q : Program (ℕ × List XCode) ℕ I NB := projectFirst NB XL
  let vs : Program (ℕ × List XCode) (List XCode) I XL := projectSecond NB XL
  let outs := (flattenFramedList PB).comp ((mapFramedList presentOutputs).comp vs)
  let found := (mapFramedList (projectFirst PB NB)).comp ((filterFramedList atPos).comp
    ((attachRetainedToFramedList PB NB).comp (outs.fanout q)))
  exact (projectSecond NB NL).comp ((selectFramedListGetD PB (0, [])).comp ((constant I NB 0).fanout found))

/-- Running `readerAtProgram` computes the coded reader at `q`. -/
theorem readerAtProgram_run (q : ℕ) (vs : List XCode) : readerAtProgram.run (q, vs) = readerAtC vs q := by
  simp (config := { zetaDelta := true }) only [readerAtProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, mapFramedList_run, flattenFramedList_run,
    attachRetainedToFramedList_run, filterFramedList_run, constant_run, selectFramedListGetD_run]
  rw [show (List.map presentOutputs.run vs) = vs.map (fun x => x.1.2.2.filterMap id) from
    List.map_congr_left fun x _ => presentOutputs_run x]
  unfold readerAtC
  rw [List.flatMap_def]
  generalize (List.map (fun x => x.1.2.2.filterMap id) vs).flatten = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : y.1 = q
    · simp [h]
    · simpa [List.find?_cons, List.filter_cons, h] using ih

/-- **The code of the last slot** as a program. -/
def lastCodeProgram : Program (List ℕ) ℕ NL NB := by
  let len := lengthFramedList NB
  let last := (selectFramedListGetD NB 0).comp ((subtract.comp (len.fanout (constant NL NB 1))).fanout
    (Program.identity NL))
  exact (selectByBool NB).comp ((equal.comp (len.fanout (constant NL NB 0))).fanout
    ((constant NL NB 0).fanout (add.comp (last.fanout (constant NL NB 1)))))

/-- Running `lastCodeProgram` computes the last code. -/
theorem lastCodeProgram_run (rs : List ℕ) : lastCodeProgram.run rs = lastCode rs := by
  simp (config := { zetaDelta := true }) only [lastCodeProgram, Program.comp_run, Program.fanout_run,
    lengthFramedList_run, constant_run, subtract_run, Program.identity_run, selectFramedListGetD_run,
    add_run, equal_run, selectByBool_run]
  unfold lastCode
  rcases List.eq_nil_or_concat rs with rfl | ⟨l, b, rfl⟩
  · simp
  · simp

local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding

/-- **The piece at a letter and a slot code** as a program. -/
def pieceNatProgram (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) : Program (ℕ × ℕ) ℕ NN NB := by
  let mem := lessThan.comp (((firstIndexFramedList NN).comp ((Program.identity NN).fanout
    (constant NN (listBitEncoding NN) keys))).fanout (constant NN NB keys.length))
  let tab := fixedFiniteValueTableProgram NN NB keys val 0
  let zero := (projectFirst NB NB).fanout (constant NN NB 0)
  exact (selectByBool NB).comp (mem.fanout (tab.fanout (tab.comp zero)))

/-- Running `pieceNatProgram` computes the coded piece. -/
theorem pieceNatProgram_run (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) (a j : ℕ) :
    (pieceNatProgram keys val).run (a, j) = pieceNat keys val a j := by
  simp (config := { zetaDelta := true }) only [pieceNatProgram, Program.comp_run, Program.fanout_run,
    Program.identity_run, constant_run, firstIndexFramedList_run, lessThan_run, projectFirst_run,
    fixedFiniteValueTableProgram_run, lookup_table, selectByBool_run, pieceNat]
  by_cases h : (a, j) ∈ keys
  · simp [h, List.idxOf_lt_length_of_mem h]
  · simp [h]

local notation "SI" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) XL)

/-- The piece at one position. -/
def selEntry (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) :
    Program (ℕ × (List ℕ × List XCode)) ℕ SI NB := by
  let q : Program (ℕ × (List ℕ × List XCode)) ℕ SI NB := projectFirst NB _
  let w : Program (ℕ × (List ℕ × List XCode)) (List ℕ) SI NL := (projectFirst NL XL).comp (projectSecond NB _)
  let vs : Program (ℕ × (List ℕ × List XCode)) (List XCode) SI XL :=
    (projectSecond NL XL).comp (projectSecond NB _)
  let a := (selectFramedListGetD NB 0).comp (q.fanout w)
  let j := lastCodeProgram.comp (readerAtProgram.comp (q.fanout vs))
  exact (pieceNatProgram keys val).comp (a.fanout j)

/-- **The pieces of a tree state** as a program. -/
def selProgram (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) :
    Program (List ℕ × List XCode) (List ℕ) (prodBitEncoding NL XL) NL :=
  (mapFramedList (selEntry keys val)).comp ((attachRetainedToFramedList NB (prodBitEncoding NL XL)).comp
    ((((framedPrefixRange NB).comp ((lengthFramedList NB).fanout (Program.identity NL))).comp
      (projectFirst NL XL)).fanout (Program.identity _)))

/-- Running `selProgram` computes the coded selection. -/
theorem selProgram_run (keys : List (ℕ × ℕ)) (val : ℕ × ℕ → ℕ) (w : List ℕ) (vs : List XCode) :
    (selProgram keys val).run (w, vs) = selNat keys val w vs := by
  simp (config := { zetaDelta := true }) only [selProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, lengthFramedList_run, Program.identity_run, framedPrefixRange_run, min_self,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, selNat]
  refine List.map_congr_left fun q _ => ?_
  simp (config := { zetaDelta := true }) only [Function.comp_apply, selEntry, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, selectFramedListGetD_run, readerAtProgram_run,
    lastCodeProgram_run, pieceNatProgram_run, List.getD_eq_getElem?_getD]

end TreeFold

end SymPlGH.Evaluation.Odd.Record
