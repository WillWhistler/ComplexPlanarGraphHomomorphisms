module

public import SymPlGH.Paper.Section15Theorem1520PrinterPrograms
public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralInput

@[expose] public section

/-!
# The printer of Theorem 15.20 for general trees: the input read at a slot permutation

See Section 15 (Theorem 15.20, Step 7).

The printer input of a tree map (`printInput`) lists, for every slot permutation `g` in the order of `permList`, three
tokens: whether the term at the labels moved by `g⁻¹` survives rule 1, the physical tree in preorder and the reader
slots; then the letters of the word and the clusters; and the scalars, one for every slot permutation. At the index of
`g` a fixed program reads the clusters and the context of the printer (`printParseProgram`): the word of pieces
selected at every position by its letter and its reader slot (`VerShared.readAllPieces`), the physical tree of the
distributed tree in preorder, whether there is one, and the scalar (`printParseProgram_run`). Composed with the printer
of the context (`printerProgram`), it prints the word of pieces, the nonempty clusters with the indices read from the
gated traces, the zero test of the trace of the cut density and that trace times a fixed scalar, at the moved term
of the tree map (`printerProgram_run`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet)
open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

/-! ## Lists of blocks of three tokens -/

/-- The entry `3 i + j` of a list of blocks of three is the entry `j` of the block of the entry `i`. -/
theorem getElem?_flatMap_three {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length = 3) :
    ∀ (l : List α) (i j : ℕ), j < 3 → (l.flatMap f)[3 * i + j]? = (l[i]?).bind fun x => (f x)[j]?
  | [], i, j, _ => by simp
  | x :: l, 0, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
    simp
  | x :: l, i + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; omega), hf]
    have h : 3 * (i + 1) + j - 3 = 3 * i + j := by omega
    rw [h, getElem?_flatMap_three f hf l i j hj]
    simp

/-- A list of blocks of three has three times as many entries. -/
theorem length_flatMap_three {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length = 3) :
    ∀ l : List α, (l.flatMap f).length = 3 * l.length
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_three f hf l, List.length_cons]
    ring

/-- The cluster tokens of a token word, read by `clustersProgram`. -/
theorem clustersProgram_run_tokens (toks : List ExprToken) :
    PrintedTree.clustersProgram.run toks = (toks.filter fun tk => decide (tk.1 = 16)).map Prod.snd := by
  unfold PrintedTree.clustersProgram
  erw [Program.comp_run, filterFramedList_run, mapFramedList_run]
  congr 1

/-! ## The programs of the input -/

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

variable {L : ExactFieldPresentation}

/-- The encoding of the printer input. -/
abbrev printInputBits (L : ExactFieldPresentation) : BitEncoding (List ExprToken × List L.K) :=
  prodBitEncoding tokensBits (listBitEncoding (fieldBits L))

/-- **The payload of the token at a fixed index** of the printer input (empty past the end). -/
def tokenPayloadProgram (k : ℕ) : Program (List ExprToken × List L.K) (List ℕ) (printInputBits L) NL :=
  (projectSecond NB NL).comp ((selectFramedListGetD TB (0, [])).comp
    ((constant _ NB k).fanout (projectFirst tokensBits (listBitEncoding (fieldBits L)))))

theorem tokenPayloadProgram_run (k : ℕ) (x : List ExprToken × List L.K) :
    (tokenPayloadProgram (L := L) k).run x = (x.1[k]?.getD (0, [])).2 := rfl

/-- A symbol of `Fin n` read back from its number. -/
theorem toFinVal_val {n : ℕ} (hn : 0 < n) (x : Fin n) : TreePrint.toFinVal n hn x.val = x := by
  unfold TreePrint.toFinVal
  rw [dite_eq_left_of_eq_true (eq_true x.isLt)]

variable {R : RecordDatum L} (W : R.WireLetters) (laws : R.Laws) (hW : W.Laws) {N : ℕ}
  {word : List (Fin R.letters)}

set_option hygiene false in
local notation "RW" => (R.adjoinWire W)

set_option hygiene false in
local notation "lawsW" => (adjoinWire_laws laws hW)

variable (R) in
/-- A bound of the codes of the reader slots: one more than every number of readers. -/
def slotBound : ℕ := (Finset.univ : Finset (Fin (RW).letters)).sup (RW).readerCount + 1

/-- Every number of readers is below the bound of the slot codes. -/
theorem readerCount_lt_slotBound (a : Fin (RW).letters) : (RW).readerCount a < slotBound R W :=
  Nat.lt_succ_of_le (Finset.le_sup (f := (RW).readerCount) (Finset.mem_univ a))

/-- **The reader slot of a code**: `0` for no slot, `i + 1` for the slot `i` when there is one. -/
def slotOfCode (a : Fin (RW).letters) (k : ℕ) : Option (Fin ((RW).readerCount a)) :=
  if k = 0 then none else if h : k - 1 < (RW).readerCount a then some ⟨k - 1, h⟩ else none

/-- **The piece at a position** from the codes of its letter and of its reader slot, as a program. -/
def pieceCodeProgram {S : VerShared RW lawsW}
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces) :
    Program (ℕ × ℕ) (Fin S.pieces) (prodBitEncoding NB NB) (finBitEncoding S.pieces) :=
  (ofFiniteDomain (prodBitEncoding (finBitEncoding (RW).letters) (finBitEncoding (slotBound R W)))
      (finBitEncoding S.pieces) fun y => sel y.1 (slotOfCode W y.1 y.2.val)).comp
    (((TreePrint.toFinProgram (RW).letters (by show 0 < R.letters + 2; omega)).comp (projectFirst NB NB)).fanout
      ((TreePrint.toFinProgram (slotBound R W) (Nat.succ_pos _)).comp (projectSecond NB NB)))

theorem pieceCodeProgram_run {S : VerShared RW lawsW}
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces) (x : ℕ × ℕ) :
    (pieceCodeProgram W laws hW sel).run x =
      sel (TreePrint.toFinVal (RW).letters (by show 0 < R.letters + 2; omega) x.1)
        (slotOfCode W _ (TreePrint.toFinVal (slotBound R W) (Nat.succ_pos _) x.2).val) := rfl

/-- The slot of the code of a reader slot is the reader slot when it is one of the letter. -/
theorem slotOfCode_code (a : Fin (RW).letters) (o : Option ℕ) :
    slotOfCode W a (TreePrint.toFinVal (slotBound R W) (Nat.succ_pos _)
        (match o with | some i => i + 1 | none => 0)).val =
      o.bind fun i => if h : i < (RW).readerCount a then some ⟨i, h⟩ else none := by
  have hlt := readerCount_lt_slotBound W a
  cases o with
  | none =>
    have h0 : 0 < slotBound R W := Nat.succ_pos _
    simp [slotOfCode, TreePrint.toFinVal, h0]
  | some i =>
    simp only [Option.bind_some]
    unfold TreePrint.toFinVal
    by_cases hi : i + 1 < slotBound R W
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      simp [slotOfCode]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hn : ¬ i < (RW).readerCount a := by omega
      simp [slotOfCode, hn]

/-- **The clusters and the context of the printer at the slot permutation of index `i`**, read from the printer
input: the cluster tokens; the word of pieces from the letters and the reader slots of block `i`; the physical tree in
preorder; whether the term survives rule 1; the scalar of index `i`. -/
def printParseProgram (pd : PrintDict R W) {S : VerShared RW lawsW}
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces) (i : ℕ) :
    Program (List ExprToken × List L.K)
      (List (List ℕ) × (List (Fin S.pieces) × (List (Fin ((RW).xphysAlphabetId lawsW pd.D pd.codes).nodes) ×
        (Bool × L.K))))
      (printInputBits L) (prodBitEncoding (listBitEncoding NL) (xctxBits S ((RW).xphysAlphabetId lawsW pd.D pd.codes).nodes)) :=
  let I := printInputBits L
  let clP : Program _ (List (List ℕ)) I (listBitEncoding NL) :=
    PrintedTree.clustersProgram.comp (projectFirst tokensBits (listBitEncoding (fieldBits L)))
  let smP : Program _ Bool I boolBitEncoding :=
    (equalFramedLists NB).comp ((tokenPayloadProgram (3 * i)).fanout (constant I NL [1]))
  let preP := (mapFramedList (TreePrint.toFinProgram ((RW).xphysAlphabetId lawsW pd.D pd.codes).nodes
    ((RW).xphysCodes_nodes_pos pd.pc pd.dc pd.hpc pd.hdc))).comp (tokenPayloadProgram (3 * i + 1))
  let UP := (mapFramedList (pieceCodeProgram W laws hW sel)).comp ((zipFramedListsWithDefault NB NB 0).comp
    ((tokenPayloadProgram (3 * (permList W).length)).fanout (tokenPayloadProgram (3 * i + 2))))
  let cP : Program _ L.K I (fieldBits L) := (selectFramedListGetD (fieldBits L) 0).comp
    ((constant I NB i).fanout (projectSecond tokensBits (listBitEncoding (fieldBits L))))
  clP.fanout (UP.fanout (preP.fanout (smP.fanout cP)))

/-- **The printer input read at the slot permutation `g`** (Theorem 15.20, Step 7): the clusters of the tree map, and
the context of its tree at the labels moved by `g⁻¹` on the word of pieces selected by its letters and reader slots. -/
theorem printParseProgram_run (pd : PrintDict R W) {S : VerShared RW lawsW}
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces) (u : PrintedTreeMap R N word)
    (g : (RW).Perms) :
    (printParseProgram W laws hW pd sel ((permList W).idxOf g)).run (printInput W laws hW pd u) =
      (u.tree.clusters, xctxOf lawsW (pd.enc laws hW) pd.codes
        (S.readAllPieces sel (u.tree.wembTree W).toExpr
          (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
        (printTree W u) (printLabels W u g)) := by
  classical
  set i := (permList W).idxOf g with hi_def
  have hi : i < (permList W).length := List.idxOf_lt_length_of_mem (mem_permList W g)
  have hgi : (permList W)[i]? = some g := by
    rw [List.getElem?_eq_getElem hi, List.getElem_idxOf]
  set blk : (RW).Perms → List ExprToken := fun g =>
    [(40, [if (printDTree W laws hW pd u g).isSome then 1 else 0]), (41, printPre W laws hW pd u g),
      (42, printSlots W u g)] with hblk
  have hb3 : ∀ g, (blk g).length = 3 := fun _ => rfl
  set lets : List ℕ := word.map fun a => (wemb a : Fin (R.letters + 2)).val with hlets
  have hin : printInput W laws hW pd u =
      ((permList W).flatMap blk ++ [(43, lets)] ++ u.tree.clusters.map (fun c => (16, c)),
        (permList W).map fun g => xscalar (pd.enc laws hW) (printTree W u) (printLabels W u g)) := rfl
  have hA := length_flatMap_three blk hb3 (permList W)
  have htok : ∀ j, j < 3 → ((permList W).flatMap blk ++ [(43, lets)] ++ u.tree.clusters.map (fun c => (16, c)))[3 * i + j]? =
      (blk g)[j]? := by
    intro j hj
    rw [List.getElem?_append_left (by rw [List.length_append, hA]; simp; omega),
      List.getElem?_append_left (by rw [hA]; omega), getElem?_flatMap_three blk hb3 _ i j hj, hgi]
    rfl
  have hlet : ((permList W).flatMap blk ++ [(43, lets)] ++ u.tree.clusters.map (fun c => (16, c)))[3 *
      (permList W).length]? = some (43, lets) := by
    rw [List.getElem?_append_left (by rw [List.length_append, hA]; simp), List.getElem?_append_right (by rw [hA]),
      hA]
    simp
  have hcl : ((permList W).flatMap blk ++ [(43, lets)] ++ u.tree.clusters.map (fun c => (16, c))).filter
      (fun tk => decide (tk.1 = 16)) = u.tree.clusters.map (fun c => (16, c)) := by
    rw [List.filter_append, List.filter_append]
    have h1 : ((permList W).flatMap blk).filter (fun tk => decide (tk.1 = 16)) = [] := by
      refine List.filter_eq_nil_iff.2 fun tk htk => ?_
      obtain ⟨g', -, hg'⟩ := List.mem_flatMap.1 htk
      simp only [hblk, List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with h | h | h <;> subst h <;> simp
    have h3 : (u.tree.clusters.map (fun c => ((16 : ℕ), c))).filter (fun tk => decide (tk.1 = 16)) =
        u.tree.clusters.map (fun c => (16, c)) := List.filter_eq_self.2 fun tk htk => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 htk
      simp
    rw [h1, h3]
    simp
  rw [hin]
  simp only [printParseProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectFramedListGetD_run, tokenPayloadProgram_run, equalFramedLists_run, mapFramedList_run,
    zipFramedListsWithDefault_run, clustersProgram_run_tokens]
  have h0 := htok 0 (by omega)
  have h1 := htok 1 (by omega)
  have h2 := htok 2 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, hlet, hcl]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp
  · -- the word of pieces
    simp only [xctxOf]
    apply List.ext_getElem
    · simp [hlets, VerShared.readAllPieces]
    · intro n h1 h2
      have hn : n < word.length := by simpa [hlets] using h1
      have hnl : n < lets.length := by simpa [hlets] using hn
      have hnw : n < (List.map wemb word).length := by simpa using hn
      have hs : ((blk g)[2]?.getD (0, [])).2[n]?.getD 0 =
          (match readAllSlot (PrintedTree.wembTree W u.tree).toExpr
              (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)) n with
            | some i => i + 1
            | none => 0) := by
        simp only [hblk, printSlots]
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.getElem?_map,
          List.getElem?_range hn, Option.map_some]
        cases readAllSlot (PrintedTree.wembTree W u.tree).toExpr
          (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)) n <;> rfl
      have hx : TreePrint.toFinVal (R.letters + 2) (by omega) lets[n] = (List.map wemb word)[n] := by
        simp only [hlets, List.getElem_map]
        exact toFinVal_val _ (wemb word[n])
      rw [List.getElem_map, List.getElem_mapIdx, pieceCodeProgram_run]
      dsimp only
      simp only [Option.getD_some]
      rw [hs, hx]
      unfold VerShared.readAllPieces
      simp only [List.getElem_ofFn, Fin.getElem_fin]
      generalize readAllSlot (PrintedTree.wembTree W u.tree).toExpr
        (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)) n = o
      cases o with
      | none => exact congrArg (sel _) (slotOfCode_code W _ none)
      | some i => exact congrArg (sel _) (slotOfCode_code W _ (some i))
  · -- the physical tree in preorder
    show List.map _ (printPre W laws hW pd u g) = xpreOf lawsW (pd.enc laws hW) pd.codes (printTree W u) (printLabels W u g)
    unfold printPre xpreOf
    cases hD : printDTree W laws hW pd u g with
    | none => simp [hD]
    | some A =>
      simp only [hD, Option.map_some, Option.getD_some, List.map_map]
      conv_rhs => rw [← List.map_id (((RW).xphysTreeOf lawsW pd.D pd.codes A.1 A.2).preorder)]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, TreePrint.toFinProgram_run, toFinVal_val, id]
  · -- whether the term survives
    show ([if (printDTree W laws hW pd u g).isSome then 1 else 0] == [1]) = (printDTree W laws hW pd u g).isSome
    cases (printDTree W laws hW pd u g).isSome <;> rfl
  · -- the scalar
    show ((permList W).map _)[i]?.getD 0 = _
    rw [List.getElem?_map, hgi]
    rfl


/-! ## The printer of a tree map -/

variable {Wl : (RW).WholeLifts lawsW} {S : VerShared RW lawsW} {rd : (RW).PieceReaders S.base}
  {Ch : Wl.LocalCharts rd}

/-- **The printer of a tree map at a slot permutation** (Theorem 15.20, Step 7): the input read at `g`, then the
printer of the context at the physical alphabet of the dictionary, with the default block `b₀` and the scalar `κ`. -/
def printerProgram {P : Fin S.pieces → ℕ → ZMod 2} {e : Wl.Atom} (ρ : Wl.AtomReading Ch.ty S.spin P e)
    (pd : PrintDict R W) (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces)
    (g : (RW).Perms) (b₀ : Fin S.blockCount) (κ : L.K) :
    Program (List ExprToken × List L.K)
      ((List (Fin S.pieceAlphabet.types) × List (Fin S.blockCount × List ℕ)) × (Bool × L.K))
      (prodBitEncoding tokensBits (listBitEncoding (fieldBits L)))
      (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding S.pieceAlphabet.types))
        (listBitEncoding (prodBitEncoding (finBitEncoding S.blockCount) (listBitEncoding natBitEncoding))))
        (prodBitEncoding boolBitEncoding (fieldBits L))) :=
  (Wl.xprinterProgram Ch ρ ((RW).xphysAlphabetId lawsW pd.D pd.codes) b₀ κ).comp
    (printParseProgram W laws hW pd sel ((permList W).idxOf g))

/-- **The printer of a tree map prints its word of pieces, the indices of its nonempty clusters, the zero test of the
trace of its cut density and that trace times `κ`** (Theorem 15.20, Step 7): for a dictionary covering the nodes of
size at most `N`, at the slot permutation `g`, the word of pieces `U` selected by the letters and the reader slots of
the tree map with its labels moved by `g⁻¹`, and the moved term `f` of its state read on `U`, the printer prints `U`,
the nonempty clusters with the indices read from the gated traces of `f` and the trace of its cut density at `e`, the
zero test of that trace and the trace times `κ`. -/
theorem printerProgram_run (proj : (RW).LetterProjections S.base) (pass : (RW).Passages S.base)
    (hr : 0 < (RW).rdim) (hWl : Wl.Laws) (hC : Ch.Laws) (hR : Wl.ReaderLaws rd)
    (hrb : ∀ a, (RW).OBimod lawsW (rd a)) (hri : ∀ a, ocomp lawsW (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj lawsW (rd a) = rd a) (snake : (RW).Snake)
    {P : Fin S.pieces → ℕ → ZMod 2} {e : Wl.Atom} (ρ : Wl.AtomReading Ch.ty S.spin P e)
    (pd : PrintDict R W) (hc : pd.Covers laws hW N)
    (sel : (a : Fin (RW).letters) → Option (Fin ((RW).readerCount a)) → Fin S.pieces)
    (g : (RW).Perms) (b₀ : Fin S.blockCount) (κ : L.K) (u : PrintedTreeMap R N word)
    (hU : (S.readAllPieces sel (u.tree.wembTree W).toExpr
      (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u))).map S.base = word.map wemb) :
    (printerProgram W laws hW ρ pd sel g b₀ κ).run (printInput W laws hW pd u) =
      ((S.readAllPieces sel (u.tree.wembTree W).toExpr
          (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)),
        xtraceBlocks S b₀ (S.readAllPieces sel (u.tree.wembTree W).toExpr
            (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
          (Wl.gatedTrace proj pass Ch ρ (S.readAllPieces sel (u.tree.wembTree W).toExpr
              (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
            (ocast RW rfl hU.symm (movedTerm lawsW g (wireState W u) (wireLabels W u))))
          (densTrace lawsW rd e (S.readAllPieces sel (u.tree.wembTree W).toExpr
              (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
            (ocast RW rfl hU.symm (movedTerm lawsW g (wireState W u) (wireLabels W u))))
          (u.tree.clusters.filter fun ps => decide (0 < ps.length))),
       ((Overlap.Doubling.zeroFlag L).run (densTrace lawsW rd e (S.readAllPieces sel (u.tree.wembTree W).toExpr
            (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
          (ocast RW rfl hU.symm (movedTerm lawsW g (wireState W u) (wireLabels W u)))),
        densTrace lawsW rd e (S.readAllPieces sel (u.tree.wembTree W).toExpr
            (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u)))
          (ocast RW rfl hU.symm (movedTerm lawsW g (wireState W u) (wireLabels W u))) * κ)) := by
  have hlen : (S.readAllPieces sel (u.tree.wembTree W).toExpr
      (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u))).length = word.length := by
    simpa using congrArg List.length hU
  have hB := PrintedTree.built u.tree
  have hcl : ∀ pos ∈ u.tree.clusters, pos.Pairwise (· < ·) ∧ ∀ q ∈ pos, q < (S.readAllPieces sel
      (u.tree.wembTree W).toExpr (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u))).length :=
    fun pos hpos => ⟨hB.sorted pos hpos, fun q hq => hlen ▸ hB.lt pos hpos q hq⟩
  have hterm : termOn lawsW (S.readAllPieces sel (u.tree.wembTree W).toExpr
      (VerificationInput.movedLabels g⁻¹ (wireState W u) (wireLabels W u))) hU (printTree W u).toExpr
        (printLabels W u g) = ocast RW rfl hU.symm (movedTerm lawsW g (wireState W u) (wireLabels W u)) := by
    show ocast RW rfl hU.symm (SymPlGH.Evaluation.Odd.Record.termOf RW lawsW (printTree W u).toExpr
      (printLabels W u g)) = _
    rw [termOf_printTree W laws hW]
  unfold printerProgram
  rw [Program.comp_run, printParseProgram_run, xprinterProgram_run_printed proj pass hr hWl hC hR hrb hri hra snake
    ρ pd.codes b₀ κ _ hU (printTree W u) (printLabels W u g) (nodesOK_printTree W laws hW hc u _) u.tree.clusters hcl,
    hterm]

end SymPlGH.Paper.EntryForm

