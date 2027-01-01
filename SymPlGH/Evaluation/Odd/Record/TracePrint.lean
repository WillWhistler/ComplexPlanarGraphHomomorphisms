module

public import SymPlGH.Evaluation.Odd.Record.TracePlaced
public import SymPlGH.Evaluation.Odd.Record.TraceDensity
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintU
public import SymPlGH.Evaluation.Odd.Record.MarginalRows
public import SymPlGH.Evaluation.Odd.Phase.TreePairProgram
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListDropLast

@[expose] public section

attribute [local simp] Function.swap

/-!
# The traces of the tree states are printed

See Section 15.

The contour types along a word of pieces for a query at some positions (`typeList`) are the start, before every
letter the query, the number of the positions before the letter and its piece (`typeAt`), and the end of the query;
at increasing positions they type the word at the mask of the positions (`chainTypes_typeCodes`), and a fixed program
prints their codes (`typeCodesProgram`). A contour tree in preorder is the tree in preorder with the pairs of
consecutive contour types cut by the front counts of its nodes (`ContourPrint.contourPreProgram`), so the pairing of
the pinned tree against the query is printed by the pairing program of two trees of the same shape
(`contourPairProgram_run`).

The word of pieces and the positions of the vertices are read by the overlap program of the tokens with constant
block tables (`VerShared.exists_wordPosProgram`), the tree of the tree state by the printing fold
(`TreePrint.uPreProgram`). The cell of a stored block in the row of a vertex is the pairing of the contour trees for
the block at the positions of the vertex when the block fits the pieces there, is a unit vector and the tree state has
a tree, and `0` otherwise (`cellProgram`); it is the gated trace of the query state (`cellProgram_eq_gatedTrace`), the
trace vanishing when the tree state has no tree (`placedTrace_eq_zero`). The density is read in the same way
(`densProgram_eq_densTrace`). Hence the physical traces of the tree states are printed (`tracesPrinted_of`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open HullProduct

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base}

/-! ### The contour types along a word -/

variable (V) in
/-- **The contour type before the letter at the index `i` of a word** for the query `β` at the positions `pos`: the
query, the number of the positions before `i` (cut at the largest number of sites) and the piece of the letter. -/
def typeAt (β : Option (Fin V.blockCount)) (pos : List ℕ) (i : ℕ) (q : Fin V.pieces) : TraceType (qSites V) :=
  some (Sum.inr (β, TreePrint.toFinVal (sitesMax (qSites V) + 1) (Nat.succ_pos _) (pos.filter (· < i)).length, q))

variable (V) in
/-- **The contour types along a word**: the start, the types before the letters, the end of the query. -/
def typeList (β : Option (Fin V.blockCount)) (pos : List ℕ) (U : List (Fin V.pieces)) :
    List (TraceType (qSites V)) :=
  none :: (U.mapIdx (fun i q => typeAt V β pos i q) ++ [some (Sum.inl β)])

variable (V) in
/-- The codes of the contour types along a word. -/
def typeCodes (β : Option (Fin V.blockCount)) (pos : List ℕ) (U : List (Fin V.pieces)) :
    List (Fin (Fintype.card (TraceType (qSites V)))) :=
  (typeList V β pos U).map (Fintype.equivFin (TraceType (qSites V)))

/-- The type codes of a word have two more entries than the word. -/
theorem length_typeCodes (β : Option (Fin V.blockCount)) (pos : List ℕ) (U : List (Fin V.pieces)) :
    (typeCodes V β pos U).length = U.length + 2 := by
  simp [typeCodes, typeList]

/-- The number of the positions before `k + 1` of a list without repetitions. -/
theorem length_filter_lt_succ (k : ℕ) : ∀ pos : List ℕ, pos.Nodup →
    (pos.filter (· < k + 1)).length = (pos.filter (· < k)).length + if k ∈ pos then 1 else 0
  | [], _ => by simp
  | p :: ps, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := length_filter_lt_succ k ps hnd.2
    rcases Nat.lt_trichotomy p k with h | rfl | h
    · have h1 : p < k + 1 := by omega
      have h2 : k ≠ p := by omega
      simp only [List.filter_cons, h, h1, decide_true, ite_true, List.length_cons, ih, List.mem_cons, h2, false_or]
      omega
    · simp only [List.filter_cons, Nat.lt_irrefl, Nat.lt_succ_self, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.length_cons, ih, List.mem_cons, true_or, hnd.1]
    · have h1 : ¬ p < k + 1 := by omega
      have h2 : ¬ p < k := by omega
      have h3 : k ≠ p := by omega
      simp only [List.filter_cons, h1, h2, decide_false, Bool.false_eq_true, ite_false, ih, List.mem_cons, h3,
        false_or]

/-- **The contour types along a word type it at the mask of the positions** (Section 15): from the type before the
first letter, no wire delivered, for positions without repetitions and at most as many as the sites. -/
theorem chainTypes_typeCodes (β : Option (Fin V.blockCount)) (pos : List ℕ) (U : List (Fin V.pieces))
    (hnd : pos.Nodup) (hlen : pos.length ≤ sitesMax (qSites V)) :
    ChainTypes (qSites V) β (fun p => (typeCodes V β pos U).getD p (Fintype.equivFin _ none)) 1 U
      (maskOf U.length pos) 0 := by
  have hτk : ∀ k (hk : k < U.length), (typeCodes V β pos U).getD (k + 1) (Fintype.equivFin _ none) =
      Fintype.equivFin _ (typeAt V β pos k U[k]) := by
    intro k hk
    simp only [typeCodes, typeList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_cons_succ,
      List.getElem?_append_left (by simpa using hk), List.getElem?_mapIdx, List.getElem?_eq_getElem hk]
    rfl
  have hτend : (typeCodes V β pos U).getD (U.length + 1) (Fintype.equivFin _ none) =
      Fintype.equivFin _ (some (Sum.inl β)) := by
    simp only [typeCodes, typeList]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp)]
    simp
  have key : ∀ n k, k + n = U.length → ChainTypes (qSites V) β
      (fun p => (typeCodes V β pos U).getD p (Fintype.equivFin _ none)) (k + 1) (U.drop k)
      ((maskOf U.length pos).drop k) (pos.filter (· < k)).length := by
    intro n
    induction n with
    | zero =>
      intro k hk
      simp only [Nat.add_zero] at hk
      subst hk
      rw [List.drop_length]
      exact hτend
    | succ n ih =>
      intro k hk
      have hk' : k < U.length := by omega
      have hm : k < (maskOf U.length pos).length := by simp [maskOf]; omega
      have hj : (pos.filter (· < k)).length < sitesMax (qSites V) + 1 := by
        have := List.length_filter_le (fun x => decide (x < k)) pos
        omega
      rw [List.drop_eq_getElem_cons hk', List.drop_eq_getElem_cons hm]
      refine ⟨⟨hj, ?_⟩, ?_⟩
      · show (typeCodes V β pos U).getD (k + 1) (Fintype.equivFin _ none) = _
        rw [hτk k hk']
        unfold typeAt TreePrint.toFinVal
        rw [dite_eq_left_of_eq_true (eq_true hj)]
      · have hmk : (maskOf U.length pos)[k] = decide (k ∈ pos) := by simp [maskOf]
        have hnext : (if (maskOf U.length pos)[k] then (pos.filter (· < k)).length + 1
            else (pos.filter (· < k)).length) = (pos.filter (· < k + 1)).length := by
          rw [hmk, length_filter_lt_succ k pos hnd]
          by_cases hkp : k ∈ pos <;> simp [hkp]
        rw [hnext]
        exact ih (k + 1) (by omega)
  simpa using key U.length 0 (by omega)

/-! ### The codes of the contour types as a program -/

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "FP" => finBitEncoding V.pieces
local notation "OB" => optionBitEncoding (finBitEncoding V.blockCount)
local notation "TB" => finBitEncoding (Fintype.card (TraceType (qSites V)))

variable (V) in
/-- The code of the contour type before a letter from its index, its piece, the positions and the query. -/
def typeAtProgram : Program ((ℕ × Fin V.pieces) × (List ℕ × Option (Fin V.blockCount)))
    (Fin (Fintype.card (TraceType (qSites V)))) (prodBitEncoding (prodBitEncoding NB FP) (prodBitEncoding NL OB)) TB :=
  let I := prodBitEncoding (prodBitEncoding NB FP) (prodBitEncoding NL OB)
  let iP : Program _ ℕ I NB := (projectFirst NB FP).comp (projectFirst _ _)
  let qP : Program _ (Fin V.pieces) I FP := (projectSecond NB FP).comp (projectFirst _ _)
  let posProgram : Program _ (List ℕ) I NL := (projectFirst NL OB).comp (projectSecond _ _)
  let βP : Program _ (Option (Fin V.blockCount)) I OB := (projectSecond NL OB).comp (projectSecond _ _)
  let cntProgram : Program _ ℕ I NB := (lengthFramedList (prodBitEncoding NB NB)).comp
    ((filterFramedList lessThan).comp ((attachRetainedToFramedList NB NB).comp (posProgram.fanout iP)))
  let jProgram := (TreePrint.toFinProgram (sitesMax (qSites V) + 1) (Nat.succ_pos _)).comp cntProgram
  (ofFiniteDomain (prodBitEncoding OB (prodBitEncoding (finBitEncoding (sitesMax (qSites V) + 1)) FP)) TB
    fun y => Fintype.equivFin (TraceType (qSites V)) (some (Sum.inr (y.1, y.2.1, y.2.2)))).comp
      (βP.fanout (jProgram.fanout qP))

/-- Running `typeAtProgram` computes the type code at a position. -/
theorem typeAtProgram_run (i : ℕ) (q : Fin V.pieces) (pos : List ℕ) (β : Option (Fin V.blockCount)) :
    (typeAtProgram V).run ((i, q), (pos, β)) = Fintype.equivFin _ (typeAt V β pos i q) := by
  have hlen : ((pos.map fun p => (p, i)).filter lessThan.run).length = (pos.filter (· < i)).length := by
    rw [List.filter_map, List.length_map]
    congr 2
  simp only [typeAtProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, filterFramedList_run, lengthFramedList_run, TreePrint.toFinProgram_run]
  rw [hlen]
  rfl

variable (V) in
/-- **The codes of the contour types along a word** as a program, from the word, the positions and the query. -/
def typeCodesProgram : Program (List (Fin V.pieces) × (List ℕ × Option (Fin V.blockCount)))
    (List (Fin (Fintype.card (TraceType (qSites V))))) (prodBitEncoding (listBitEncoding FP) (prodBitEncoding NL OB))
    (listBitEncoding TB) :=
  let I := prodBitEncoding (listBitEncoding FP) (prodBitEncoding NL OB)
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding FP) := projectFirst _ _
  let ctxP : Program _ (List ℕ × Option (Fin V.blockCount)) I (prodBitEncoding NL OB) := projectSecond _ _
  let βP : Program _ (Option (Fin V.blockCount)) I OB := (projectSecond NL OB).comp ctxP
  let mid := (mapFramedList (typeAtProgram V)).comp
    ((attachRetainedToFramedList (prodBitEncoding NB FP) (prodBitEncoding NL OB)).comp
      (((enumerateFramedList FP).comp UP).fanout ctxP))
  let fin := (singletonFramedList TB).comp
    ((ofFiniteDomain OB TB fun β => Fintype.equivFin (TraceType (qSites V)) (some (Sum.inl β))).comp βP)
  (consFramedList TB).comp ((constant I TB (Fintype.equivFin (TraceType (qSites V)) none)).fanout
    ((appendFramedList TB).comp (mid.fanout fin)))

/-- Running `typeCodesProgram` computes the type codes. -/
theorem typeCodesProgram_run (U : List (Fin V.pieces)) (pos : List ℕ) (β : Option (Fin V.blockCount)) :
    (typeCodesProgram V).run (U, (pos, β)) = typeCodes V β pos U := by
  simp only [typeCodesProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    enumerateFramedList_run, attachRetainedToFramedList_run, mapFramedList_run, singletonFramedList_run,
    appendFramedList_run, consFramedList_run, constant_run, typeCodes, typeList, List.map_cons, List.map_append,
    List.map_map]
  congr 2
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx, Function.comp_apply, typeAtProgram_run]

end WholeLifts

end RecordDatum

/-! ### The contour trees in preorder as programs -/

namespace ContourPrint

open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet ContourData)

variable {L : ExactFieldPresentation} {S : Overlap.SiteAlphabet} (T : TreeAlphabet L S) (C : ContourData L S)

local notation "NB" => natBitEncoding
local notation "CT" => finBitEncoding C.types
local notation "PT" => prodBitEncoding (finBitEncoding C.types) (finBitEncoding C.types)

/-- The node type of the contour alphabet of a node with a chunk of contour types, as a program. -/
def chunkNodeProgram (b : Bool) : Program (Fin T.nodes × List (Fin C.types × Fin C.types))
    (Fin (ContourData.alphabet T C).nodes) (prodBitEncoding (finBitEncoding T.nodes) (listBitEncoding PT))
      (finBitEncoding (ContourData.alphabet T C).nodes) :=
  (ofFiniteDomain (prodBitEncoding (finBitEncoding T.nodes) PT) (finBitEncoding (ContourData.alphabet T C).nodes)
    fun y => ContourData.nodeCode T C b y.1 y.2.1 y.2.2).comp
      ((projectFirst _ _).fanout ((selectFramedListGetD PT (C.start, C.start)).comp
        ((constant (prodBitEncoding (finBitEncoding T.nodes) (listBitEncoding PT)) NB 0).fanout (projectSecond _ _))))

/-- Running `chunkNodeProgram` computes the chunk node. -/
theorem chunkNodeProgram_run (b : Bool) (k : Fin T.nodes) (ch : List (Fin C.types × Fin C.types)) :
    (chunkNodeProgram T C b).run (k, ch) = ContourData.chunkNode T C b k ch := by
  cases ch <;> rfl

/-- **A contour tree in preorder as a program**, from the tree in preorder and the codes of the contour types along
its leaves: the node types with the pairs of consecutive types cut by the front counts. -/
def contourPreProgram (b : Bool) : Program (List (Fin T.nodes) × List (Fin C.types))
    (List (Fin (ContourData.alphabet T C).nodes)) (prodBitEncoding (listBitEncoding (finBitEncoding T.nodes))
      (listBitEncoding CT)) (listBitEncoding (finBitEncoding (ContourData.alphabet T C).nodes)) :=
  let I := prodBitEncoding (listBitEncoding (finBitEncoding T.nodes)) (listBitEncoding CT)
  let ksP : Program _ (List (Fin T.nodes)) I (listBitEncoding (finBitEncoding T.nodes)) := projectFirst _ _
  let tsP : Program _ (List (Fin C.types)) I (listBitEncoding CT) := projectSecond _ _
  let prsP := (zipFramedListsWithDefault CT CT C.start).comp
    (((dropLastFramedList CT).comp tsP).fanout ((dropFirstFramedList CT).comp tsP))
  let fcsP := (mapFramedList (ofFiniteDomain (finBitEncoding T.nodes) NB (ContourData.frontCount T))).comp ksP
  let chP := (splitLengthsFramedList PT).comp (fcsP.fanout prsP)
  (mapFramedList (chunkNodeProgram T C b)).comp
    ((zipFramedListsWithDefault (finBitEncoding T.nodes) (listBitEncoding PT) []).comp (ksP.fanout chP))

/-- Running `contourPreProgram` computes the label chunks of the contour. -/
theorem contourPreProgram_run (b : Bool) (ks : List (Fin T.nodes)) (ts : List (Fin C.types)) :
    (contourPreProgram T C b).run (ks, ts) = ContourData.relabelChunks T C b ks (ts.dropLast.zip ts.tail) := by
  have hz1 : (zipFramedListsWithDefault CT CT C.start).run (ts.dropLast, ts.drop 1) = ts.dropLast.zip ts.tail := by
    rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ (by simp), List.drop_one]
  have hfc : (ofFiniteDomain (finBitEncoding T.nodes) NB (ContourData.frontCount T)).run = ContourData.frontCount T :=
    rfl
  have hch : (chunkNodeProgram T C b).run = fun y => ContourData.chunkNode T C b y.1 y.2 :=
    funext fun y => chunkNodeProgram_run T C b y.1 y.2
  have hlen : ((ks.map (ContourData.frontCount T)).splitLengths (ts.dropLast.zip ts.tail)).length = ks.length := by
    simp
  simp only [contourPreProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    dropLastFramedList_run, dropFirstFramedList_run, hz1, mapFramedList_run, hfc, splitLengthsFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ ks _ hlen.symm, hch]
  rfl

end ContourPrint

namespace RecordDatum

open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree PWT ContourData pairValue PhaseFrame)

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- The frame of the physical letters. -/
abbrev physFrame : PhaseFrame := ⟨R.physSites, R.physRoot, R.physSites, id⟩

variable (L) in
/-- The reading `δ` of a pairing. -/
def deltaReading : ℕ → ℕ → L.K := fun i j => if i = j then 1 else 0

/-- **The pairing of the contour trees of a tree as a program** (Lemma 15.24, Theorem 15.20), from the tree in preorder
and the codes of the contour types along its leaves: the pinned tree against the query, with the reading `δ`. -/
def contourPairProgram (T : TreeAlphabet L R.physSites) (C : ContourData L R.physSites) :
    Program (List (Fin T.nodes) × List (Fin C.types)) L.K
      (prodBitEncoding (listBitEncoding (finBitEncoding T.nodes)) (listBitEncoding (finBitEncoding C.types)))
      (fieldBits L) :=
  (Phase.treePairProgram (F := R.physFrame) (ContourData.alphabet T C) R.conj (deltaReading L) 0).comp
    ((ContourPrint.contourPreProgram T C false).fanout ((ContourPrint.contourPreProgram T C true).fanout
      (constant _ (Overlap.rawProductPairBits R.physSites 0) ([], ([], [])))))

/-- **On a well-typed tree with its letters in front** and one contour type more than its leaves, the program is the
pairing of the pinned tree against the query with the reading `δ`, the contour types read from the codes. -/
theorem contourPairProgram_run (T : TreeAlphabet L R.physSites) (C : ContourData L R.physSites)
    (t : PTree (Fin T.nodes)) (ht : PWT T t) (haf : ContourData.AllFront T t) (ts : List (Fin C.types))
    (hts : ContourData.leafCount T t + 1 = ts.length) :
    (R.contourPairProgram T C).run (t.preorder, ts) =
      ∑ i : Fin ((ContourData.alphabet T C).edgeDim (ContourData.alphabet T C).root),
        ∑ j : Fin ((ContourData.alphabet T C).edgeDim (ContourData.alphabet T C).root),
          (if (i : ℕ) = j then 1 else 0) * (pairValue (ContourData.alphabet T C) R.conj
            (ContourData.contourTree T C false (fun p => ts.getD p C.start) 0 t)
            (ContourData.contourTree T C true (fun p => ts.getD p C.start) 0 t)).2.2 i j := by
  have hpre : ∀ b, (ContourPrint.contourPreProgram T C b).run (t.preorder, ts) =
      (ContourData.contourTree T C b (fun p => ts.getD p C.start) 0 t).preorder := by
    intro b
    rw [ContourPrint.contourPreProgram_run, ContourData.zip_dropLast_tail,
      ContourData.relabelChunks_typePairs T C b _ _ 0 _
        (by rw [ContourData.sum_frontCount_preorder T t ht haf]; omega),
      ContourData.preorder_contourTree T C b _ 0 t ht haf]
  exact Phase.treePairProgram_run_preorder (F := R.physFrame) (ContourData.alphabet T C) R.conj (deltaReading L) 0
    ((ContourPrint.contourPreProgram T C false).run (t.preorder, ts),
      (ContourPrint.contourPreProgram T C true).run (t.preorder, ts), ([], ([], []))) _ _
    (hpre false) (hpre true) (ContourData.sameShape_contourTree T C _ 0 t)
    (ContourData.pwt_contourTree T C false _ 0 t ht) (ContourData.pwt_contourTree T C true _ 0 t ht)

/-- **The facts of the physical tree of a represented map**: it is well typed, its letters are in front, and its
leaves are the line of `R` and the letters of the word. -/
theorem physTreeOf_facts (laws : R.Laws) (hr : 0 < R.rdim) (Cc : R.PhysCodes) {w : List (Fin R.letters)}
    (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T₀ : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hF : R.TreeRep laws F (some (T₀, ts))) :
    PWT (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc T₀ ts) ∧
      ContourData.AllFront (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc T₀ ts) ∧
      ContourData.leafCount (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc T₀ ts) = w.length + 1 := by
  obtain ⟨s, hts, hT, _, _, hty, htys, _⟩ := id hF
  obtain ⟨pu, -, hword, -⟩ := R.physRootOf_spec laws Cc L (fun _ => RingHom.id L.K) hr false T₀ ts hT hty htys
  refine ⟨pu, allFront_of (R.frontLetter_physAlphabet laws Cc L (fun _ => RingHom.id L.K)) _, ?_⟩
  unfold ContourData.leafCount
  rw [hword, hts, R.filterMap_slotTypes]
  simp

variable {R}

namespace WholeLifts

variable {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-! ### The traces of a tree state without tree -/

/-- The trace of a query state against the cut density of a map vanishing at the unit vanishes. -/
theorem placedTrace_eq_zero (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base))
    (Q : R.OMap [] (W.wword (U.map Ch.ty))) (hf : atUnit (R.regAlgebra laws) f = 0) :
    W.placedTrace Ch e U f Q = 0 := by
  unfold placedTrace
  rw [atUnit_ocomp, atUnit_oadj, atUnit_ocut, atUnit_ocomp, atUnit_ocomp, atUnit_oadj, atUnit_ocomp, hf]
  simp [R.adj_zero]

/-- The trace of the cut density of a map vanishing at the unit vanishes. -/
theorem densTrace_eq_zero (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (e : W.Atom) (U : List (Fin V.pieces)) (f : R.OMap [] (U.map V.base))
    (hf : atUnit (R.regAlgebra laws) f = 0) : densTrace laws rd e U f = 0 := by
  rw [densTrace_eq_sum hrb hri hra e U f, hf]
  simp

/-- If the coefficient `R.termX laws t ℓ` vanishes, the unit reading of the term on `U` vanishes. -/
theorem atUnit_termOn_eq_zero (U : List (Fin V.pieces)) {w : List (Fin R.letters)} (hw : U.map V.base = w)
    (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t) (h0 : R.termX laws t ℓ = 0) :
    atUnit (R.regAlgebra laws) (termOn laws U hw t ℓ) = 0 := by
  subst hw
  exact h0

/-! ### The programs of the rows -/

local notation "NL" => listBitEncoding natBitEncoding
local notation "KB" => fieldBits L
local notation "OB" => optionBitEncoding (finBitEncoding V.blockCount)

variable (V) in
/-- The encoding of the context of a row: the word of pieces, a tree in preorder and whether the tree state has one. -/
abbrev ctxBits (N : ℕ) : BitEncoding (List (Fin V.pieces) × (List (Fin N) × Bool)) :=
  prodBitEncoding (listBitEncoding (finBitEncoding V.pieces))
    (prodBitEncoding (listBitEncoding (finBitEncoding N)) boolBitEncoding)

variable (W Ch) in
/-- **The pairing of the contour trees of a physical tree for a query** as a program, from the word, the positions,
the query and the tree in preorder. -/
def queryPairProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) :
    Program ((List (Fin V.pieces) × (List ℕ × Option (Fin V.blockCount))) × List (Fin Cc.nodes)) L.K
      (prodBitEncoding (prodBitEncoding (listBitEncoding (finBitEncoding V.pieces)) (prodBitEncoding NL OB))
        (listBitEncoding (finBitEncoding Cc.nodes))) KB :=
  (R.contourPairProgram (R.physAlphabetId laws Cc) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).comp
    ((projectSecond _ _).fanout ((typeCodesProgram V).comp (projectFirst _ _)))

/-- Running `queryPairProgram` computes the query pair. -/
theorem queryPairProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) (U : List (Fin V.pieces)) (pos : List ℕ) (β : Option (Fin V.blockCount))
    (pre : List (Fin Cc.nodes)) :
    (W.queryPairProgram Ch ρ Cc).run ((U, (pos, β)), pre) =
      (R.contourPairProgram (R.physAlphabetId laws Cc) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).run
        (pre, typeCodes V β pos U) := by
  simp only [queryPairProgram, Program.comp_run]
  exact congrArg _ (Prod.ext rfl (typeCodesProgram_run U pos β))

open Classical in
variable (W Ch) in
/-- **The cell of a stored block** in the row of a vertex as a program: the pairing of the contour trees for the block
at the positions when it fits the pieces there, is a unit vector and the tree state has a tree, else `0`. -/
def cellProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) :
    Program (Fin V.blockCount × (List ℕ × (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)))) L.K
      (prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (ctxBits V Cc.nodes))) KB :=
  let I := prodBitEncoding (finBitEncoding V.blockCount) (prodBitEncoding NL (ctxBits V Cc.nodes))
  let bP : Program _ (Fin V.blockCount) I (finBitEncoding V.blockCount) := projectFirst _ _
  let restP : Program _ (List ℕ × (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool))) I
      (prodBitEncoding NL (ctxBits V Cc.nodes)) := projectSecond _ _
  let posProgram : Program _ (List ℕ) I NL := (projectFirst _ _).comp restP
  let ctxP : Program _ (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)) I (ctxBits V Cc.nodes) :=
    (projectSecond _ _).comp restP
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces)) := (projectFirst _ _).comp ctxP
  let preProgram : Program _ (List (Fin Cc.nodes)) I (listBitEncoding (finBitEncoding Cc.nodes)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp ctxP)
  let smP : Program _ Bool I boolBitEncoding := (projectSecond _ _).comp ((projectSecond _ _).comp ctxP)
  let fitP : Program _ Bool I boolBitEncoding := (equalFramedLists V.optPieceBits).comp
    ((V.lettersProgram.comp (posProgram.fanout ((mapFramedList V.somePieceProgram).comp UP))).fanout
      ((ofFiniteDomain (finBitEncoding V.blockCount) (listBitEncoding V.optPieceBits)
        fun b => (V.blockSites b).map some).comp bP))
  let unitP : Program _ Bool I boolBitEncoding := (ofFiniteDomain (finBitEncoding V.blockCount) boolBitEncoding
    fun b => decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)).comp bP
  let valP := (W.queryPairProgram Ch ρ Cc).comp
    ((UP.fanout (posProgram.fanout ((ofFiniteDomain (finBitEncoding V.blockCount) OB some).comp bP))).fanout preProgram)
  (selectByBool KB).comp ((TreePrint.andB (TreePrint.andB fitP unitP) smP).fanout (valP.fanout (constant I KB 0)))

open Classical in
/-- Running `cellProgram` computes the cell entry. -/
theorem cellProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) (b : Fin V.blockCount) (pos : List ℕ) (U : List (Fin V.pieces)) (pre : List (Fin Cc.nodes))
    (sm : Bool) :
    (W.cellProgram Ch ρ Cc).run (b, (pos, (U, (pre, sm)))) =
      if (pos.map (fun q => U[q]?) = (V.blockSites b).map some ∧ nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) ∧
          sm = true then (W.queryPairProgram Ch ρ Cc).run ((U, (pos, some b)), pre)
      else 0 := by
  have hsome : U.map V.somePieceProgram.run = U.map some := rfl
  have hs : (ofFiniteDomain (finBitEncoding V.blockCount) (listBitEncoding V.optPieceBits)
      fun b => (V.blockSites b).map some).run b = (V.blockSites b).map some := rfl
  have hu : (ofFiniteDomain (finBitEncoding V.blockCount) boolBitEncoding
      fun b => decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1)).run b =
        decide (nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1) := rfl
  have ho : (ofFiniteDomain (finBitEncoding V.blockCount) OB some).run b = some b := rfl
  simp only [cellProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hsome, V.lettersProgram_run, hs, hu, ho, equalFramedLists_run, TreePrint.andB_run,
    selectByBool_run, constant_run]
  by_cases h1 : pos.map (fun q => U[q]?) = (V.blockSites b).map some <;>
    by_cases h2 : nsq V.spin (V.blockSites b) (V.blockCoeff b) = 1 <;> cases sm <;> simp [h1, h2]

variable (W Ch) in
/-- **The row of a vertex** as a program, from its positions and the context: the cells of the stored blocks. -/
def rowProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) :
    Program (List ℕ × (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool))) (List L.K)
      (prodBitEncoding NL (ctxBits V Cc.nodes)) (listBitEncoding KB) :=
  (mapFramedList (W.cellProgram Ch ρ Cc)).comp
    ((attachRetainedToFramedList (finBitEncoding V.blockCount) (prodBitEncoding NL (ctxBits V Cc.nodes))).comp
      ((constant _ (listBitEncoding (finBitEncoding V.blockCount)) (List.finRange V.blockCount)).fanout
        (Program.identity _)))

/-- Running `rowProgram` computes the row of cells. -/
theorem rowProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) (pos : List ℕ) (ctx : List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)) :
    (W.rowProgram Ch ρ Cc).run (pos, ctx) =
      (List.finRange V.blockCount).map fun b => (W.cellProgram Ch ρ Cc).run (b, (pos, ctx)) := by
  simp only [rowProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  rfl

variable (W Ch) in
/-- **The trace of the cut density** as a program from the context: the pairing of the contour trees for the density
when the tree state has a tree, else `0`. -/
def densProgram {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) :
    Program (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)) L.K (ctxBits V Cc.nodes) KB :=
  let I := ctxBits V Cc.nodes
  let UP : Program _ (List (Fin V.pieces)) I (listBitEncoding (finBitEncoding V.pieces)) := projectFirst _ _
  let preProgram : Program _ (List (Fin Cc.nodes)) I (listBitEncoding (finBitEncoding Cc.nodes)) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let smP : Program _ Bool I boolBitEncoding := (projectSecond _ _).comp (projectSecond _ _)
  let valP := (W.queryPairProgram Ch ρ Cc).comp
    ((UP.fanout (constant I (prodBitEncoding NL OB) ([], none))).fanout preProgram)
  (selectByBool KB).comp (smP.fanout (valP.fanout (constant I KB 0)))

/-- Running `densProgram` computes the density entry. -/
theorem densProgram_run {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty V.spin P e)
    (Cc : R.PhysCodes) (U : List (Fin V.pieces)) (pre : List (Fin Cc.nodes)) (sm : Bool) :
    (W.densProgram Ch ρ Cc).run (U, (pre, sm)) =
      if sm then (W.queryPairProgram Ch ρ Cc).run ((U, ([], none)), pre) else 0 := by
  simp only [densProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, selectByBool_run]

/-! ### The cells and the density are the traces -/

open Classical in
/-- **The cell of a stored block is its gated trace** (Section 15): at positions in increasing order inside
the word, for a tree state without grows and its tree in preorder. -/
theorem cellProgram_eq_gatedTrace (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (Cc : R.PhysCodes) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (t : Expr R.signature [] w) (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (pos : List ℕ) (hpos : pos.Pairwise (· < ·))
    (hlt : ∀ q ∈ pos, q < U.length) (b : Fin V.blockCount) (pre : List (Fin Cc.nodes))
    (hpre : ∀ A, R.treeOf laws t ℓ = some A → pre = (R.physTreeOf laws Cc A.1 A.2).preorder) :
    (W.cellProgram Ch ρ Cc).run (b, (pos, (U, (pre, (R.treeOf laws t ℓ).isSome)))) =
      W.gatedTrace proj pass Ch ρ U (termOn laws U hw t ℓ) pos b := by
  rw [cellProgram_run]
  unfold gatedTrace
  have hrep := (R.treeOf_rep_flat laws ht ℓ).1
  cases hA : R.treeOf laws t ℓ with
  | none =>
    rw [hA] at hrep
    have h0 := placedTrace_eq_zero (W := W) (Ch := Ch) e U (termOn laws U hw t ℓ) (W.queryState proj pass Ch ρ U pos b)
      (atUnit_termOn_eq_zero U hw t ℓ hrep)
    simp only [Option.isSome_none, Bool.false_eq_true, and_false, ite_false, h0, ite_self]
  | some A =>
    rw [hA] at hrep
    simp only [Option.isSome_some, and_true]
    split_ifs with hg
    · obtain ⟨hpwt, haf, hlc⟩ := R.physTreeOf_facts laws hr Cc _ A.1 A.2 hrep
      have hts : ContourData.leafCount (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc A.1 A.2) + 1 =
          (typeCodes V (some b) pos U).length := by
        rw [hlc, length_typeCodes, ← hw, List.length_map]
      have hlen : pos.length ≤ sitesMax (qSites V) := by
        have h1 := congrArg List.length hg.1
        simp only [List.length_map] at h1
        rw [h1]
        exact length_le_sitesMax (qSites V) (some b)
      rw [queryPairProgram_run, hpre A hA]
      refine (R.contourPairProgram_run (R.physAlphabetId laws Cc) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
        _ hpwt haf _ hts).trans ?_
      exact (placedTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ Cc U pos b hpos hlt hg.1
        (fun p => (typeCodes V (some b) pos U).getD p (Fintype.equivFin _ none)) rfl
        (chainTypes_typeCodes (some b) pos U (hpos.imp Nat.ne_of_lt) hlen) hw t ℓ A.1 A.2 hrep).symm
    · rfl

/-- **The density cell is the trace of the cut density** (Section 15): for a tree state without grows and its
tree in preorder. -/
theorem densProgram_eq_densTrace (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (Cc : R.PhysCodes) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (t : Expr R.signature [] w) (ht : Bend.IsFlatTreeState t)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (pre : List (Fin Cc.nodes))
    (hpre : ∀ A, R.treeOf laws t ℓ = some A → pre = (R.physTreeOf laws Cc A.1 A.2).preorder) :
    (W.densProgram Ch ρ Cc).run (U, (pre, (R.treeOf laws t ℓ).isSome)) =
      densTrace laws rd e U (termOn laws U hw t ℓ) := by
  rw [densProgram_run]
  have hrep := (R.treeOf_rep_flat laws ht ℓ).1
  cases hA : R.treeOf laws t ℓ with
  | none =>
    rw [hA] at hrep
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact (densTrace_eq_zero hrb hri hra e U _ (atUnit_termOn_eq_zero U hw t ℓ hrep)).symm
  | some A =>
    rw [hA] at hrep
    simp only [Option.isSome_some, ite_true]
    obtain ⟨hpwt, haf, hlc⟩ := R.physTreeOf_facts laws hr Cc _ A.1 A.2 hrep
    have hts : ContourData.leafCount (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc A.1 A.2) + 1 =
        (typeCodes V none [] U).length := by
      rw [hlc, length_typeCodes, ← hw, List.length_map]
    rw [queryPairProgram_run, hpre A hA]
    refine (R.contourPairProgram_run (R.physAlphabetId laws Cc) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      _ hpwt haf _ hts).trans ?_
    exact (densTrace_eq_coefficient hr hW hC hR hrb hri hra snake ρ Cc U
      (fun p => (typeCodes V none [] U).getD p (Fintype.equivFin _ none)) rfl
      (chainTypes_typeCodes none [] U List.nodup_nil (Nat.zero_le _)) hw t ℓ A.1 A.2 hrep).symm

end WholeLifts

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
  (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)

open RecordDatum

/-- **The word of pieces and the positions of the vertices of a shaped input are printed** (Section 15): one
program reads them from the token word and the codes of the labels. -/
theorem exists_wordPosProgram {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ program : Program (List ExprToken × List (Fin d)) (List (Fin V.pieces) × List (List ℕ))
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (prodBitEncoding (listBitEncoding (finBitEncoding V.pieces))
          (listBitEncoding (listBitEncoding natBitEncoding))),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) =
            (V.pieceWordAt pa x, (treeVertices R.slotAct x.tree x.treeLabels).map TreeVertex.positions) := by
  classical
  obtain ⟨X, M, tb, hout, hact, hin, hT⟩ := TreeFold.exists_xtables (S := R.signature) code R.slotAct R.readerBound
    R.slotAct_large
  obtain ⟨Tw, M', tb', hinT, hmul, hone, hTw⟩ := TreeFold.exists_twtables (S := R.signature) code
  obtain ⟨pk, pv, hp⟩ := TreeFold.exists_pieceTable_record R pa
  obtain ⟨tk, tv, hbt⟩ := TreeFold.exists_blockTableX_words X.toFoldTables Tw code hout hmul hone
    (fun _ _ _ => (0 : Fin 1))
  obtain ⟨ck, cv, hbc⟩ := CapFold.exists_capBlockTable_words Tw code hinT (fun _ _ _ => (0 : Fin 1))
  let BL := listBitEncoding (prodBitEncoding (finBitEncoding 1) (listBitEncoding natBitEncoding))
  let pair := (PairFin.finPairProgram V.pieces 1).comp
    ((TreeFold.overlapTokProgram X hT Tw hTw pk pv tk tv ck cv (code 1).val).comp (PairFin.tokensLabelsProgram d))
  refine ⟨((projectFirst (listBitEncoding (finBitEncoding V.pieces)) (prodBitEncoding BL BL)).comp pair).fanout
    ((mapFramedList (projectSecond (finBitEncoding 1) (listBitEncoding natBitEncoding))).comp
      ((projectFirst BL BL).comp ((projectSecond (listBitEncoding (finBitEncoding V.pieces))
        (prodBitEncoding BL BL)).comp pair))), ?_⟩
  intro hr x z hdec
  have hz : List.ofFn z = Expr.encode code hr x.expr x.labels := by
    simpa using Expr.eq_encode_of_decode code hr x.expr (List.ofFn z) x.labels [] hdec
  have h1 : (TreeFold.overlapTokProgram X hT Tw hTw pk pv tk tv ck cv (code 1).val).run
      (x.expr.tokens, (Expr.encode code hr x.expr x.labels).map Fin.val) =
      ((V.pieceWordAt pa x).map Fin.val,
        ((treeBlockList R.slotAct (fun _ => (0 : Fin 1)) x.tree x.treeLabels).map fun b => (b.1.val, b.2),
          (capBlockListTw (fun _ => (0 : Fin 1)) x.caps x.capLabels).map fun b => (b.1.val, b.2))) :=
    TreeFold.overlapTokProgram_run X hT Tw hTw pk pv tk tv ck cv (code 1).val code hr hout hact hin hinT hmul hone
      (R.pieceOfTable pa) hp _ _ x.isTree x.isCaps x.labels (hbt _) (hbc _)
  have hpair : pair.run (x.expr.tokens, List.ofFn z) = (V.pieceWordAt pa x,
      (treeBlockList R.slotAct (fun _ => (0 : Fin 1)) x.tree x.treeLabels,
        capBlockListTw (fun _ => (0 : Fin 1)) x.caps x.capLabels)) := by
    simp only [pair, Program.comp_run, PairFin.tokensLabelsProgram_run, hz, h1]
    exact PairFin.finPairProgram_run V.pieces 1 _ _ _
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, mapFramedList_run, hpair,
    treeBlockList, List.map_map]
  rfl

end VerShared

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base}
  {pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces} {rd : R.PieceReaders V.base} {Ch :
      W.LocalCharts rd}

open SymPlGH.Evaluation.Odd.Phase (PTree)

/-- **The physical traces of the tree states are printed** (Theorem 15.20: its coordinates are computed in polynomial
time; Lemma 15.24): for every coding of the labels, one program reads, from the token word and the codes of the
labels, the word of pieces and the positions of the vertices, the tree `u` of the tree state, and for every vertex and
stored block the pairing of the contour trees of `u` for the block at the positions of the vertex, gated, and for the
density. -/
theorem tracesPrinted_of (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) : W.TracesPrinted proj pass pa Ch ρ := by
  classical
  intro d code
  obtain ⟨T, M₀, B, M, tb, hS, hT, hX, hact, hin⟩ := R.exists_printTables code
  obtain ⟨wp, hwp⟩ := V.exists_wordPosProgram pa code
  have hN := R.physCodes_nodes_pos code
  let Cc := R.physCodes code code.injective
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let ctxP : Program (List ExprToken × List (Fin d)) (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)) I
      (ctxBits V Cc.nodes) :=
    ((projectFirst _ _).comp wp).fanout ((TreePrint.uPreProgram T hT Cc.nodes hN).fanout (TreePrint.uSomeProgram T hT))
  let rowsP := (mapFramedList (W.rowProgram Ch ρ Cc)).comp
    ((attachRetainedToFramedList (listBitEncoding natBitEncoding) (ctxBits V Cc.nodes)).comp
      (((projectSecond _ _).comp wp).fanout ctxP))
  refine ⟨rowsP.fanout ((W.densProgram Ch ρ Cc).comp ctxP), fun hrd x z hw hdec => ?_⟩
  have hz0 : List.ofFn z = Expr.encode code hrd x.expr x.labels := by
    simpa using Expr.eq_encode_of_decode code hrd x.expr (List.ofFn z) x.labels [] hdec
  have hz : List.ofFn z = Expr.encode code hrd (Expr.comp x.tree x.caps) x.labels := hz0
  have hwx := hwp hrd x z hdec
  have hpre : ∀ A, R.treeOf laws x.tree x.treeLabels = some A →
      (TreePrint.uPreProgram T hT Cc.nodes hN).run (x.expr.tokens, List.ofFn z) =
        (R.physTreeOf laws Cc A.1 A.2).preorder := by
    intro A hA
    rw [hz, PTree.preorder_map]
    exact uPreProgram_run laws code hT hrd hS hN x.caps x.isTree x.labels A hA
  have hsm : (TreePrint.uSomeProgram T hT).run (x.expr.tokens, List.ofFn z) =
      (R.treeOf laws x.tree x.treeLabels).isSome := by
    rw [hz]
    exact uSomeProgram_run laws code hT hrd hS x.caps x.isTree x.labels
  have hctx : ctxP.run (x.expr.tokens, List.ofFn z) = (V.pieceWordAt pa x,
      ((TreePrint.uPreProgram T hT Cc.nodes hN).run (x.expr.tokens, List.ofFn z),
        (R.treeOf laws x.tree x.treeLabels).isSome)) := by
    simp only [ctxP, Program.fanout_run, Program.comp_run, projectFirst_run, hwx, hsm]
  simp only [rowsP, Program.comp_run, Program.fanout_run, projectSecond_run, hwx, hctx,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  refine Prod.ext ?_ ?_
  · unfold treeTraces
    refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    have hn : n < (treeVertices R.slotAct x.tree x.treeLabels).length := by simpa using h2
    have hvp : VerificationData.vertexPositions x.tree x.treeLabels n =
        (treeVertices R.slotAct x.tree x.treeLabels)[n].positions := by
      simp [VerificationData.vertexPositions, List.getElem?_eq_getElem hn]
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, rowProgram_run, hvp]
    refine List.map_congr_left fun b _ => ?_
    have hmem := List.getElem_mem hn
    exact cellProgram_eq_gatedTrace hr hW hC hR hrb hri hra snake ρ Cc (V.pieceWordAt pa x) hw
      x.tree x.isTree x.treeLabels _ (flatVertex_treeVertices R.slotAct x.isTree x.treeLabels _ hmem).2.2.2
      (fun q hq => by rw [← List.length_map (f := V.base), hw]; exact positions_lt x.isTree x.treeLabels _ hmem q hq)
          b _ hpre
  · exact densProgram_eq_densTrace hr hW hC hR hrb hri hra snake ρ Cc (V.pieceWordAt pa x) hw
      x.tree x.isTree x.treeLabels _ hpre

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
