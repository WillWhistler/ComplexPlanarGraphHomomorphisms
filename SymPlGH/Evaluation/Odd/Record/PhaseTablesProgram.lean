module

public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt
public import SymPlGH.Evaluation.Odd.Record.OverlapClosedAt

/-!
# The tables program of Step 4 at a member

Lemmas 15.21 and 15.24.

At a member `C` of the phase calculation with a realization `Rl` of the realization condition:

* `PhaseComp.Realizes.treeSpinor`, `capSpinor`, `pairOverlap`: the two products of block spinors of the pair of an
  input and their overlap `ψ_Q^* ψ_P`; `Realizes.pairOverlap_eq_overlapValue`: on a live word of pieces the overlap is
  the overlap of Lemma 15.21 of the raw pair.
* `PhaseComp.TuplesProgramAt`, `tuplesProgramAt`: two basis tuples at which the two products do not vanish when they
  do not vanish identically, as a program of the tree input ("a procedure that finds nonzero coordinates").
* `PhaseComp.ProductValuesProgramAt`, `productValuesProgramAt`: the coordinates of the two products at two tuples;
  `PhaseComp.OverlapProgramAt`, `overlapProgramAt`: the overlap, both as programs.
* `PhaseComp.CheckEntriesProgram`: the checking entries of the realized readings of the cut members at two tuples
  constant on the colour classes, as a program of the word of pieces, the colour codes and the tuples.
* `PhaseComp.CornerTablesProgramL`, `cornerTablesProgramL_of_tuples`: the compression of Steps 1–3 with its tuples
  printed, from the tuples program and the compression given the tuples.
* `PhaseComp.exists_tablesProgram`: **the tables program of Step 4**: at the tree input of a gated read input of the
  realization with a live word of pieces whose readers the member does not cut to zero, and both trees actual, the
  corner tables, the three checking lists at the printed tuples, the two coordinates and the overlap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits Block overlapValue sum_assignment_eq)
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum
open scoped BigOperators

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}
  {E : TreeEncoding P}

/-! ## The products of block spinors of an input -/

namespace Realizes

variable (Rl : C.Realizes P E)

/-- The first product of block spinors (`ψ_P`). -/
def treeSpinor (x : ShapedInput R) : WordIdx V.spin (Rl.pieceWord x) → P.L'.K := fun s =>
  listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 (wordIdxNats s)

/-- The second product of block spinors (`ψ_Q`). -/
def capSpinor (x : ShapedInput R) : WordIdx V.spin (Rl.pieceWord x) → P.L'.K := fun s =>
  listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 (wordIdxNats s)

/-- **The overlap** `ψ_Q^* ψ_P` of the two products. -/
def pairOverlap (x : ShapedInput R) : P.L'.K :=
  ∑ s, P.conj' (Rl.capSpinor x s) * Rl.treeSpinor x s

/-- **The overlap of the pair of an input is the overlap of Lemma 15.21** of its raw pair, when its word of pieces is
live at the member. -/
theorem pairOverlap_eq_overlapValue (x : ShapedInput R) (hx : P.dom x) (hl : C.LiveWord (Rl.pieceWord x)) :
    Rl.pairOverlap x = overlapValue P.spinors P.conj' (P.overlapInput x) := by
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x hx
  unfold pairOverlap treeSpinor capSpinor overlapValue
  simp only [← listProductValue_lettersOf]
  rw [sum_assignment_eq (P.overlapInput x).1 fun y =>
      P.conj' (listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 y) *
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 y]
  refine sum_wordIdx_eq (K := P.L'.K) (word := (P.overlapInput x).1) V.spin (Rl.pieceWord x)
    (by rw [hword, List.length_map]) (fun q h1 h2 => ?_) (fun y =>
      P.conj' (listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.2 y) *
        listProductValue P.spinors (P.overlapInput x).1 (P.overlapInput x).2.1 y)
  have e : (P.overlapInput x).1[q] = Rl.siteOf (Rl.pieceWord x)[q] := by
    simp only [hword, List.getElem_map]
  rw [e, Rl.spin_eq _ (hl _ (List.getElem_mem _))]

end Realizes

/-! ## The programs of the pair of an input -/

/-- **The checking tuples of the realization condition as a program** (Lemma 15.24: a procedure that finds nonzero
coordinates `(ψ_P)_x`, `(ψ_Q)_y`): from the tree input of a gated read shaped input whose word of pieces is live at
the member, two basis tuples of its word of pieces at which the two products of block spinors do not vanish, when they
do not vanish identically. -/
def TuplesProgramAt (Rl : C.Realizes P E) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ × List ℕ)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) (prodBitEncoding NL NL),
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → C.LiveWord (Rl.pieceWord x) →
      ∃ sx sy : WordIdx V.spin (Rl.pieceWord x),
        program.run (E.raw x) = (wordIdxNats sx, wordIdxNats sy) ∧
        ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
        ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0)

/-- **The checking tuples of the realization condition are computed** by placing the chosen nonzero
coordinates of the block spinors on
their blocks, the spin dimensions of the pieces being positive. -/
theorem tuplesProgramAt (Rl : C.Realizes P E) (hspin : ∀ a, 0 < V.spin a) : TuplesProgramAt Rl := by
  let BE := listBitEncoding (prodBitEncoding (finBitEncoding P.spinors.size) NL)
  let NodesE := listBitEncoding (finBitEncoding E.T.nodes)
  let PairE := rawProductPairBits P.sites P.spinors.size
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (RawProductPair P.sites P.spinors.size)
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) PairE :=
    (projectSecond NodesE PairE).comp (projectSecond NodesE (prodBitEncoding NodesE PairE))
  let blA := (projectFirst BE BE).comp ((projectSecond (listBitEncoding (finBitEncoding P.sites.types))
    (prodBitEncoding BE BE)).comp pairP)
  let blB := (projectSecond BE BE).comp ((projectSecond (listBitEncoding (finBitEncoding P.sites.types))
    (prodBitEncoding BE BE)).comp pairP)
  refine ⟨((ProductValues.tupleProgram P.spinors).comp blA).fanout ((ProductValues.tupleProgram P.spinors).comp blB),
    fun x _ _ hdx hl => ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x hdx
  have hwlen : (P.overlapInput x).1.length = (Rl.pieceWord x).length := by rw [hword, List.length_map]
  have hsite : ∀ q (hq : q < (P.overlapInput x).1.length),
      P.sites.spin (P.overlapInput x).1[q] = V.spin (Rl.pieceWord x)[q] := by
    intro q hq
    simp only [hword, List.getElem_map]
    exact Rl.spin_eq _ (hl _ (List.getElem_mem _))
  have hpos : ∀ q (hq : q < (P.overlapInput x).1.length), 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro q hq
    rw [hsite q hq]
    exact hspin _
  have htuple : ∀ blocks : List (Block P.spinors.size), Overlap.BlocksCover P.spinors (P.overlapInput x).1 blocks →
      ∃ s : WordIdx V.spin (Rl.pieceWord x), wordIdxNats s = ProductValues.tupleOf P.spinors blocks := by
    intro blocks hcov
    refine exists_wordIdx_of_list _ _ ?_ (fun q hq => ?_)
    · unfold ProductValues.tupleOf CheckTables.pullNat
      rw [List.length_map, List.length_range,
        ProductValues.length_positions_of_cover _ _ _ hcov, hwlen]
    · have hq' : q < (P.overlapInput x).1.length := by rw [hwlen]; exact hq
      obtain ⟨b, hb, hqb⟩ := List.mem_flatMap.mp ((hcov.2 q).mpr hq')
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hqb
      rw [ProductValues.tupleOf_getD _ _ _ hcov hpos b hb r hr]
      obtain ⟨hr', h⟩ := ProductValues.fit_get hcov.1 hb hr
      have hmem := ProductValues.nz_mem P.spinors b.1 (ProductValues.sites_pos_of_fit hcov.1 hpos hb)
      have hlen := ProductValues.length_of_mem_idxLists hmem
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hr')]
      have hlt := ProductValues.getElem_of_mem_idxLists hmem r (by rw [hlen]; exact hr') hr'
      rw [List.getElem?_eq_getElem hq'] at h
      rw [← Option.some.inj h, hsite _ hq'] at hlt
      exact hlt
  have hcovA := (P.overlapValid x).1
  have hcovB := (P.overlapValid x).2
  obtain ⟨sx, hsx⟩ := htuple _ hcovA
  obtain ⟨sy, hsy⟩ := htuple _ hcovB
  have hidx : ∀ (t : WordIdx V.spin (Rl.pieceWord x)) q (hq : q < (P.overlapInput x).1.length),
      (wordIdxNats t).getD q 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro t q hq
    rw [hsite q hq]
    exact getD_wordIdxNats_lt t q (by rw [← hwlen]; exact hq)
  refine ⟨sx, sy, ?_, fun ⟨s, hs⟩ => ?_, fun ⟨s, hs⟩ => ?_⟩
  · change ((ProductValues.tupleProgram P.spinors).run (pairP.run (E.raw x)).2.1,
      (ProductValues.tupleProgram P.spinors).run (pairP.run (E.raw x)).2.2) = _
    rw [hpair, ProductValues.tupleProgram_run, ProductValues.tupleProgram_run, hsx, hsy]
  · unfold Realizes.treeSpinor at hs ⊢
    rw [hsx]
    exact ProductValues.listProductValue_tupleOf_ne_zero _ _ _ hcovA hpos _ (hidx s) hs
  · unfold Realizes.capSpinor at hs ⊢
    rw [hsy]
    exact ProductValues.listProductValue_tupleOf_ne_zero _ _ _ hcovB hpos _ (hidx s) hs

/-- **The coordinates of the two block products** of the pair of every gated read shaped input whose word of pieces
is live at the member, at two basis tuples of its word of pieces, as a program of the raw pair and the two index lists
(Theorem 15.20 and Lemma 15.24). -/
def ProductValuesProgramAt (Rl : C.Realizes P E) : Prop :=
  ∃ program : Program (RawProductPair P.sites P.spinors.size × (List ℕ × List ℕ)) (P.L'.K × P.L'.K)
      (prodBitEncoding (rawProductPairBits P.sites P.spinors.size) (prodBitEncoding NL NL))
      (prodBitEncoding P.L'.toValueCodecPresentation.bitEncoding P.L'.toValueCodecPresentation.bitEncoding),
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → C.LiveWord (Rl.pieceWord x) →
      ∀ s s' : WordIdx V.spin (Rl.pieceWord x),
      program.run (P.overlapInput x, (wordIdxNats s, wordIdxNats s')) = (Rl.treeSpinor x s, Rl.capSpinor x s')

/-- **The coordinates of the two block products are a program** (Section 15): the coordinate of a product at a
tuple in range. -/
theorem productValuesProgramAt (Rl : C.Realizes P E) : ProductValuesProgramAt Rl := by
  refine ⟨ProductValues.pairValuesProgram P.spinors, fun x _ _ hdx hl s s' => ?_⟩
  have hword : (P.overlapInput x).1 = (Rl.pieceWord x).map Rl.siteOf := Rl.pair_word x hdx
  have hidx : ∀ (t : WordIdx V.spin (Rl.pieceWord x)) q (hq : q < (P.overlapInput x).1.length),
      (wordIdxNats t).getD q 0 < P.sites.spin (P.overlapInput x).1[q] := by
    intro t q hq
    have hq' : q < (Rl.pieceWord x).length := by simpa [hword] using hq
    have h1 : (P.overlapInput x).1[q] = Rl.siteOf (Rl.pieceWord x)[q] := by
      simp only [hword, List.getElem_map]
    rw [h1, Rl.spin_eq _ (hl _ (List.getElem_mem _))]
    exact getD_wordIdxNats_lt t q hq'
  rw [ProductValues.pairValuesProgram_run,
    ProductValues.valueProgram_run _ _ _ _ (P.overlapValid x).1.1 (hidx s),
    ProductValues.valueProgram_run _ _ _ _ (P.overlapValid x).2.1 (hidx s')]
  rfl

/-- **The overlap of the two block products** (Lemma 15.21 at the pairs of the realization): a program of the raw pair
returning `ψ_Q^* ψ_P` at every gated read shaped input whose word of pieces is live at the member. -/
def OverlapProgramAt (Rl : C.Realizes P E) : Prop :=
  ∃ program : Program (RawProductPair P.sites P.spinors.size) P.L'.K
      (rawProductPairBits P.sites P.spinors.size) P.L'.toValueCodecPresentation.bitEncoding,
    ∀ x : ShapedInput R, x.gate → x.IsRead → P.dom x → C.LiveWord (Rl.pieceWord x) →
      program.run (P.overlapInput x) = Rl.pairOverlap x

/-- **The overlap of the pairs of the realization is a program** (Lemmas 15.21 and 15.24). -/
theorem overlapProgramAt (Rl : C.Realizes P E) : OverlapProgramAt Rl := by
  obtain ⟨op⟩ := Overlap.overlapPartExists P.conj' P.collection P.spinors P.spinorsActual
  obtain ⟨work, -, hwork⟩ := Program.exists_guardedCertifiedProgram (ProductValues.validProgram P.spinors)
    (fun raw h => (ProductValues.validProgram_run P.spinors raw).mp h)
    (fun raw v => v = overlapValue P.spinors P.conj' raw)
    (fun _ => ⟨op.program, fun inst => op.correct inst⟩)
  refine ⟨(optionGetD P.L'.toValueCodecPresentation.bitEncoding 0).comp work, fun x _ _ hdx hl => ?_⟩
  obtain ⟨y, hy, hyv⟩ := hwork (P.overlapInput x)
    ((ProductValues.validProgram_run P.spinors _).mpr (P.overlapValid x))
  change (work.run (P.overlapInput x)).getD 0 = _
  rw [hy, Option.getD_some, hyv, Rl.pairOverlap_eq_overlapValue x hdx hl]

/-! ## The checking entries and the compression with its tuples -/

/-- **The checking entries of the cut members, as a program** (Lemma 15.24): from the word of pieces,
the colour codes and two basis tuples constant on the classes of the colour class map, the checking entries at the two
tuples of the realized readings of the cut members `ms`, on a live word and for every corner projection of the colour
class map. -/
def CheckEntriesProgram (Rl : C.Realizes P E) (ms : CutMembersFn C) : Prop :=
  ∃ chk : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List P.L'.K)
      (prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding NL NL)))
      (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
    ∀ (U : List (Fin V.pieces)) (sx sy s s' : WordIdx V.spin U) (D : C.NMor [] U), C.LiveWord U →
      D.ω = V.opCoords U (V.classAverageOp U (V.colourOf U sx sy)) →
      (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s i).val = (V.wordFun U s j).val) →
      (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) →
        chk.run (U.map Fin.val, (List.ofFn fun i => V.colourCode (V.colourOf U sx sy i),
            (wordIdxNats s, wordIdxNats s'))) =
          (ms U (V.colourOf U sx sy) D).map fun m => chkAt s s' (Rl.realization.omega' [] U m)

/-- **The compression of Lemma 15.24 with its tuples** at the member: one program from the tree input of a gated
shaped input of the realization read at every position, whose word of pieces is live at the member with its readers
not cut to zero there and whose tree and cup tree are both actual, to the compressed corner tables of its word of
pieces in a chart over the record field, two checking tuples at which the two products do not vanish when they do not
vanish identically, the word of pieces and the codes of the colour class map, for a corner projection of the colour
class map. -/
def CornerTablesProgramL (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) : Prop :=
  ∃ program : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size)
      ((((List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)) × (List ℕ × List ℕ)) ×
        (List ℕ × List ℕ))
      (physTreeInputBits (F := E.frame) E.T P.spinors.size) (cornerTablesBitsL P),
    ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hin : Rl.inputs x, C.LiveWord (Rl.pieceWord x) →
      ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0 →
      (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
      ∃ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (D : C.NMor [] (Rl.pieceWord x)),
        (program.run (E.raw x)).1.2 = (wordIdxNats sx, wordIdxNats sy) ∧
        (program.run (E.raw x)).2 = ((Rl.pieceWord x).map Fin.val,
          List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i)) ∧
        ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
        ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0) ∧
        D.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
        CornerTablesAtL Rl.realization (Rl.pieceWord x) D (ms (Rl.pieceWord x) (V.colourOf _ sx sy) D)
          (cornerCut D (Rl.treeState x)).1 (cornerCut D (Rl.capState x)).1
          (fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) D (blockIdem α))
          (program.run (E.raw x)).1.1

/-- **The compression with its tuples, from the tuples program and the compression given the tuples.** -/
theorem cornerTablesProgramL_of_tuples (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (htup : TuplesProgramAt Rl)
    (htab : CornerTablesFromTuples Rl ms blockIdem) : CornerTablesProgramL Rl ms blockIdem := by
  obtain ⟨tup, htupr⟩ := htup
  obtain ⟨T, hT⟩ := htab
  let RawB := physTreeInputBits (F := E.frame) E.T P.spinors.size
  let tabs := T.comp ((Program.identity RawB).fanout tup)
  refine ⟨(((projectFirst (tabBits P) (prodBitEncoding NL NL)).comp tabs).fanout tup).fanout
      ((projectSecond (tabBits P) (prodBitEncoding NL NL)).comp tabs), fun x hx hr hin hl hΘ hact => ?_⟩
  obtain ⟨sx, sy, hrun, hnx, hny⟩ := htupr x hx hr (Rl.inputs_dom x hin) hl
  obtain ⟨D, hcodes, hD, hcorner⟩ := hT x hx hr hin hl hΘ hact sx sy
  have htabs : tabs.run (E.raw x) = T.run (E.raw x, (wordIdxNats sx, wordIdxNats sy)) := by
    change T.run (E.raw x, tup.run (E.raw x)) = _
    rw [hrun]
  refine ⟨sx, sy, D, ?_, ?_, hnx, hny, hD, ?_⟩
  · change tup.run (E.raw x) = _
    exact hrun
  · change (tabs.run (E.raw x)).2 = _
    rw [htabs, hcodes]
  · change CornerTablesAtL _ _ _ _ _ _ _ (tabs.run (E.raw x)).1
    rw [htabs]
    exact hcorner

/-! ## The tables program -/

/-- **The tables program of the linear equations exists** at the member (Lemma 15.24), from the compression with
its tuples, the coordinates program, the overlap program and the checking entries program: its value at the tree input
of a gated read shaped input of the realization with a live word of pieces whose readers the member does not cut to
zero, and both trees actual, is the corner tables, the three checking lists of the cut members at the printed tuples,
the two coordinates and the overlap. -/
theorem exists_tablesProgram (Rl : C.Realizes P E) (ms : CutMembersFn C) {a' : ℕ}
    (blockIdem : Fin (a' + 1) → R.Reg → L.K) (hcorner : CornerTablesProgramL Rl ms blockIdem)
    (hcoord : ProductValuesProgramAt Rl) (hov : OverlapProgramAt Rl) (hchk : CheckEntriesProgram Rl ms) :
    ∃ tables : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (Phase.Solve.Tables P.L'.K)
        (physTreeInputBits (F := E.frame) E.T P.spinors.size)
        (Phase.Solve.tablesBits P.L'.toValueCodecPresentation),
      ∀ x : ShapedInput R, x.gate → x.IsRead → ∀ hin : Rl.inputs x, C.LiveWord (Rl.pieceWord x) →
        ocut R C.comp (readerWord laws V.reader (Rl.pieceWord x)) ≠ 0 →
        (R.treeOf laws x.tree x.treeLabels).isSome ∧ (R.cupTreeOf laws x.caps x.capLabels).isSome →
        ∃ (sx sy : WordIdx V.spin (Rl.pieceWord x)) (Dst : C.NMor [] (Rl.pieceWord x))
          (tab : (List (List P.L'.K) × List (List P.L'.K)) × (List P.L'.K × List P.L'.K)),
          ((∃ s, Rl.treeSpinor x s ≠ 0) → Rl.treeSpinor x sx ≠ 0) ∧
          ((∃ s, Rl.capSpinor x s ≠ 0) → Rl.capSpinor x sy ≠ 0) ∧
          Dst.ω = V.opCoords _ (V.classAverageOp _ (V.colourOf (Rl.pieceWord x) sx sy)) ∧
          CornerTablesAtL Rl.realization (Rl.pieceWord x) Dst (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst)
            (cornerCut Dst (Rl.treeState x)).1 (cornerCut Dst (Rl.capState x)).1
            (fun α => C.cornerBlockComponent x (Rl.pieceWord x) (Rl.input_base hin) Dst (blockIdem α)) tab ∧
          tables.run (E.raw x) = (tab.1, (tab.2,
            (((ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
                chkAt sx sx (Rl.realization.omega' [] _ m),
              ((ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
                  chkAt sy sy (Rl.realization.omega' [] _ m),
                (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
                  chkAt sx sy (Rl.realization.omega' [] _ m))),
              (Rl.treeSpinor x sx, (Rl.capSpinor x sy, Rl.pairOverlap x))))) := by
  obtain ⟨corner, hcp⟩ := hcorner
  obtain ⟨coord, hco⟩ := hcoord
  obtain ⟨ovp, hovp⟩ := hov
  obtain ⟨chk, hchk⟩ := hchk
  let KB := P.L'.toValueCodecPresentation.bitEncoding
  let KL := listBitEncoding KB
  let KLL := listBitEncoding KL
  let tabB := prodBitEncoding (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)
  let SB := prodBitEncoding NL NL
  let RawB := physTreeInputBits (F := E.frame) E.T P.spinors.size
  let PairB := rawProductPairBits P.sites P.spinors.size
  let tabP := (projectFirst tabB SB).comp ((projectFirst (prodBitEncoding tabB SB) SB).comp corner)
  let sxyP := (projectSecond tabB SB).comp ((projectFirst (prodBitEncoding tabB SB) SB).comp corner)
  let ucP := (projectSecond (prodBitEncoding tabB SB) SB).comp corner
  let sxP := (projectFirst NL NL).comp sxyP
  let syP := (projectSecond NL NL).comp sxyP
  let uP := (projectFirst NL NL).comp ucP
  let cP := (projectSecond NL NL).comp ucP
  let pairP : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (RawProductPair P.sites P.spinors.size)
      RawB PairB :=
    (projectSecond (listBitEncoding (finBitEncoding E.T.nodes)) PairB).comp
      (projectSecond (listBitEncoding (finBitEncoding E.T.nodes))
        (prodBitEncoding (listBitEncoding (finBitEncoding E.T.nodes)) PairB))
  let chkAtP := fun (sP s'P : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ) RawB NL) =>
    chk.comp (uP.fanout (cP.fanout (sP.fanout s'P)))
  let coordP := coord.comp (pairP.fanout (sxP.fanout syP))
  let ψP := (projectFirst KB KB).comp coordP
  let ψQ := (projectSecond KB KB).comp coordP
  let ovP := ovp.comp pairP
  let tables := ((projectFirst (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)).comp tabP).fanout
    (((projectSecond (prodBitEncoding KLL KLL) (prodBitEncoding KL KL)).comp tabP).fanout
      (((chkAtP sxP sxP).fanout ((chkAtP syP syP).fanout (chkAtP sxP syP))).fanout
        (ψP.fanout (ψQ.fanout ovP))))
  refine ⟨tables, fun x hx hr hin hl hΘ hact => ?_⟩
  obtain ⟨sx, sy, Dst, hs, huc, hnx, hny, hD, htab⟩ := hcp x hx hr hin hl hΘ hact
  refine ⟨sx, sy, Dst, (corner.run (E.raw x)).1.1, hnx, hny, hD, htab, ?_⟩
  have hpair : pairP.run (E.raw x) = P.overlapInput x := E.raw_pair x
  have hsx : sxP.run (E.raw x) = wordIdxNats sx := congrArg Prod.fst hs
  have hsy : syP.run (E.raw x) = wordIdxNats sy := congrArg Prod.snd hs
  have hu : uP.run (E.raw x) = (Rl.pieceWord x).map Fin.val := congrArg Prod.fst huc
  have hc : cP.run (E.raw x) = List.ofFn fun i => V.colourCode (V.colourOf (Rl.pieceWord x) sx sy i) :=
    congrArg Prod.snd huc
  have hchkAt : ∀ (sP s'P : Program (PhysTreeInput (F := E.frame) E.T P.spinors.size) (List ℕ) RawB NL)
      (s s' : WordIdx V.spin (Rl.pieceWord x)),
      (∀ i j, V.colourOf _ sx sy i = V.colourOf _ sx sy j →
        (V.wordFun (Rl.pieceWord x) s i).val = (V.wordFun (Rl.pieceWord x) s j).val) →
      (∀ i j, V.colourOf _ sx sy i = V.colourOf _ sx sy j →
        (V.wordFun (Rl.pieceWord x) s' i).val = (V.wordFun (Rl.pieceWord x) s' j).val) →
      sP.run (E.raw x) = wordIdxNats s → s'P.run (E.raw x) = wordIdxNats s' →
      (chkAtP sP s'P).run (E.raw x) = (ms (Rl.pieceWord x) (V.colourOf _ sx sy) Dst).map fun m =>
        chkAt s s' (Rl.realization.omega' [] _ m) := by
    intro sP s'P s s' hs hs' h1 h2
    change chk.run (uP.run (E.raw x), (cP.run (E.raw x), (sP.run (E.raw x), s'P.run (E.raw x)))) = _
    rw [hu, hc, h1, h2]
    exact hchk (Rl.pieceWord x) sx sy s s' Dst hl hD hs hs'
  have hcx : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (V.wordFun (Rl.pieceWord x) sx i).val = (V.wordFun (Rl.pieceWord x) sx j).val := fun i j h =>
    (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.1
  have hcy : ∀ i j, V.colourOf (Rl.pieceWord x) sx sy i = V.colourOf (Rl.pieceWord x) sx sy j →
      (V.wordFun (Rl.pieceWord x) sy i).val = (V.wordFun (Rl.pieceWord x) sy j).val := fun i j h =>
    (V.colourOf_const (Rl.pieceWord x) sx sy i j h).2.2
  have hcoordr : coordP.run (E.raw x) = (Rl.treeSpinor x sx, Rl.capSpinor x sy) := by
    change coord.run (pairP.run (E.raw x), (sxP.run (E.raw x), syP.run (E.raw x))) = _
    rw [hpair, hsx, hsy, hco x hx hr (Rl.inputs_dom x hin) hl sx sy]
  change ((corner.run (E.raw x)).1.1.1, ((corner.run (E.raw x)).1.1.2,
    (((chkAtP sxP sxP).run (E.raw x), ((chkAtP syP syP).run (E.raw x), (chkAtP sxP syP).run (E.raw x))),
      ((coordP.run (E.raw x)).1, ((coordP.run (E.raw x)).2, ovp.run (pairP.run (E.raw x))))))) = _
  rw [hchkAt sxP sxP sx sx hcx hcx hsx hsx, hchkAt syP syP sy sy hcy hcy hsy hsy,
    hchkAt sxP syP sx sy hcx hcy hsx hsy, hcoordr, hpair, hovp x hx hr (Rl.inputs_dom x hin) hl]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
