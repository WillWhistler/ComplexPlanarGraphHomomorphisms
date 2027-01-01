module

public import SymPlGH.Paper.Section15TableClauses
public import SymPlGH.Paper.Section15EdgeScaling
public import SymPlGH.Paper.OddWeightEveryInstanceScale
public import SymPlGH.Paper.Section15EdgeCouponCount

/-!
# The odd record evaluation at the named expansion (Lemmas 15.7, 15.18, 15.19)

The evaluation of Lemma 15.19 is built at the record frame of a cell (`RNatCell.exists_rnatFrameFacts`): its record
field, datum and root are those of the resolved charged datum `X` of the frame, with its extended readers, and its
compilation is the compilation `X.rnatCompilationSys` of the expansion of Lemma 15.7 along the contour program
(`ExpansionPin`). The root of `X` is read as `1`: the edge coupons of `X` are the matrix itself, and the printed
normalised edge `C̃ = C/√n` is taken up by the factor `√n` of the field (`RNatFrameFacts.sqrts`).

* `compiledChoiceOpenInputs`: the inputs of the odd record evaluation at the support pairs;
* `ExpansionPin`, `lemma_15_19_named`: the evaluation of Lemma 15.19 at the named expansion, with its clauses and
  tables;
* `invScaleProgram`, `invScaleProgram_run`: the factor `√n^{-|E|}` of every instance, in polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Paper.Section15
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core
open SymPlGH.Even.Record (pointReaders)

open SymPlGH.Assembly.OuterJoin SymPlGH.Assembly.Final in
/-- **The inputs of the odd record evaluation at the support pairs** (Section 15): the codes of the cells, the parts
of the complete entries and the cap tests. -/
theorem compiledChoiceOpenInputs : CompiledChoiceOpenInputs :=
  ⟨(cellCodesPartsOf jCutDataEvery
      (cellsJBinderOf jCutDataEvery cellsJWholeDiag (cellsJBaseCrossLaws jCutDataEvery)
        (cells_j_legs_words_base jCutDataEvery)
        (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag)
        (cellsJLegsLam jCutDataEvery cellsJWholeDiag
          (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag))
        cellsJLegs_placeAction
        (fun C hs finite roots pair _ _ S cell L =>
          cell.jScaledPieceCountsAt_of_frames L
            (cells_j_legs_words_diag jCutDataEvery cellsJWholeDiag C hs finite roots
            pair S cell) _ (cellsJFrameCounts C hs finite roots pair S cell L))
        (fun C hs finite roots pair _ _ S cell L =>
          cellsJReadersSelector C hs finite roots pair S cell L))).rnatCodesAtCells,
     rnatEntry_of_bentCellsMemClosed (fun h => rnatEntry_route_class h) rnatBentCellsMem,
     rnatCapTests_of_classFrames (rnatCapClassFramesAt_of_cellsMem rnatBentCellsMem)⟩

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}

/-- **The evaluation is read at the named expansion**: at the charged support data `S` of the pair, a cell with codes
of the verification component, and the resolved charged datum `X` of a record frame of the cell with extended readers
`Ex`, the record field, embedding, datum and root of `E` are those of `X`, its compilation is the compilation
`X.rnatCompilationSys` of the expansion of Lemma 15.7 along the contour program, and the root of `X` reads as `1`. -/
def ExpansionPin (C : FramedCyclicPresentation D (2 ^ s)) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (E : OddRecordEvaluation D (2 ^ s)) : Prop :=
  haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  ∃ (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) (N : FrobNewCodes S)
    (Np : N.Placement) (_ : RNatCodes cell Np) (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (Ex : X.ExtendedReaders),
    E.L = X.L ∧ HEq E.ι X.ι ∧ HEq E.datum (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum ∧
      HEq E.root X.root ∧
      HEq E.compilation (X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).toRecordCompilation ∧
      X.L.complexEmbedding X.root = 1

/-- **The edge coupons of the evaluation** (Lemmas 15.7, 15.18): at a record frame of a cell with the resolved charged
datum `X` and extended readers `Ex`, the datum of `E` is that of `X`, the set `K` is the set of the edge coupons of the
compilation of `X` (`RNatEdgeCoupon`), whose matrices are the block of the weighted matrix `C` read on the expanded
words (`RNatEdgeMatrices`), and the edge maps have the inverse root `1`; scaling them by `r⁻¹` gives `C/r`. -/
def EdgeCouponPin (C : FramedCyclicPresentation D (2 ^ s)) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (E : OddRecordEvaluation D (2 ^ s)) (K : Fin E.datum.signature.coupons → Prop) : Prop :=
  haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  ∃ (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite) (N : FrobNewCodes S)
    (Np : N.Placement) (_ : RNatCodes cell Np) (Cd : N.family.Coords) (k' : ℕ) (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (Ex : X.ExtendedReaders),
    HEq E.datum (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum ∧
      HEq K (X.RNatEdgeCoupon Ex.srt Ex.rs Ex.readerL Ex.readerLaws) ∧
      X.RNatEdgeMatrices Ex.srt Ex.rs Ex.readerL Ex.readerLaws ∧ X.scalarTable.invRoot = 1

/-- **Lemmas 15.18 and 15.19 at the named expansion**: for every two-power cyclic presentation of entry period
`2^s`, `s ≥ 2`, of finite raw type with conjugation roots, and every support pair with flat normalizations, the odd
record evaluation `E` of Lemma 15.19 (`FamilyClauses`), with the tables of Lemma 15.18 (`TableClauses`), is read at
the named expansion (`ExpansionPin`); its root reads as `1`, its field contains `√n`, `n` the order of the matrix, and
the expression of every context has one edge coupon for each edge (Lemma 15.7), for a set `K` of coupons. -/
theorem lemma_15_19_named (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s)))
    (_left : pair.left.FlatSupportResources) (_right : pair.right.FlatSupportResources) :
    ∃ (E : OddRecordEvaluation D (2 ^ s)) (CL : RecordCodeLegs E.datum E.laws E.q),
      FamilyClauses E CL ∧ TableClauses E ∧ ExpansionPin C finite pair E ∧
      E.L.complexEmbedding E.root = 1 ∧
      (∃ r : E.L.K, E.L.complexEmbedding r = SymPlGH.CopyPartition.balancedCopyScale p) ∧
      ∃ (K : Fin E.datum.signature.coupons → Prop) (_ : DecidablePred K),
        (∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c) ∧ EdgeCouponPin C finite pair E K := by
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  have H := compiledChoiceOpenInputs
  obtain ⟨S⟩ := nonempty_chargedSupportInputs D (2 ^ s) C finite roots pair
  obtain ⟨cell, N, Np, hN⟩ := rnatPlacement_of_codesAtCells H.codes C hs finite roots pair S
  obtain ⟨Cd, k', R', X, Ex, q', CL, PF, hF⟩ := cell.exists_rnatFrameFacts hN
  have hsnake := X.fusedBend_snakeSys Ex.srt Ex.rs Ex.readerL
  have parts := H.entry C hs finite roots pair S cell N Np hN R' X Ex CL PF hF
  have hprog := H.capTests C hs finite roots pair S cell N Np hN R' X Ex CL PF hF
  obtain ⟨A, Sadj, hgood⟩ := X.rnatAdjointsAtSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws
  have hself := RecordDatum.star_eq_of_centralIdem (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws
    (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws.root_central
    (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws.root_idem
  have hb := X.fusedBend_standardBendsSys Ex.srt Ex.rs Ex.readerL
  have hpiv := X.fusedBend_pivotalBends'Sys Ex.srt Ex.rs Ex.readerL
  have hcaps := X.rnatCompilation_naturalSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws
  have hletter := X.rnatCompilation_letterCapsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws
  have hq := hF.pos
  have hRS : (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum.RootScalarAt
      (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws := hF.rootScalar
  have hfin := planarFamily_rays_finite_of_physical hF.closure hF.top hF.rays (q' * q')
  have horder := capOrderPrograms_of_compilation (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws) hq CL hfin
    hsnake hb hpiv hRS hself Sadj (X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws) hcaps hgood
  obtain ⟨witness, sound⟩ := blockSupport_of_capTestPhys (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws)
    hq CL hfin hRS hself hsnake hb hpiv Sadj (X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws) hcaps hgood
    hprog horder
  obtain ⟨Ep⟩ := recordReadEntryProgramOn_of_labelParts (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).code
    parts
  have hC : ∀ x, ∀ y : ShapedInput (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum,
      y.expr = (X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).expr x →
      (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum.LetterCapInput
        (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws y := fun x y hy => by
    obtain ⟨_, _, _, h₁, hl⟩ := hletter x
    obtain ⟨_, _, _, h₂, hn⟩ := hcaps x
    exact (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).datum.letterCapInput_of_expr_eq
      (X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws).laws (hy.trans h₁) hl (hy.trans h₂) hn
  let I := X.fusedInputsSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws
  let Cm := X.rnatCompilationSys Ex.srt Ex.rs Ex.readerL Ex.readerLaws
  let E : OddRecordEvaluation D (2 ^ s) :=
    oddRecordEvaluationOfReadPrograms I.ι I.datum I.laws I.root Cm I.hd I.code I.hr Ep hC
      (CL.legKinds I.code I.hr hq) (planarFamily I.datum I.laws CL)
      hfin (fun x => record_mem_planarFamily I.datum I.laws CL I.code I.hr (Cm.expr x)) witness sound
  obtain ⟨r, hr⟩ := hF.sqrts p le_rfl
  refine ⟨E, CL, ⟨rfl, hfin, fun k => planarFamily_rays_finite_of_physical hF.closure hF.top hF.rays k,
    everyInstance_member E, A, fun x => ⟨hgood x, fun j hj => ⟨?_, ?_⟩⟩⟩,
    ⟨fun c => Cm.value_eq c, fun c => hcaps c, fun c => hletter c,
    fun x h => everyInstanceTable_of_admitted E x h, fun x h => everyInstanceTable_of_not_admitted E x h,
    everyInstance_value E, fun x z hz j => everyInstanceTable_gate E x z hz j⟩,
    ⟨S, cell, N, Np, hN, Cd, k', R', X, Ex, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, hF.root⟩, hF.root, ⟨r, hr⟩,
    X.RNatEdgeCoupon Ex.srt Ex.rs Ex.readerL Ex.readerLaws, X.decRNatEdgeCoupon Ex.srt Ex.rs Ex.readerL Ex.readerLaws,
    fun c => X.rnatCompilationSys_edgeCount Ex.srt Ex.rs Ex.readerL Ex.readerLaws c,
    S, cell, N, Np, hN, Cd, k', R', X, Ex, HEq.rfl, HEq.rfl, X.rnatEdgeMatrices Ex.srt Ex.rs Ex.readerL Ex.readerLaws,
    X.scalarTable_invRoot_eq_one (X.L.complexEmbedding.injective (by rw [hF.root, map_one]))⟩
  · obtain ⟨f, hf, hfe⟩ := RecordDatum.norms_capMLoc A hRS hself Sadj (Cm.readShape x) (hgood x) hj
    exact ⟨f, eq_zero_or_mem_scaled_of_withZero _ hf, hfe⟩
  · obtain ⟨k, hk, hke⟩ := RecordDatum.kernels_capK0Loc I.code I.hr CL hsnake hb hpiv hRS hself Sadj
      (Cm.readShape x) (hgood x) hj
    exact ⟨k, eq_zero_or_mem_scaled_of_withZero _ hk, hke⟩

variable {period : ℕ} (E : OddRecordEvaluation D period)

/-- **The program of the factor `√n^{-|E|}`** at a number `r` of the record field: one factor `r⁻¹` for each edge. -/
def invScaleProgram (r : E.L.K) : Program (Instance E) E.L.K (instanceBits E) (fieldBits E.L) :=
  let C := E.L.toValueCodecPresentation
  let base := constant (instanceBits E) C.bitEncoding r⁻¹
  let markers := unaryMarkers.comp (GraphCode.edgeLengthProgram.comp (graphCodeProgram E))
  C.fieldPowerMarkersProgram.comp (base.fanout markers)

/-- The program returns `(r ^ |E|)⁻¹`. -/
theorem invScaleProgram_run (r : E.L.K) (x : Instance E) :
    (invScaleProgram E r).run x = (r ^ instanceEdges E x)⁻¹ := by
  change E.L.toValueCodecPresentation.fieldPowerMarkersProgram.run
    (r⁻¹, List.replicate (GraphCode.edgeLengthProgram.run ((graphCodeProgram E).run x)) ()) = _
  refine (SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run
    (P := E.L.toValueCodecPresentation) r⁻¹ _).trans ?_
  rw [List.length_replicate, GraphCode.edgeLengthProgram_run, graphCodeProgram_run]
  exact inv_pow r _

end SymPlGH.Paper.OddWeightEveryInstance

namespace SymPlGH.Paper.OddWeightEveryInstance

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open SymPlGH.TwoSorted OddWeightEveryInstanceEntries

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  (E : OddRecordEvaluation D period)

/-- **The table `F` at the normalised edge** (Lemma 15.18): at a number `r` of the record field read as `√n`, the
table of every instance divided by `r` once for each edge, `F(z) = r^{-|E|} F₁(z)`, `F₁` the table of the evaluation
read with the edge `C` itself. -/
def printedTable (r : E.L.K) (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d) : E.L.K :=
  (r ^ instanceEdges E x)⁻¹ * everyInstanceTable E x z

/-- **Lemma 15.18 (the value) at the normalised edge**: when the root of the evaluation is `1`, for every instance
`Z(G) = √n^{|E|} ∑_z F(z)`, at every nonzero `r` read as `√n`. -/
theorem printedTable_value (hroot : E.root = 1) (r : E.L.K) (hr : r ≠ 0) (x : Instance E) :
    instanceValue E x = r ^ instanceEdges E x * ∑ z, printedTable E r x z := by
  rw [everyInstance_value E x, hroot, one_pow, one_mul]
  simp only [printedTable, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr), one_mul]

/-- **Lemma 15.18 (the gate) at the normalised edge**: `F(z) = 0` unless every label of `z` belongs to its sort. -/
theorem printedTable_gate (r : E.L.K) (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d)
    (hz : printedTable E r x z ≠ 0) (j : Fin (everyInstanceArity E x)) :
    ∃ b, E.decode (everyInstanceKind E x j) (z j) = some b :=
  everyInstanceTable_gate E x z (fun h => hz (by rw [printedTable, h, mul_zero])) j

/-- **The program of the entries of the table at the normalised edge** (Lemma 15.24): the entry program of the
evaluation, multiplied by the factor `r^{-|E|}` of the instance. -/
def printedEntryProgram (r : E.L.K) : Program (Instance E × List (Fin E.d)) E.L.K (queryBits E) (fieldBits E.L) :=
  (SymPlGH.Statement.Presentation.multiplicationProgram E.L.toValueCodecPresentation).comp
    (((invScaleProgram E r).comp (projectFirst (instanceBits E) (LB E))).fanout (entryProgram E))

/-- **Lemma 15.24 at the normalised edge**: the program returns `F(z)` for every instance and complete labelling. -/
theorem printedEntryProgram_run (r : E.L.K) (x : Instance E) (z : Fin (everyInstanceArity E x) → Fin E.d) :
    (printedEntryProgram E r).run (x, List.ofFn z) = printedTable E r x z := by
  change (invScaleProgram E r).run x * (entryProgram E).run (x, List.ofFn z) = _
  rw [invScaleProgram_run, entryProgram_run]
  rfl

/-- **Lemma 15.24 at the normalised edge, in polynomial time.** -/
theorem printedEntryProgram_polytime (r : E.L.K) :
    PolytimeComputable (queryBits E) (fieldBits E.L) (printedEntryProgram E r).run :=
  (printedEntryProgram E r).polytime

/-- **The record at the normalised edge coupons** (Lemma 15.18, printed): the record on tuples of the expression of a
context, read with the matrices of the coupons of `K` (the edge coupons) divided by `r`, i.e. with the edge
`C̃ = C/√n` in place of `C`, `F(z) = h(c(z)^* t(z))`. -/
def cnormRecord (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (c : OddContext D period E.ι) : (Fin (compiledArity E.compilation c) → Fin E.d) → E.L.K :=
  Expr.tupleRecord E.code (fun ℓ => Expr.record (E.datum.regAlgebra E.laws) E.datum.letterDim
    (E.datum.refPassage E.laws) (Expr.scaleCoupons K r⁻¹ E.datum.signatureMat) E.datum.resolution
    E.datum.readerCount E.datum.wordReader E.datum.comul E.datum.root E.datum.reading (E.compilation.expr c) ℓ)

/-- **The record at the normalised edge coupons is `r^{-m}` times the record**, `m` the number of edge coupons. -/
theorem cnormRecord_eq (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (c : OddContext D period E.ι) (z : Fin (compiledArity E.compilation c) → Fin E.d) :
    cnormRecord E K r c z =
      r⁻¹ ^ Expr.couponCountOf K (E.compilation.expr c) * compiledRecord E.compilation E.laws E.code c z := by
  unfold cnormRecord compiledRecord Expr.tupleRecord RecordDatum.recordOf
  split
  · exact Expr.record_scaleCoupons _ _ _ _ _ _ _ _ _ _ K r⁻¹ _ _
  · rw [mul_zero]

/-- **The printed table at an admitted context** (Lemma 15.18): when the edge coupons `K` of the expression of every
context number its edges, the record at the normalised edge coupons is `r^{-|E|}` times the record. -/
theorem cnormRecord_eq_of_count (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (hcount : ∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c)
    (c : OddContext D period E.ι) (z : Fin (compiledArity E.compilation c) → Fin E.d) :
    cnormRecord E K r c z = (r ^ edgeCount c)⁻¹ * compiledRecord E.compilation E.laws E.code c z := by
  rw [cnormRecord_eq, hcount, inv_pow]

/-- **The table at the normalised edge is the record at the normalised edge coupons** (Lemma 15.18, as printed): when
the coupons `K` of the expression of every context number its edges, the table `F` of every admitted instance, with its
number of labels, is the record of its expression read with the edge `C̃ = C/√n` (`cnormRecord`). -/
theorem printedTable_eq_cnormRecord (K : Fin E.datum.signature.coupons → Prop) [DecidablePred K] (r : E.L.K)
    (hcount : ∀ c, Expr.couponCountOf K (E.compilation.expr c) = edgeCount c) (x : Instance E) (h : IsAdmitted E x) :
    (⟨everyInstanceArity E x, printedTable E r x⟩ : Σ n, (Fin n → Fin E.d) → E.L.K) =
      ⟨compiledArity E.compilation (admittedContext E x h), cnormRecord E K r (admittedContext E x h)⟩ := by
  have hd := everyInstanceTable_of_admitted E x h
  have he : instanceEdges E x = edgeCount (admittedContext E x h) := (edgeCount_admittedContext E x h).symm
  unfold printedTable everyInstanceTable everyInstanceArity
  rw [he]
  generalize instanceData E x = t at hd ⊢
  subst hd
  congr 1
  funext z
  rw [cnormRecord_eq_of_count E K r hcount]

end SymPlGH.Paper.OddWeightEveryInstance
