module

public import SymPlGH.Evaluation.Odd.Record.TracePrint
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.HullCapForm
public import SymPlGH.Evaluation.Odd.Record.EntrySlotParts

/-!
# The printed traces of the densities of one entry (Section 15, Theorem 15.20)

Theorem 15.20 asks for a polynomial-time procedure which decides, from the tree of a tree map `u`, whether `u = 0`,
and otherwise prints the scalar of the form of one entry. The scalar is read from the trace of the density cut at
the atom: `Tr(e v v^*)` for `v = Θ_U f` (`densTrace`).

* `densTrace_eq_coefficient_of_rep`: the trace of the cut density of any state represented by a tree is the
  pairing of the contour trees of its physical tree;
* `cupFlatProgram`, `cupPreProgram`, `cupSomeProgram`: the coded cup tree of the cap system of a closed expression,
  its physical nodes in preorder, and whether it has a cup tree, printed from the token word and the codes of labels;
* `densProgram_eq_densTrace_cup`: the program of the trace of the cut density, on the cup tree of a cap system, is the
  trace of the cut density of its cup state;
* `treeDensTracePrinted_of`, `capDensTracePrinted_of`: the traces of the cut densities of the tree state and of the
  cup state of a shaped input are printed;
* `trace_cutStateDensity_eq_densTrace`, `trace_cutCostateDensity_eq_densTrace`: the trace of the compressed density of
  a state, or of a costate, at an atom below a corner passing the readers is the trace of the cut density of the
  state, or of the adjoint of the costate, read by the readers cut by the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open HullProduct
open scoped Kronecker

/-! ### The trace of a cut density of a represented state -/

namespace RecordDatum

namespace WholeLifts

open SymPlGH.Evaluation.Odd.Phase (ContourData pairValue)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The trace of the cut density of a state represented by a tree is a pairing of contour trees** (Theorem 15.20):
for contour types along the word at the empty mask with the query without sites, the trace of the cut density of a
state whose value at the unit is represented by a tree is the coefficient of the pinned tree against the query tree of
its physical tree, with the reading `δ`. -/
theorem densTrace_eq_coefficient_of_rep (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (C : R.PhysCodes) (U : List (Fin V.pieces))
    (τ : ℕ → Fin (Fintype.card (TraceType (qSites V))))
    (hτ0 : τ 0 = Fintype.equivFin (TraceType (qSites V)) none)
    (hτ : ChainTypes (qSites V) none τ 1 U (maskOf U.length []) 0) (f : R.OMap [] (U.map V.base))
    (T₀ : DTree (DNode R)) (ts : List (Option (Fin R.letters)))
    (hrep : R.TreeRep laws (atUnit (R.regAlgebra laws) f) (some (T₀, ts))) :
    densTrace laws rd e U f =
      ∑ i : Fin ((ContourData.alphabet (R.physAlphabetId laws C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
        ∑ j : Fin ((ContourData.alphabet (R.physAlphabetId laws C)
            (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).edgeDim
          (ContourData.alphabet (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))).root),
          (if (i : ℕ) = j then 1 else 0) *
            (pairValue (ContourData.alphabet (R.physAlphabetId laws C)
                (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))) R.conj
              (ContourData.contourTree (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                false τ 0 (R.physTreeOf laws C T₀ ts))
              (ContourData.contourTree (R.physAlphabetId laws C) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
                true τ 0 (R.physTreeOf laws C T₀ ts))).2.2 i j := by
  have hM0 : qSites V none = maskW (V.gensWith 0 0) U (maskOf U.length []) := (maskW_maskOf_nil U).symm
  have hs : R.OBimod laws (castState (W := W) (Ch := Ch) hM0
      (oid laws [] : R.OMap [] (W.wword ((qSites V none).map Ch.ty)))) := obimod_ocast _ _ (obimod_oid laws [])
  have hact := act_placeAt_eq_wchain hW hC hR hrb hri snake e U [] hs
  rw [densTrace_eq_sum hrb hri hra e U _,
    contourPair_eq R laws hr C (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      (traceContour_dim_pos (qSites V) e.1 (W.qState Ch ρ)) τ (atUnit (R.regAlgebra laws) f) T₀ ts hrep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [← act_placeAt_nil hW hC hrb snake e U hM0, hact, List.map_map]
  exact (chainVal_traceContour_root (qSites V) hW hC hR hrb hri snake e.1 (W.qState Ch ρ) none τ U
    (maskOf U.length []) hM0 hτ0 hτ r r' x y).symm

/-- **The density cell on the cup tree of a cap system is the trace of the cut density of its cup state**
(Theorem 15.20): for the cup tree in preorder. -/
theorem densProgram_eq_densTrace_cup (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (Cc : R.PhysCodes) (U : List (Fin V.pieces)) {w : List (Fin R.letters)}
    (hw : U.map V.base = w) (cs : Expr R.signature w []) (hcs : IsCapSystem cs)
    (ℓ : Expr.Labels R.Perms R.readerCount cs) (pre : List (Fin Cc.nodes))
    (hpre : ∀ A, R.cupTreeOf laws cs ℓ = some A → pre = (R.physTreeOf laws Cc A.1 A.2).preorder) :
    (W.densProgram Ch ρ Cc).run (U, (pre, (R.cupTreeOf laws cs ℓ).isSome)) =
      densTrace laws rd e U (cupOn laws U hw cs ℓ) := by
  subst hw
  rw [densProgram_run]
  have hF : atUnit (R.regAlgebra laws) (cupOn laws U rfl cs ℓ) = R.adj (R.termX laws cs ℓ) := by
    show atUnit (R.regAlgebra laws) (oadj laws (termOf R laws cs ℓ)) = _
    rw [atUnit_oadj]
  have hrep := R.cupRep_treeRep laws _ _ (R.cupTreeOf_rep laws hcs ℓ)
  rw [← hF] at hrep
  cases hA : R.cupTreeOf laws cs ℓ with
  | none =>
    rw [hA] at hrep
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact (densTrace_eq_zero hrb hri hra e U _ hrep).symm
  | some A =>
    rw [hA] at hrep
    simp only [Option.isSome_some, ite_true]
    obtain ⟨hpwt, haf, hlc⟩ := R.physTreeOf_facts laws hr Cc _ A.1 A.2 hrep
    have hts : ContourData.leafCount (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc A.1 A.2) + 1 =
        (typeCodes V none [] U).length := by
      rw [hlc, length_typeCodes, List.length_map]
    rw [queryPairProgram_run, hpre A hA]
    refine (R.contourPairProgram_run (R.physAlphabetId laws Cc) (W.traceContour Ch (qSites V) e.1 (W.qState Ch ρ))
      _ hpwt haf _ hts).trans ?_
    exact (densTrace_eq_coefficient_of_rep hr hW hC hR hrb hri hra snake ρ Cc U
      (fun p => (typeCodes V none [] U).getD p (Fintype.equivFin _ none)) rfl
      (chainTypes_typeCodes none [] U List.nodup_nil (Nat.zero_le _)) _ A.1 A.2 hrep).symm

end WholeLifts

end RecordDatum

/-! ### The printed cup tree of a closed expression -/

namespace TreePrint

open TreeFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "AB" => prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding)
local notation "OA" => optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding natBitEncoding))
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "PE" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding natBitEncoding
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    (prodBitEncoding (optionBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding))) (optionBitEncoding (prodBitEncoding
        (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))))))

variable {d : ℕ} (T : PTables) {M₀ B : ℕ} (hT : PTBound T M₀ B)

/-- **The coded cup tree of the cap system of a closed expression**, from the token word and the label symbols. -/
def cupFlatProgram : Program (List ExprToken × List (Fin d)) (Option (List ℕ × List ℕ))
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) OA := by
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let toks : Program (List ExprToken × List (Fin d)) (List ExprToken) I tokensBits := projectFirst _ _
  let zs : Program (List ExprToken × List (Fin d)) (List (Fin d)) I (listBitEncoding (finBitEncoding d)) :=
    projectSecond _ _
  let zsN := (mapFramedList (finToNatProgram d)).comp zs
  let toksT := tokensAsList.comp toks
  let PL := PostfixProgram.postLabelsProgram.comp (toksT.fanout zsN)
  let items := (dropLastFramedList TLB).comp ((zipFramedListsWithDefault TKB NL []).comp (toksT.fanout PL))
  let st := (printFoldProgram hT).comp ((asFoldInput (listBitEncoding PE) TLB).comp
    ((constant I (listBitEncoding PE) []).fanout items))
  exact eCup ((selectFramedListGetD PE pdflt).comp ((constant I NB 0).fanout st))

/-- **The nodes of the cup tree in preorder** as symbols of `Fin N`: the root of the physical tree, then the physical
nodes of the coded cup tree. -/
def cupPreProgram (N : ℕ) (hN : 0 < N) : Program (List ExprToken × List (Fin d)) (List (Fin N))
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (listBitEncoding (finBitEncoding N)) :=
  (mapFramedList (toFinProgram N hN)).comp ((consFramedList NB).comp
    ((constant (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) NB 0).fanout
      ((mapFramedList (physNProgram 0)).comp ((projectFirst NL NL).comp
        ((optionGetD AB ([], [])).comp (cupFlatProgram T hT))))))

/-- Whether the cap system of a closed expression has a cup tree. -/
def cupSomeProgram : Program (List ExprToken × List (Fin d)) Bool
    (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) BB :=
  isSomeA.comp (cupFlatProgram T hT)

end TreePrint

namespace RecordDatum

open TreePrint TreeFold
open SymPlGH.Evaluation.Odd.Phase (PTree)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) {T : PTables} {M₀ B : ℕ} (hT : PTBound T M₀ B)

/-- **The coded cup tree printed from the codes of labels** is the coded cup tree of the cap system at its labels. -/
theorem cupFlatProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T) {w : List (Fin R.letters)}
    (t : Expr R.signature [] w) (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c)) :
    (cupFlatProgram T hT).run ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      R.cupTreeFlat T code c ℓ.2.2 := by
  obtain ⟨k, ℓt, ℓc⟩ := ℓ
  have hfin : ∀ m, (finToNatProgram m).run = (Fin.val : Fin m → ℕ) := fun m => funext (finToNatProgram_run m)
  have hft := (Expr.prefix_align code hr t ℓt 0).2.2.1
  have hfc := (Expr.prefix_align code hr c ℓc 0).2.2.1
  have hfe := (Expr.prefix_align code hr (Expr.comp t c) (k, ℓt, ℓc) 0).2.2.1
  have hitems : ((zipFramedListsWithDefault (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
      (listBitEncoding natBitEncoding) []).run ((Expr.comp t c).tokens,
        Expr.postLabels code hr (Expr.comp t c) (k, ℓt, ℓc))).dropLast =
      t.tokens.zip (Expr.postLabels code hr t ℓt) ++ c.tokens.zip (Expr.postLabels code hr c ℓc) := by
    rw [zipFramedListsWithDefault_eq_zip_of_length_eq _ _ _ _ _ hfe.symm]
    exact zip_dropLast_comp _ _ _ _ _ _ hft.symm hfc.symm
  have hfold : (t.tokens.zip (Expr.postLabels code hr t ℓt) ++ c.tokens.zip (Expr.postLabels code hr c ℓc)).foldl
      (printStep T) [] = [R.pentryOf T code c ℓc, R.pentryOf T code t ℓt] := by
    rw [List.foldl_append, foldl_printStep code hS.out hr t ℓt [], foldl_printStep code hS.out hr c ℓc]
  simp only [cupFlatProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    mapFramedList_run, hfin, constant_run, PostfixProgram.postLabelsProgram_run code hr, dropLastFramedList_run,
    hitems, printFoldProgram_run, hfold, selectFramedListGetD_run, eCup_run, tokensAsList_run, asFoldInput_run]
  simp [pentryOf]

/-- **The nodes of the cup tree printed from the codes of labels** are the nodes of the physical tree of the cup tree
of the cap system in preorder, in the symbols of the physical alphabet of the code. -/
theorem cupPreProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T)
    (hN : 0 < (R.physCodes code code.injective).nodes) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    {c : Expr R.signature w []} (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c))
    (A : DTree (DNode R) × List (Option (Fin R.letters))) (hA : R.cupTreeOf laws c ℓ.2.2 = some A) :
    (cupPreProgram T hT (R.physCodes code code.injective).nodes hN).run
        ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      (R.physRootOf false A.1 A.2).preorder.map (R.physCodes code code.injective).enc := by
  have hp0 : (physNProgram 0).run = physN 0 := funext (physNProgram_run 0)
  have hf := cupFlatProgram_run code hT hr hS t c ℓ
  rw [R.cupTreeFlat_eq laws hS code.injective hc, hA, Option.map_some] at hf
  simp only [cupPreProgram, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run, optionGetD_run,
    consFramedList_run, mapFramedList_run, hp0, hf, Option.getD_some]
  have h := R.preorder_physRootOf code false A
  simp only [Bool.toNat_false, Nat.mul_zero] at h
  rw [← h, List.map_map]
  exact List.map_congr_left fun p _ => R.toFinVal_pcode code code.injective hN p

/-- **Whether the cap system has a cup tree**, printed from the codes of labels. -/
theorem cupSomeProgram_run (hr : ∀ a, R.readerCount a ≤ d) (hS : R.PSpec code T) {w : List (Fin R.letters)}
    (t : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c)) :
    (cupSomeProgram T hT).run ((Expr.comp t c).tokens, Expr.encode code hr (Expr.comp t c) ℓ) =
      (R.cupTreeOf laws c ℓ.2.2).isSome := by
  have hf := cupFlatProgram_run code hT hr hS t c ℓ
  rw [R.cupTreeFlat_eq laws hS code.injective hc] at hf
  simp only [cupSomeProgram, Program.comp_run, isSomeA_run, hf, Option.isSome_map]

end RecordDatum

/-! ### The printed traces of the tree and cup densities -/

namespace RecordDatum

namespace WholeLifts

open TreePrint
open SymPlGH.Evaluation.Odd.Phase (PTree)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {V : VerShared R laws} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

/-- **The trace of the cut density of the tree state is printed** (Theorem 15.20): for every coding of the labels, one
program reads, from the token word and the codes of the labels, the trace of the cut density of the tree state of a
shaped input at the atom of a reading. -/
theorem treeDensTracePrinted_of (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ program : Program (List ExprToken × List (Fin d)) L.K
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits L),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        ∀ hw : (V.pieceWordAt pa x).map V.base = x.word, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) =
            densTrace laws rd e (V.pieceWordAt pa x) (termOn laws (V.pieceWordAt pa x) hw x.tree x.treeLabels) := by
  obtain ⟨tp, htp⟩ := tracesPrinted_of (proj := 0) (pass := 0) (pa := pa) hr hW hC hR hrb hri hra snake ρ code
  refine ⟨(projectSecond (listBitEncoding (listBitEncoding (fieldBits L))) (fieldBits L)).comp tp,
    fun hrd x z hw hdec => ?_⟩
  rw [Program.comp_run, htp hrd x z hw hdec, projectSecond_run]
  rfl

/-- **The trace of the cut density of the cup state is printed** (Theorem 15.20): for every coding of the labels, one
program reads, from the token word and the codes of the labels, the trace of the cut density of the cup state of the
cap system of a shaped input at the atom of a reading. -/
theorem capDensTracePrinted_of (hr : 0 < R.rdim) (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (snake : R.Snake) {P : Fin V.pieces → ℕ → ZMod 2} {e : W.Atom}
    (ρ : W.AtomReading Ch.ty V.spin P e) (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin V.pieces)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ program : Program (List ExprToken × List (Fin d)) L.K
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) (fieldBits L),
      (∀ a, R.readerCount a ≤ d) → ∀ (x : ShapedInput R) (z : Fin (Expr.arity x.expr) → Fin d),
        ∀ hw : (V.pieceWordAt pa x).map V.base = x.word, Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          program.run (x.expr.tokens, List.ofFn z) =
            densTrace laws rd e (V.pieceWordAt pa x) (cupOn laws (V.pieceWordAt pa x) hw x.caps x.capLabels) := by
  classical
  obtain ⟨T, M₀, B, M, tb, hS, hT, hX, hact, hin⟩ := R.exists_printTables code
  obtain ⟨wp, hwp⟩ := V.exists_wordPosProgram pa code
  have hN := R.physCodes_nodes_pos code
  let Cc := R.physCodes code code.injective
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let ctxP : Program (List ExprToken × List (Fin d)) (List (Fin V.pieces) × (List (Fin Cc.nodes) × Bool)) I
      (ctxBits V Cc.nodes) :=
    ((projectFirst _ _).comp wp).fanout ((cupPreProgram T hT Cc.nodes hN).fanout (cupSomeProgram T hT))
  refine ⟨(W.densProgram Ch ρ Cc).comp ctxP, fun hrd x z hw hdec => ?_⟩
  have hz0 : List.ofFn z = Expr.encode code hrd x.expr x.labels := by
    simpa using Expr.eq_encode_of_decode code hrd x.expr (List.ofFn z) x.labels [] hdec
  have hz : List.ofFn z = Expr.encode code hrd (Expr.comp x.tree x.caps) x.labels := hz0
  have hwx := hwp hrd x z hdec
  have hpre : ∀ A, R.cupTreeOf laws x.caps x.capLabels = some A →
      (cupPreProgram T hT Cc.nodes hN).run (x.expr.tokens, List.ofFn z) =
        (R.physTreeOf laws Cc A.1 A.2).preorder := by
    intro A hA
    rw [hz, PTree.preorder_map]
    exact cupPreProgram_run laws code hT hrd hS hN x.tree x.isCaps x.labels A hA
  have hsm : (cupSomeProgram T hT).run (x.expr.tokens, List.ofFn z) =
      (R.cupTreeOf laws x.caps x.capLabels).isSome := by
    rw [hz]
    exact cupSomeProgram_run laws code hT hrd hS x.tree x.isCaps x.labels
  have hctx : ctxP.run (x.expr.tokens, List.ofFn z) = (V.pieceWordAt pa x,
      ((cupPreProgram T hT Cc.nodes hN).run (x.expr.tokens, List.ofFn z),
        (R.cupTreeOf laws x.caps x.capLabels).isSome)) := by
    simp only [ctxP, Program.fanout_run, Program.comp_run, projectFirst_run, hwx, hsm]
  rw [Program.comp_run, hctx]
  exact densProgram_eq_densTrace_cup hr hW hC hR hrb hri hra snake ρ Cc (V.pieceWordAt pa x) hw
    x.caps x.isCaps x.capLabels _ hpre

end WholeLifts

end RecordDatum

/-! ### The trace of a compressed density at an atom below a passing corner -/

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {S : VerShared R laws}

/-- **The trace of the compressed density of a state at an atom below a passing corner is the trace of its cut
density** (Theorem 15.20): `Tr(P_U (e f f^*) P_U) = Tr(e (Θ_U f)(Θ_U f)^*)`, `P_U` the projection onto the word at `e`
and `Θ_U` the readers cut by the corner. -/
theorem trace_cutStateDensity_eq_densTrace (K : W.PassingCorner S) {e : W.Atom} (hK : R.prod e.1 K.c = e.1)
    (U : List (Fin S.pieces)) (f : R.OMap [] (U.map S.base)) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (pieceProj laws S.reader e.1 U)
        (ocomp laws (ocut R e.1 (ocomp laws f (oadj laws f))) (pieceProj laws S.reader e.1 U)))) =
      densTrace laws K.rd e U f := by
  have hrd : K.rd = cutReaders R K.c S.reader := funext K.hrd
  have hP : pieceProj laws S.reader e.1 U = ocut R e.1 (readerWord laws K.rd U) := by
    unfold pieceProj
    rw [hrd]
    exact (ocut_readerWord_cutReaders K.hc K.hci S.obimod_reader K.hpass hK U).symm
  have hrb : ∀ a, R.OBimod laws (K.rd a) := fun a => by
    rw [K.hrd a]
    exact obimod_cutReaders K.hc S.obimod_reader a
  have hri : ∀ a, ocomp laws (K.rd a) (K.rd a) = K.rd a := fun a => by
    rw [K.hrd a]
    exact cutReaders_idem K.hc K.hci S.obimod_reader (fun b => by
      rw [S.reader_slotOf b]; exact readerOfSlot_idem laws _) a
  have hra : ∀ a, oadj laws (K.rd a) = K.rd a := fun a => by
    rw [K.hrd a]
    exact cutReaders_adj K.hc S.obimod_reader K.hcs S.oadj_reader a
  have hPb := obimod_readerWord_of laws hrb U
  have hPP : atUnit (R.regAlgebra laws) (readerWord laws K.rd U) * atUnit (R.regAlgebra laws) (readerWord laws K.rd U) =
      atUnit (R.regAlgebra laws) (readerWord laws K.rd U) := by
    rw [← atUnit_ocomp, readerWord_idem_of laws hrb hri U]
  have hPa : R.adj (atUnit (R.regAlgebra laws) (readerWord laws K.rd U)) =
      atUnit (R.regAlgebra laws) (readerWord laws K.rd U) := by
    rw [← atUnit_oadj, oadj_readerWord_of hrb hra]
  have hEE : (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map S.base))
      (WordIdx R.letterDim (U.map S.base)) L.K)) * (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map S.base))
      (WordIdx R.letterDim (U.map S.base)) L.K)) =
      R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map S.base)) (WordIdx R.letterDim (U.map S.base)) L.K) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, leftMul_mul_leftMul laws, e.2.2.2.1]
  have hPE : atUnit (R.regAlgebra laws) (readerWord laws K.rd U) * (R.leftMul e.1 ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim (U.map S.base)) (WordIdx R.letterDim (U.map S.base)) L.K)) =
      (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map S.base)) (WordIdx R.letterDim (U.map S.base)) L.K)) *
        atUnit (R.regAlgebra laws) (readerWord laws K.rd U) := by
    have h := congrArg (atUnit (R.regAlgebra laws))
      (ocomp_ocut_right laws e.2.1.1 (readerWord laws K.rd U) (oid laws (U.map S.base)) hPb.1 hPb.2.1)
    rw [atUnit_ocomp, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oid_one, Matrix.mul_one, Matrix.mul_one] at h
    exact h
  rw [hP]
  unfold densTrace
  rw [atUnit_ocomp, atUnit_ocomp, atUnit_ocut, atUnit_ocut, atUnit_ocomp, atUnit_oadj, atUnit_ocut, atUnit_ocomp,
    atUnit_oadj, atUnit_ocomp, R.adj_mul, hPa]
  generalize atUnit (R.regAlgebra laws) (readerWord laws K.rd U) = Θ at hPP hPa hPE ⊢
  generalize (R.leftMul e.1 ⊗ₖ (1 : Matrix (WordIdx R.letterDim (U.map S.base))
    (WordIdx R.letterDim (U.map S.base)) L.K)) = E at hEE hPE ⊢
  generalize atUnit (R.regAlgebra laws) f = F
  have h1 : Matrix.trace (E * Θ * (E * (F * R.adj F) * (E * Θ))) = Matrix.trace (E * Θ * (F * R.adj F)) := by
    calc Matrix.trace (E * Θ * (E * (F * R.adj F) * (E * Θ)))
        = Matrix.trace ((E * Θ) * (E * Θ) * E * (F * R.adj F)) := by
          rw [show E * Θ * (E * (F * R.adj F) * (E * Θ)) = (E * Θ * (E * (F * R.adj F))) * (E * Θ) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (E * Θ * (F * R.adj F)) := by
          congr 2
          rw [show E * Θ * (E * Θ) * E = E * (Θ * E) * Θ * E by simp only [Matrix.mul_assoc], hPE,
            show E * (E * Θ) * Θ * E = (E * E) * (Θ * Θ) * E by simp only [Matrix.mul_assoc], hEE, hPP,
            Matrix.mul_assoc E Θ E, hPE, ← Matrix.mul_assoc, hEE]
  have h2 : Matrix.trace (E * (Θ * F * (R.adj F * Θ))) = Matrix.trace (E * Θ * (F * R.adj F)) := by
    calc Matrix.trace (E * (Θ * F * (R.adj F * Θ)))
        = Matrix.trace (Θ * (E * Θ * F * R.adj F)) := by
          rw [show E * (Θ * F * (R.adj F * Θ)) = (E * Θ * F * R.adj F) * Θ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = Matrix.trace (E * Θ * (F * R.adj F)) := by
          rw [show Θ * (E * Θ * F * R.adj F) = (Θ * E) * Θ * F * R.adj F by simp only [Matrix.mul_assoc], hPE,
            Matrix.mul_assoc E Θ Θ, hPP]
          simp only [Matrix.mul_assoc]
  rw [h1, h2]

/-- **The trace of the compressed density of a costate at an atom below a passing corner is the trace of the cut
density of its adjoint state** (Theorem 15.20). -/
theorem trace_cutCostateDensity_eq_densTrace (K : W.PassingCorner S) {e : W.Atom} (hK : R.prod e.1 K.c = e.1)
    (U : List (Fin S.pieces)) (c : R.OMap (U.map S.base) []) (hc : R.LeftLinear c) :
    Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (pieceProj laws S.reader e.1 U)
        (ocomp laws (ocut R e.1 (ocomp laws (oadj laws c) c)) (pieceProj laws S.reader e.1 U)))) =
      densTrace laws K.rd e U (oadj laws c) := by
  have h := trace_cutStateDensity_eq_densTrace K hK U (oadj laws c)
  rw [oadj_oadj laws c hc] at h
  exact h

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
