module

public import SymPlGH.Evaluation.Odd.Record.TracePrint
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestKeep
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalStep
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The test of the tree state at the first cap

See Section 15.

The cut contour at a vector `z` of the algebra has one type and one state; its map at a leaf is the left
multiplication by `z` at the line of `R` and the identity at the letters (`cutContour`). Along the leaves of a physical
tree its contour map is `L_z` on the line and the identity on the letters (`chainVal_cutContour_root`), so the pairing
of the pinned tree against the query of the physical tree of a represented map `F` is `Tr((L_z F)^† F)`
(`cutPair_eq`). For a self-adjoint idempotent `z` this is the squared norm of `L_z F`, and for a tree state of top
label `1` the left multiplication passes the map, so it vanishes exactly when `F L_z = 0`. Under the gate of the root
the first layer of the spine is the tree state, so the program printing the tree, pairing the contour trees and
testing the value for zero decides whether the state after the tree is nonzero at some start of the cut
(`exists_treeZeroTest`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Kronecker Matrix
open SymPlGH.Evaluation.Odd.Phase (TreeAlphabet PTree PWT ContourData pairValue)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ### The cut contour -/

/-- **The cut contour** at a vector `z` of the algebra: one contour type and one contour state; at the line of `R` the
left multiplication by `z`, at a letter the identity. -/
def cutContour (z : R.Reg → L.K) : ContourData L R.physSites where
  types := 1
  dim := 1
  start := 0
  leaf a _ _ x x' _ _ :=
    if a = R.physRoot then
      (if hx : x < R.rdim then if hx' : x' < R.rdim then R.leftMul z ⟨x, hx⟩ ⟨x', hx'⟩ else 0 else 0)
    else if x = x' then 1 else 0

/-- A physical letter is not the physical root. -/
theorem physLetter_ne_physRoot (a : Fin R.letters) : R.physLetter a ≠ R.physRoot :=
  Fin.castSucc_ne_last a

/-- The contour map of the cut contour along the letters of a word is the identity. -/
theorem chainVal_cutContour_letters (z : R.Reg → L.K) (τ : ℕ → Fin (R.cutContour z).types) :
    ∀ (w : List (Fin R.letters)) (p : ℕ) (x y : WordIdx R.letterDim w),
      ContourData.chainVal (R.cutContour z) τ p (w.map R.physLetter) (R.wordCodes w x) (R.wordCodes w y) 0 0 =
        if x = y then 1 else 0
  | [], _, _, _ => rfl
  | a :: w, p, x, y => by
    rw [List.map_cons, ContourData.chainVal_cons]
    show ∑ m₁ ∈ Finset.range 1, (R.cutContour z).leaf (R.physLetter a) (τ p) (τ (p + 1)) x.1.val y.1.val 0 m₁ *
      ContourData.chainVal (R.cutContour z) τ (p + 1) (w.map R.physLetter) (R.wordCodes w x.2) (R.wordCodes w y.2)
        m₁ 0 = _
    rw [Finset.sum_range_one, chainVal_cutContour_letters z τ w (p + 1) x.2 y.2]
    show (if R.physLetter a = R.physRoot then _ else if x.1.val = y.1.val then 1 else 0) * _ = _
    rw [ite_eq_right (R.physLetter_ne_physRoot a)]
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp [h₁, h₂, Fin.val_inj]

/-- **The contour map of the cut contour along the leaves of a physical tree**: `L_z` on the line of `R`, the identity
on the letters. -/
theorem chainVal_cutContour_root (z : R.Reg → L.K) (τ : ℕ → Fin (R.cutContour z).types) (w : List (Fin R.letters))
    (r r' : R.Reg) (x y : WordIdx R.letterDim w) :
    ContourData.chainVal (R.cutContour z) τ 0 (R.physRoot :: w.map R.physLetter) (r.val :: R.wordCodes w x)
        (r'.val :: R.wordCodes w y) 0 0 = R.leftMul z r r' * if x = y then 1 else 0 := by
  rw [ContourData.chainVal_cons]
  show ∑ m₁ ∈ Finset.range 1, (R.cutContour z).leaf R.physRoot (τ 0) (τ (0 + 1)) r.val r'.val 0 m₁ *
    ContourData.chainVal (R.cutContour z) τ (0 + 1) (w.map R.physLetter) (R.wordCodes w x) (R.wordCodes w y) m₁ 0 = _
  rw [Finset.sum_range_one, R.chainVal_cutContour_letters z τ w (0 + 1) x y]
  show (if R.physRoot = R.physRoot then (if hx : r.val < R.rdim then if hx' : r'.val < R.rdim then
    R.leftMul z ⟨r.val, hx⟩ ⟨r'.val, hx'⟩ else 0 else 0) else _) * _ = _
  rw [ite_eq_left rfl, dite_eq_left_of_eq_true (eq_true r.isLt), dite_eq_left_of_eq_true (eq_true r'.isLt)]

variable {R}

/-- **The pairing of the contour trees of the cut contour** is `Tr((L_z F)^† F)` for the physical tree of a
represented map `F`. -/
theorem cutPair_eq (laws : R.Laws) (hr : 0 < R.rdim) (C : R.PhysCodes) (z : R.Reg → L.K) (τ : ℕ → Fin 1)
    {w : List (Fin R.letters)} (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) (T₀ : DTree (DNode R))
    (ts : List (Option (Fin R.letters))) (hF : R.TreeRep laws F (some (T₀, ts))) :
    ∑ i : Fin ((ContourData.alphabet (R.physAlphabetId laws C) (R.cutContour z)).edgeDim
        (ContourData.alphabet (R.physAlphabetId laws C) (R.cutContour z)).root),
      ∑ j : Fin ((ContourData.alphabet (R.physAlphabetId laws C) (R.cutContour z)).edgeDim
        (ContourData.alphabet (R.physAlphabetId laws C) (R.cutContour z)).root),
        (if (i : ℕ) = j then 1 else 0) *
          (pairValue (ContourData.alphabet (R.physAlphabetId laws C) (R.cutContour z)) R.conj
            (ContourData.contourTree (R.physAlphabetId laws C) (R.cutContour z) false τ 0 (R.physTreeOf laws C T₀ ts))
            (ContourData.contourTree (R.physAlphabetId laws C) (R.cutContour z) true τ 0
              (R.physTreeOf laws C T₀ ts))).2.2 i j =
      Matrix.trace (R.adj ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) *
        F) := by
  rw [contourPair_eq R laws hr C (R.cutContour z) Nat.one_pos τ F T₀ ts hF]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun y _ => ?_
  rw [R.chainVal_cutContour_root z τ w r r' x y, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-! ### The pairing of the contour trees with more contour types than leaves -/

/-- The front counts of a list of kinds sum to at most its length. -/
theorem sum_frontCount_le {S : Overlap.SiteAlphabet} (T : TreeAlphabet L S) : ∀ ks : List (Fin T.nodes),
    (ks.map (ContourData.frontCount T)).sum ≤ ks.length
  | [] => le_rfl
  | k :: ks => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : ContourData.frontCount T k ≤ 1 := by
      unfold ContourData.frontCount
      split <;> omega
    have := sum_frontCount_le T ks
    omega

variable (R) in
/-- **The pairing program on a tree with at least one contour type more than its leaves** is the pairing of the
pinned tree against the query with the reading `δ`. -/
theorem contourPairProgram_run_le (T : TreeAlphabet L R.physSites) (C : ContourData L R.physSites)
    (t : PTree (Fin T.nodes)) (ht : PWT T t) (haf : ContourData.AllFront T t) (ts : List (Fin C.types))
    (hts : ContourData.leafCount T t + 1 ≤ ts.length) :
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

/-! ### The cut by a self-adjoint idempotent -/

/-- **The pairing at a self-adjoint idempotent vanishes exactly when the cut map does.** -/
theorem trace_adj_cut_eq_zero_iff (laws : R.Laws) {z : R.Reg → L.K} (hzs : R.star z = z) (hzz : R.prod z z = z)
    {w : List (Fin R.letters)} (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    Matrix.trace (R.adj ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) *
        F) = 0 ↔
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F = 0 := by
  have hA : R.adj ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) * F =
      R.adj ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) *
        ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) := by
    have hKK : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
        ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F) =
          (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * F := by
      rw [← Matrix.mul_assoc, leftMul_kron_idem laws hzz w]
    rw [R.adj_mul, adj_leftMul_kron laws hzs w, Matrix.mul_assoc, Matrix.mul_assoc, hKK]
  constructor
  · intro h
    rw [hA] at h
    exact eq_zero_of_trace_adj_mul_self laws _ h
  · intro h
    rw [h, R.adj_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- The left multiplication on the empty word is the cut matrix. -/
theorem leftMul_kron_one_nil (z : R.Reg → L.K) :
    R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K) = R.cutMat z := by
  ext ⟨r, u⟩ ⟨s, v⟩
  simp [cutMat, Matrix.kroneckerMap_apply]

/-- **Some start of the cut keeps a map nonzero** exactly when its composite with the left multiplication is nonzero. -/
theorem exists_mulVec_cutStart_ne_zero_iff_mul {w : List (Fin R.letters)}
    (F : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) (z : R.Reg → L.K) :
    (∃ s, F *ᵥ R.cutStart z s ≠ 0) ↔
      F * (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) ≠ 0 := by
  rw [leftMul_kron_one_nil, Ne, mul_cutMat_eq_zero_iff, not_forall]

/-! ### The first layer of the spine -/

/-- **Under the gate of the root the state after the first layer is the tree state applied to the start.** -/
theorem spineNZ_one_iff (laws : R.Laws) {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (c : Expr R.signature w []) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c))
    (htop : R.topLabel _ ℓ = 1) (hc : R.topLabel c ℓ.2.2 = 1) (ht : R.topLabel t ℓ.2.1 = 1)
    (x : R.Reg × WordIdx R.letterDim [] → L.K) :
    R.spineNZ laws (Expr.comp t c) ℓ x 1 ↔ R.termX laws t ℓ.2.1 *ᵥ x ≠ 0 := by
  have hcond : R.LayerCond t c ℓ :=
    ⟨by rw [hc, ht, one_mul]; exact htop.symm, R.restCond_of_topLabel c ℓ.2.2 hc⟩
  simp only [spineNZ]
  unfold spineNext
  rw [ite_eq_left hcond]

/-! ### The zero test of the tree state -/

/-- **The test of the tree state at the first cap is printed** (Section 15): for a self-adjoint
idempotent `z` and every coding of the labels, one program reads from the token word of a tree state without grows
followed by caps, and the codes of the labels, whether under the gate of the root the state after the tree is nonzero
at some start of the cut by `z`. -/
theorem exists_treeZeroTest (laws : R.Laws) (hr0 : 0 < R.rdim) {z : R.Reg → L.K} (hzs : R.star z = z)
    (hzz : R.prod z z = z) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    ∃ tzP : Program (List ExprToken × List (Fin d)) Bool
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) boolBitEncoding,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), Bend.IsFlatTreeState t →
        ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp t c),
          R.topLabel _ ℓ = 1 → R.topLabel c ℓ.2.2 = 1 → R.topLabel t ℓ.2.1 = 1 →
          (tzP.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp t c) ℓ (R.cutStart z s) 1) := by
  classical
  obtain ⟨T, M₀, B, M, tb, hS, hT, hX, hact, hin⟩ := R.exists_printTables code
  have hN := R.physCodes_nodes_pos code
  let Cc := R.physCodes code code.injective
  let I := prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))
  let uPre := TreePrint.uPreProgram (d := d) T hT Cc.nodes hN
  let tsP : Program (List ExprToken × List (Fin d)) (List (Fin 1)) I (listBitEncoding (finBitEncoding 1)) :=
    (consFramedList (finBitEncoding 1)).comp ((constant I (finBitEncoding 1) 0).fanout
      ((mapFramedList (constant (finBitEncoding Cc.nodes) (finBitEncoding 1) 0)).comp uPre))
  let pairP := (R.contourPairProgram (R.physAlphabetId laws Cc) (R.cutContour z)).comp (uPre.fanout tsP)
  refine ⟨TreePrint.andB (TreePrint.uSomeProgram T hT)
    ((ofFiniteDomain boolBitEncoding boolBitEncoding not).comp ((Overlap.Doubling.zeroFlag L).comp pairP)), ?_⟩
  intro w t c ht ℓ htop hc htt
  have hspine : (∃ s, R.spineNZ laws (Expr.comp t c) ℓ (R.cutStart z s) 1) ↔
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * R.termX laws t ℓ.2.1 ≠
        0 := by
    have hpass : R.termX laws t ℓ.2.1 *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim []) (WordIdx R.letterDim []) L.K)) =
          (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
            R.termX laws t ℓ.2.1 := pass_termOf_one laws t ℓ.2.1 htt z
    rw [← hpass, ← exists_mulVec_cutStart_ne_zero_iff_mul]
    exact exists_congr fun s => R.spineNZ_one_iff laws t c ℓ htop hc htt _
  rw [hspine]
  have hrep := (R.treeOf_rep_flat laws ht ℓ.2.1).1
  have hsome := uSomeProgram_run laws code hT hr hS c ht ℓ
  have hnot : ∀ b : Bool, (ofFiniteDomain boolBitEncoding boolBitEncoding not).run b = !b := fun _ => rfl
  simp only [TreePrint.andB_run, Program.comp_run, hsome, hnot]
  cases hA : R.treeOf laws t ℓ.2.1 with
  | none =>
    rw [hA] at hrep
    have h0 : R.termX laws t ℓ.2.1 = 0 := hrep
    simp [h0]
  | some A =>
    rw [hA] at hrep
    obtain ⟨hpwt, haf, hlc⟩ := R.physTreeOf_facts laws hr0 Cc _ A.1 A.2 hrep
    have hpre : uPre.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ) =
        (R.physTreeOf laws Cc A.1 A.2).preorder := by
      rw [PTree.preorder_map]
      exact uPreProgram_run laws code hT hr hS hN c ht ℓ A hA
    have hts : tsP.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ) =
        0 :: (R.physTreeOf laws Cc A.1 A.2).preorder.map fun _ => 0 := by
      simp only [tsP, Program.comp_run, Program.fanout_run, constant_run, mapFramedList_run, consFramedList_run, hpre]
      rfl
    have hlen : ContourData.leafCount (R.physAlphabetId laws Cc) (R.physTreeOf laws Cc A.1 A.2) + 1 ≤
        (0 :: (R.physTreeOf laws Cc A.1 A.2).preorder.map fun _ => (0 : Fin 1)).length := by
      rw [← ContourData.sum_frontCount_preorder _ _ hpwt haf, List.length_cons, List.length_map]
      exact Nat.succ_le_succ (sum_frontCount_le _ _)
    have hpair : pairP.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ) =
        Matrix.trace (R.adj ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
          R.termX laws t ℓ.2.1) * R.termX laws t ℓ.2.1) := by
      show (R.contourPairProgram (R.physAlphabetId laws Cc) (R.cutContour z)).run
        (uPre.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ),
          tsP.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ)) = _
      rw [hpre, hts]
      exact (contourPairProgram_run_le R (R.physAlphabetId laws Cc) (R.cutContour z) _ hpwt haf _ hlen).trans
        (cutPair_eq laws hr0 Cc z _ _ A.1 A.2 hrep)
    have hzf : ((Overlap.Doubling.zeroFlag L).comp pairP).run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ) =
        (Overlap.Doubling.zeroFlag L).run (pairP.run ((Expr.comp t c).tokens, Expr.encode code hr _ ℓ)) := rfl
    have key := (Overlap.Doubling.zeroFlag_run (Matrix.trace (R.adj ((R.leftMul z ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * R.termX laws t ℓ.2.1) *
        R.termX laws t ℓ.2.1))).trans (trace_adj_cut_eq_zero_iff laws hzs hzz (R.termX laws t ℓ.2.1))
    have hbool : ∀ b : Bool, ((!b) = true) ↔ ¬ (b = true) := fun b => by cases b <;> simp
    simp only [Option.isSome_some, Bool.true_and]
    rw [hzf, hpair]
    exact (hbool _).trans (not_congr key)

/-- **The test of the tree state read at every position** (Section 15): the program of
`exists_treeZeroTest` on the tree state read at every letter of its word, the form of the record entries of the cap
prefix. -/
theorem exists_treeZeroTest_readAll (laws : R.Laws) (hr0 : 0 < R.rdim) {z : R.Reg → L.K} (hzs : R.star z = z)
    (hzz : R.prod z z = z) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) :
    ∃ tzP : Program (List ExprToken × List (Fin d)) Bool
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d))) boolBitEncoding,
      ∀ {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w []), Bend.IsFlatTreeState t →
        ∀ ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Bend.readAll t) c),
          R.topLabel _ ℓ = 1 → R.topLabel c ℓ.2.2 = 1 → R.topLabel (Bend.readAll t) ℓ.2.1 = 1 →
          (tzP.run ((Expr.comp (Bend.readAll t) c).tokens, Expr.encode code hr _ ℓ) = true ↔
            ∃ s, R.spineNZ laws (Expr.comp (Bend.readAll t) c) ℓ (R.cutStart z s) 1) := by
  obtain ⟨tzP, htz⟩ := exists_treeZeroTest laws hr0 hzs hzz code hr
  exact ⟨tzP, fun t c ht ℓ => htz (Bend.readAll t) c (Bend.readAll_flat ht) ℓ⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
