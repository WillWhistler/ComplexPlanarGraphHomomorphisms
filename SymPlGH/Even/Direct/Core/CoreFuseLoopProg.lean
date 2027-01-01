module

public import SymPlGH.Even.Direct.Core.CoreFusePayProg
public import SymPlGH.Even.Direct.Core.CoreFuseSplitProg
public import SymPlGH.Even.Direct.Core.CoreFuseCaps

/-!
# The steps of the fusion as programs

Lemmas 14.23 and 14.34 (Section 14): the juxtaposition of two payloads
(`tensorPayLP`) and the cap (`capPayLP`) are programs on the context; the rotation of a node by the ports of a list of
markers (`rotKLP`), the greedy elimination (`eliminateLP`) and the closing (`closeLP`) are bounded folds whose states
stay within the caps of `CoreFuseCaps`, so they are the folds on every input (`rotKLP_run`, `eliminateLP_run`,
`closeLP_run`); the fusion and cap steps (`fuseLP`, `capLoopLP`) and one step of the elimination (`elimStepLP`) are
programs built from them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold (stateAfter)
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run optCase optCase_run matePort matePort_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  boundedFold boundedFold_run)

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- The encoding of a ledger. -/
local notation "LB" => scalarLedgerBits G k

/-- A default payload. -/
def dPay : PayL G k := (.identity 0, none, none, 1)

/-! ## The juxtaposition and the cap -/

section Tensor

/-- The input of a juxtaposition: the context and the two payloads. -/
abbrev TensorIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × (PayL G k × PayL G k)

/-- The encoding of the input of a juxtaposition. -/
abbrev tensorInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (TensorIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding (payLB G k) (payLB G k))

variable (G) (k)

/-- The context of a juxtaposition. -/
def tCtxProgram : Program (TensorIn G k) FCtx (tensorInB G k) fCtxBits := projectFirst _ _

/-- The first payload. -/
def tP₁ : Program (TensorIn G k) (PayL G k) (tensorInB G k) (payLB G k) := (projectFirst _ _).comp (projectSecond _ _)

/-- The second payload. -/
def tP₂ : Program (TensorIn G k) (PayL G k) (tensorInB G k) (payLB G k) := (projectSecond _ _).comp (projectSecond _ _)

/-- Running the program `tCtxProgram G k` on `y` returns `y.1`. -/
@[simp] theorem tCtxProgram_run (y : TensorIn G k) : (tCtxProgram G k).run y = y.1 := rfl
/-- Running the program `tP₁ G k` on `y` returns `y.2.1`. -/
@[simp] theorem tP₁_run (y : TensorIn G k) : (tP₁ G k).run y = y.2.1 := rfl
/-- Running the program `tP₂ G k` on `y` returns `y.2.2`. -/
@[simp] theorem tP₂_run (y : TensorIn G k) : (tP₂ G k).run y = y.2.2 := rfl

variable {G} {k}

/-- The start of the normalization in a context. -/
def vstartProgram : Program (TensorIn G k) (NormSt G k) (tensorInB G k) (normStB G k) :=
  (constant _ (prodBitEncoding optNB optNB) (none, none)).fanout
    ((exprIdProgram (ctxLenProgram (tCtxProgram G k))).fanout (constant _ LB 1))

/-- The normalization of the four factors of two payloads. -/
def vnorm4Program : Program (TensorIn G k) (NormSt G k) (tensorInB G k) (normStB G k) :=
  let c := tCtxProgram G k
  let st₁ := (vstepFP tab lt).comp (c.fanout ((payFaProgram (tP₂ G k)).fanout (vstartProgram)))
  let st₂ := (vstepTP tab lt).comp (c.fanout ((payFbProgram (tP₂ G k)).fanout st₁))
  let st₃ := (vstepFP tab lt).comp (c.fanout ((payFaProgram (tP₁ G k)).fanout st₂))
  (vstepTP tab lt).comp (c.fanout ((payFbProgram (tP₁ G k)).fanout st₃))

/-- Running the four-factor normalization program returns the normal form of the four factors. -/
theorem vnorm4Program_run (y : TensorIn G k) : (vnorm4Program tab lt).run y =
    (vnormFL tab y.1 [(y.2.1.2.1, true), (y.2.1.2.2.1, false), (y.2.2.2.1, true), (y.2.2.2.2.1, false)],
      (vnormEL tab y.1 [(y.2.1.2.1, true), (y.2.1.2.2.1, false), (y.2.2.2.1, true), (y.2.2.2.2.1, false)],
        vnormLL tab lt y.1 [(y.2.1.2.1, true), (y.2.1.2.2.1, false), (y.2.2.2.1, true), (y.2.2.2.2.1, false)])) := by
  rw [← vnorm_eq_foldr]
  simp only [vnorm4Program, Program.comp_run, Program.fanout_run, vstepTP_run, vstepFP_run, tCtxProgram_run, payFaProgram_run,
    payFbProgram_run, tP₁_run, tP₂_run, vstartProgram, constant_run, exprIdProgram_run, ctxLenProgram_run]
  rfl

/-- **The juxtaposition of two nodes**, with the ledger of its scale (`tensorPayL`). -/
def tensorPayLP : Program (TensorIn G k) (PayL G k) (tensorInB G k) (payLB G k) :=
  let st : Program (NormSt G k × TensorIn G k) (NormSt G k) (prodBitEncoding (normStB G k) (tensorInB G k))
    (normStB G k) := projectFirst _ _
  let y : Program (NormSt G k × TensorIn G k) (TensorIn G k) (prodBitEncoding (normStB G k) (tensorInB G k))
    (tensorInB G k) := projectSecond _ _
  let final : Program (NormSt G k × TensorIn G k) (PayL G k) (prodBitEncoding (normStB G k) (tensorInB G k))
      (payLB G k) :=
    mkPayProgram (exprCompProgram ((projectFirst _ _).comp ((projectSecond _ _).comp st))
        (exprTensorProgram (payMapProgram ((tP₁ G k).comp y)) (payMapProgram ((tP₂ G k).comp y))))
      ((projectFirst _ _).comp ((projectFirst _ _).comp st)) ((projectSecond _ _).comp ((projectFirst _ _).comp st))
      (ledMulProgram (ledMulProgram (payLedProgram ((tP₁ G k).comp y)) (payLedProgram ((tP₂ G k).comp y)))
        (ledInvProgram ((projectSecond _ _).comp ((projectSecond _ _).comp st))))
  final.comp ((vnorm4Program tab lt).fanout (Program.identity _))

/-- Running the program `tensorPayLP tab lt` on `y` returns `tensorPayL tab lt y.1 y.2.1 y.2.2`. -/
theorem tensorPayLP_run (y : TensorIn G k) : (tensorPayLP tab lt).run y = tensorPayL tab lt y.1 y.2.1 y.2.2 := by
  simp only [tensorPayLP, Program.comp_run, Program.fanout_run, Program.identity_run, mkPayProgram_run, exprCompProgram_run,
    exprTensorProgram_run, payMapProgram_run, payLedProgram_run, tP₁_run, tP₂_run, ledMulProgram_run, ledInvProgram_run, vnorm4Program_run]
  rfl

/-- **A cap of two adjacent ports** (`capPayL`). -/
def capPayLP {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits) (q' : Program I (ℕ × Bool) eI PortB)
    (L R : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (q : Program I (PayL G k) eI (payLB G k)) :
    Program I (PayL G k) eI (payLB G k) :=
  (capAtEP (ctxLenProgram c) (paProgram c q') (mapWithProgram L (paProgram (inProgram c) (entProgram PortB))) (mapWithProgram R (paProgram (inProgram c) (entProgram PortB)))
    (payMapProgram q)).fanout ((projectSecond _ _).comp q)

/-- Running the program `capPayLP (G := G) (k := k) c q' L R q` on `i` returns `capPayL tab (c.run
i) (q'.run i) (L.run i) (R.run i) (q.run i)`. -/
@[simp] theorem capPayLP_run {I : Type} {eI : BitEncoding I} (c : Program I FCtx eI fCtxBits)
    (q' : Program I (ℕ × Bool) eI PortB) (L R : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB))
    (q : Program I (PayL G k) eI (payLB G k)) (i : I) :
    (capPayLP (G := G) (k := k) c q' L R q).run i = capPayL tab (c.run i) (q'.run i) (L.run i) (R.run i) (q.run i) := by
  simp only [capPayLP, Program.fanout_run, capAtEP_run, ctxLenProgram_run, paProgram_run, mapWithProgram_run, inProgram_run, entProgram_run,
    payMapProgram_run, Program.comp_run]
  rfl

end Tensor

/-! ## The rotation of a node -/

section Rot

/-- One rotation of a node in a context. -/
def rotStepL (c : FCtx) : NodeL G k → NodeL G k
  | ([], q) => ([], q)
  | (p :: row, q) => (row ++ [p], rotPayL tab lt c p row q)

omit [Fintype (CommGroup.torsion G)] in
/-- Rotating a node with an empty row leaves it unchanged. -/
theorem rotKL_nil (c : FCtx) : ∀ (n : ℕ) (q : PayL G k), rotKL tab lt c n ([], q) = ([], q)
  | 0, _ => rfl
  | _ + 1, _ => rfl

omit [Fintype (CommGroup.torsion G)] in
/-- Rotating `n + 1` times is one rotation step followed by `n` rotations. -/
theorem rotKL_succ (c : FCtx) (n : ℕ) (x : NodeL G k) :
    rotKL tab lt c (n + 1) x = rotKL tab lt c n (rotStepL tab lt c x) := by
  obtain ⟨row, q⟩ := x
  cases row with
  | nil => rw [rotKL_nil]; exact (rotKL_nil tab lt c n q).symm
  | cons p row => rfl

omit [Fintype (CommGroup.torsion G)] in
/-- Folding the rotation step over `n` copies of the context is rotating `n` times. -/
theorem foldl_rotStepL (c : FCtx) : ∀ (n : ℕ) (x : NodeL G k),
    (List.replicate n c).foldl (fun x c' => rotStepL tab lt c' x) x = rotKL tab lt c n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [List.replicate_succ, List.foldl_cons, foldl_rotStepL c n, ← rotKL_succ]

/-- The client of the rotation: one rotation in the context of the entry. -/
def rotClientProgram : Program (NodeL G k × FCtx) (NodeL G k) (prodBitEncoding (nodeLB G k) fCtxBits) (nodeLB G k) :=
  let node : Program (NodeL G k × FCtx) (NodeL G k) (prodBitEncoding (nodeLB G k) fCtxBits) (nodeLB G k) :=
    projectFirst _ _
  let row : Program (NodeL G k × FCtx) (List (ℕ × Bool)) (prodBitEncoding (nodeLB G k) fCtxBits)
    (listBitEncoding PortB) := (projectFirst _ _).comp node
  let pay : Program (NodeL G k × FCtx) (PayL G k) (prodBitEncoding (nodeLB G k) fCtxBits) (payLB G k) :=
    (projectSecond _ _).comp node
  let c : Program (NodeL G k × FCtx) FCtx (prodBitEncoding (nodeLB G k) fCtxBits) fCtxBits := projectSecond _ _
  let hd : Program (NodeL G k × FCtx) (ℕ × Bool) (prodBitEncoding (nodeLB G k) fCtxBits) PortB :=
    getDP (natProgram 0) row (0, false)
  let tl : Program (NodeL G k × FCtx) (List (ℕ × Bool)) (prodBitEncoding (nodeLB G k) fCtxBits)
    (listBitEncoding PortB) := dropP (natProgram 1) row
  ifProgram (isNilProgram row) node
    ((appP tl (singleProgram hd)).fanout ((rotPayLP tab lt).comp (c.fanout (hd.fanout (tl.fanout pay)))))

/-- Running the program `rotClientProgram tab lt` on `(x, c)` returns `rotStepL tab lt c x`. -/
theorem rotClientProgram_run (x : NodeL G k) (c : FCtx) : (rotClientProgram tab lt).run (x, c) = rotStepL tab lt c x := by
  obtain ⟨row, q⟩ := x
  simp only [rotClientProgram]
  rw [ifProgram_run]
  cases row with
  | nil => simp [isNilProgram_run, rotStepL]
  | cons p row =>
    simp only [isNilProgram_run, Program.comp_run, Program.fanout_run, appP_run, singleProgram_run, dropP_run, getDP_run,
      natProgram_run, rotPayLP_run]
    simp [rotStepL]

/-- The constant of the cap of the rotation. -/
def rotCapC : ℕ := 4000 * capT tab lt ^ 2

/-- The input of a rotation by markers: the context, the markers and the node. -/
abbrev RotKIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × (List (ℕ × Bool) × NodeL G k)

/-- The encoding of the input of a rotation by markers. -/
abbrev rotKInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (RotKIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding (listBitEncoding PortB) (nodeLB G k))

/-- **The rotation of a node by as many ports as there are markers**, a bounded fold of single rotations. -/
def rotKLP : Program (RotKIn G k) (NodeL G k) (rotKInB G k) (nodeLB G k) :=
  (boundedFold (nodeLB G k) fCtxBits (rotClientProgram tab lt) ([], dPay) (rotCapC tab lt) 3).comp
    (((projectSecond _ _).comp (projectSecond fCtxBits _)).fanout
      (mapWithProgram ((projectFirst _ _).comp (projectSecond fCtxBits _)) (inProgram (projectFirst fCtxBits _))))

/-- Mapping to a constant is replicating it. -/
theorem map_const_eq_replicate {α β : Type} (l : List α) (b : β) : l.map (fun _ => b) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

/-- A prefix of a replicated list is replicated. -/
theorem eq_replicate_of_append {β : Type} {consumed remaining : List β} {b : β} {n : ℕ}
    (h : List.replicate n b = consumed ++ remaining) : consumed = List.replicate consumed.length b :=
  List.eq_replicate_iff.mpr ⟨rfl, fun _ hx => List.eq_of_mem_replicate (h ▸ List.mem_append_left _ hx)⟩

/-- Running the program `rotKLP tab lt` on `(c, (markers, x))` returns `rotKL tab lt c
markers.length x`. -/
theorem rotKLP_run (c : FCtx) (markers : List (ℕ × Bool)) (x : NodeL G k) :
    (rotKLP tab lt).run (c, (markers, x)) = rotKL tab lt c markers.length x := by
  have hm : (markers.map fun a => (inProgram (eA := PortB) (projectFirst fCtxBits
      (prodBitEncoding (listBitEncoding PortB) (nodeLB G k)))).run (a, (c, (markers, x)))) =
      List.replicate markers.length c := by
    rw [← map_const_eq_replicate]; rfl
  simp only [rotKLP, Program.comp_run, Program.fanout_run, mapWithProgram_run, projectSecond_run, projectFirst_run]
  rw [hm, boundedFold_run]
  · have e : (fun s x => (rotClientProgram tab lt).run (s, x)) = fun s c' => rotStepL tab lt c' s := by
      funext s c'
      exact rotClientProgram_run tab lt s c'
    rw [e, foldl_rotStepL]
  · intro consumed remaining hsplit
    have hc := eq_replicate_of_append hsplit
    have e : stateAfter (rotClientProgram tab lt).run x consumed = rotKL tab lt c consumed.length x := by
      rw [stateAfter]
      have e' : (fun s x => (rotClientProgram tab lt).run (s, x)) = fun s c' => rotStepL tab lt c' s := by
        funext s c'
        exact rotClientProgram_run tab lt s c'
      rw [e', hc, foldl_rotStepL, List.length_replicate]
    rw [e]
    set s := (prodBitEncoding (nodeLB G k) (listBitEncoding fCtxBits)).size (x, List.replicate markers.length c)
    have hs : s = 2 * (nodeLB G k).size x + 1 + (listBitEncoding fCtxBits).size (List.replicate markers.length c) :=
      prodBitEncoding_size _ _ _
    have hlen : consumed.length ≤ s := by
      have h1 := length_le_listBitEncodingSize fCtxBits (List.replicate markers.length c)
      have h2 : consumed.length ≤ (List.replicate markers.length c).length := by rw [hsplit]; simp
      omega
    have hT : 1 ≤ capT tab lt := by unfold capT; omega
    have one : 1 ≤ (s + 1) ^ 3 * capT tab lt ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rcases Nat.eq_zero_or_pos consumed.length with h0 | hpos
    · rw [h0]
      show (nodeLB G k).size x ≤ rotCapC tab lt * (s + 1) ^ 3
      have : (s + 1) ^ 3 ≥ s + 1 := Nat.le_self_pow (by norm_num) _
      unfold rotCapC
      have h1 : (nodeLB G k).size x ≤ (s + 1) ^ 3 := by omega
      have h2 : 1 ≤ 4000 * capT tab lt ^ 2 := by
        have := Nat.one_le_pow 2 (capT tab lt) hT
        omega
      calc (nodeLB G k).size x ≤ (s + 1) ^ 3 := h1
        _ = 1 * (s + 1) ^ 3 := (one_mul _).symm
        _ ≤ 4000 * capT tab lt ^ 2 * (s + 1) ^ 3 := Nat.mul_le_mul_right _ h2
    · have hcmem : c ∈ List.replicate markers.length c := by
        rw [hsplit]
        refine List.mem_append_left _ ?_
        rw [hc]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      have hcs : fCtxBits.size c ≤ s := by
        have := elementSize_le_listBitEncodingSize fCtxBits hcmem
        omega
      have cap := rotKL_cap tab lt c x consumed.length s (by omega) hcs hlen
      unfold rotCapC
      calc (nodeLB G k).size (rotKL tab lt c consumed.length x) ≤ 4000 * ((s + 1) ^ 3 * capT tab lt ^ 2) := cap
        _ = 4000 * capT tab lt ^ 2 * (s + 1) ^ 3 := by ring

end Rot

/-! ## The fusion and the cap steps -/

section Steps

/-- The input of a fusion: the context, the port, the two nodes. -/
abbrev FuseLIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × ((ℕ × Bool) × (NodeL G k × NodeL G k))

/-- The encoding of the input of a fusion. -/
abbrev fuseLInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (FuseLIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding PortB (prodBitEncoding (nodeLB G k) (nodeLB G k)))

/-- The position of a port in a row. -/
def portIdxProgram {I : Type} {eI : BitEncoding I} (p : Program I (ℕ × Bool) eI PortB)
    (row : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) : Program I ℕ eI NB :=
  (firstIndexFramedList PortB).comp (p.fanout row)

/-- Running the program `portIdxProgram p row` on `i` returns `(row.run i).idxOf (p.run i)`. -/
@[simp] theorem portIdxProgram_run {I : Type} {eI : BitEncoding I} (p : Program I (ℕ × Bool) eI PortB)
    (row : Program I (List (ℕ × Bool)) eI (listBitEncoding PortB)) (i : I) :
    (portIdxProgram p row).run i = (row.run i).idxOf (p.run i) := rfl

/-- The prefix before the index of `p` has that index as length. -/
theorem length_take_idxOf (row : List (ℕ × Bool)) (p : ℕ × Bool) : (row.take (row.idxOf p)).length = row.idxOf p := by
  rw [List.length_take]
  exact min_eq_left List.idxOf_le_length

/-- The two rotated nodes of a fusion: the second node rotated past the other end of the ribbon, the first to it. -/
def fuseRotProgram : Program (FuseLIn G k) (NodeL G k × NodeL G k) (fuseLInB G k)
    (prodBitEncoding (nodeLB G k) (nodeLB G k)) :=
  let c : Program (FuseLIn G k) FCtx (fuseLInB G k) fCtxBits := projectFirst _ _
  let p : Program (FuseLIn G k) (ℕ × Bool) (fuseLInB G k) PortB := (projectFirst _ _).comp (projectSecond _ _)
  let x : Program (FuseLIn G k) (NodeL G k) (fuseLInB G k) (nodeLB G k) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let y : Program (FuseLIn G k) (NodeL G k) (fuseLInB G k) (nodeLB G k) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let xrow : Program (FuseLIn G k) (List (ℕ × Bool)) (fuseLInB G k) (listBitEncoding PortB) := (projectFirst _ _).comp x
  let yrow : Program (FuseLIn G k) (List (ℕ × Bool)) (fuseLInB G k) (listBitEncoding PortB) := (projectFirst _ _).comp y
  ((rotKLP tab lt).comp (c.fanout ((appP (takeP (portIdxProgram (matePort.comp p) yrow) yrow) (singleProgram p)).fanout y))).fanout
    ((rotKLP tab lt).comp (c.fanout ((takeP (portIdxProgram p xrow) xrow).fanout x)))

/-- Running the fusion rotation program rotates both nodes to bring the fused ports to the ends. -/
theorem fuseRotProgram_run (c : FCtx) (p : ℕ × Bool) (x y : NodeL G k) :
    (fuseRotProgram tab lt).run (c, (p, (x, y))) =
      (rotKL tab lt c (y.1.idxOf (Direct.mate p) + 1) y, rotKL tab lt c (x.1.idxOf p) x) := by
  simp only [fuseRotProgram, Program.comp_run, Program.fanout_run, rotKLP_run, appP_run, takeP_run, singleProgram_run,
    portIdxProgram_run, matePort_run]
  simp only [projectFirst_run, projectSecond_run, List.length_append, List.length_singleton, length_take_idxOf]

/-- **The fusion of two nodes along a ribbon** (`fuseL`). -/
def fuseLP : Program (FuseLIn G k) (NodeL G k) (fuseLInB G k) (nodeLB G k) :=
  let J := prodBitEncoding (prodBitEncoding (nodeLB G k) (nodeLB G k)) (fuseLInB G k)
  let Y : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (NodeL G k) J (nodeLB G k) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let X : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (NodeL G k) J (nodeLB G k) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let c : Program ((NodeL G k × NodeL G k) × FuseLIn G k) FCtx J fCtxBits := (projectFirst _ _).comp (projectSecond _ _)
  let p : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (ℕ × Bool) J PortB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let L : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (List (ℕ × Bool)) J (listBitEncoding PortB) :=
    (dropLastFramedList PortB).comp ((projectFirst _ _).comp Y)
  let R : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (List (ℕ × Bool)) J (listBitEncoding PortB) :=
    dropP (natProgram 1) ((projectFirst _ _).comp X)
  let final : Program ((NodeL G k × NodeL G k) × FuseLIn G k) (NodeL G k) J (nodeLB G k) :=
    (appP L R).fanout (capPayLP c p L R ((tensorPayLP tab lt).comp (c.fanout
      (((projectSecond _ _).comp Y).fanout ((projectSecond _ _).comp X)))))
  final.comp ((fuseRotProgram tab lt).fanout (Program.identity _))

/-- Running the program `fuseLP tab lt` on `(c, (p, (x, y)))` returns `fuseL tab lt c p x y`. -/
theorem fuseLP_run (c : FCtx) (p : ℕ × Bool) (x y : NodeL G k) :
    (fuseLP tab lt).run (c, (p, (x, y))) = fuseL tab lt c p x y := by
  simp only [fuseLP, Program.comp_run, Program.fanout_run, Program.identity_run, fuseRotProgram_run, appP_run,
    dropLastFramedList_run, dropP_run, natProgram_run, capPayLP_run tab, tensorPayLP_run, projectFirst_run,
    projectSecond_run]
  simp only [fuseL, List.drop_one]

/-- The input of a cap step: the context, the port, the node. -/
abbrev CapLIn (G : Type) [CommGroup G] (k : ℕ) := FCtx × ((ℕ × Bool) × NodeL G k)

/-- The encoding of the input of a cap step. -/
abbrev capLInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (CapLIn G k) :=
  prodBitEncoding fCtxBits (prodBitEncoding PortB (nodeLB G k))

/-- **The cap of a ribbon with adjacent ends at one node** (`capLoopL`). -/
def capLoopLP : Program (CapLIn G k) (NodeL G k) (capLInB G k) (nodeLB G k) :=
  let J := prodBitEncoding (nodeLB G k) (capLInB G k)
  let X : Program (NodeL G k × CapLIn G k) (NodeL G k) J (nodeLB G k) := projectFirst _ _
  let c : Program (NodeL G k × CapLIn G k) FCtx J fCtxBits := (projectFirst _ _).comp (projectSecond _ _)
  let p : Program (NodeL G k × CapLIn G k) (ℕ × Bool) J PortB :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let D : Program (NodeL G k × CapLIn G k) (List (ℕ × Bool)) J (listBitEncoding PortB) :=
    dropP (natProgram 2) ((projectFirst _ _).comp X)
  let final : Program (NodeL G k × CapLIn G k) (NodeL G k) J (nodeLB G k) :=
    D.fanout (capPayLP c (matePort.comp p) (constant _ _ []) D ((projectSecond _ _).comp X))
  let cI : Program (CapLIn G k) FCtx (capLInB G k) fCtxBits := projectFirst _ _
  let pI : Program (CapLIn G k) (ℕ × Bool) (capLInB G k) PortB := (projectFirst _ _).comp (projectSecond _ _)
  let xI : Program (CapLIn G k) (NodeL G k) (capLInB G k) (nodeLB G k) := (projectSecond _ _).comp (projectSecond _ _)
  final.comp (((rotKLP tab lt).comp (cI.fanout ((takeP (portIdxProgram pI ((projectFirst _ _).comp xI))
    ((projectFirst _ _).comp xI)).fanout xI))).fanout (Program.identity _))

/-- Running the program `capLoopLP tab lt` on `(c, (p, x))` returns `capLoopL tab lt c p x`. -/
theorem capLoopLP_run (c : FCtx) (p : ℕ × Bool) (x : NodeL G k) :
    (capLoopLP tab lt).run (c, (p, x)) = capLoopL tab lt c p x := by
  simp only [capLoopLP, Program.comp_run, Program.fanout_run, Program.identity_run, rotKLP_run, takeP_run,
    portIdxProgram_run, dropP_run, natProgram_run, capPayLP_run tab, constant_run, matePort_run, projectFirst_run,
    projectSecond_run, length_take_idxOf]
  rfl

end Steps

/-! ## The elimination -/

section Elim

/-- The input of a step of the elimination: the nodes and the context. -/
abbrev ElimIn (G : Type) [CommGroup G] (k : ℕ) := List (NodeL G k) × FCtx

/-- The encoding of the input of a step of the elimination. -/
abbrev elimInB (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) : BitEncoding (ElimIn G k) :=
  prodBitEncoding (nodesLB G k) fCtxBits

/-- **One step of the greedy elimination** (`elimStepL`). -/
def elimStepLP : Program (ElimIn G k) (List (NodeL G k)) (elimInB G k) (nodesLB G k) :=
  let I := elimInB G k
  let FB := prodBitEncoding PortB (prodBitEncoding (nodeLB G k) (prodBitEncoding (nodeLB G k) (nodesLB G k)))
  let CB := prodBitEncoding PortB (prodBitEncoding (nodeLB G k) (nodesLB G k))
  let nodes : Program (ElimIn G k) (List (NodeL G k)) I (nodesLB G k) := projectFirst _ _
  let fused : Program (((ℕ × Bool) × NodeL G k × NodeL G k × List (NodeL G k)) × ElimIn G k) (List (NodeL G k))
      (prodBitEncoding FB I) (nodesLB G k) :=
    let q : Program (((ℕ × Bool) × NodeL G k × NodeL G k × List (NodeL G k)) × ElimIn G k)
      ((ℕ × Bool) × NodeL G k × NodeL G k × List (NodeL G k)) (prodBitEncoding FB I) FB := projectFirst _ _
    consP ((fuseLP tab lt).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout
        (((projectFirst _ _).comp q).fanout (((projectFirst _ _).comp ((projectSecond _ _).comp q)).fanout
          ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp q)))))))
      ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp q)))
  let capped : Program (((ℕ × Bool) × NodeL G k × List (NodeL G k)) × ElimIn G k) (List (NodeL G k))
      (prodBitEncoding CB I) (nodesLB G k) :=
    let q : Program (((ℕ × Bool) × NodeL G k × List (NodeL G k)) × ElimIn G k)
      ((ℕ × Bool) × NodeL G k × List (NodeL G k)) (prodBitEncoding CB I) CB := projectFirst _ _
    consP ((capLoopLP tab lt).comp (((projectSecond _ _).comp (projectSecond _ _)).fanout
        (((projectFirst _ _).comp q).fanout ((projectFirst _ _).comp ((projectSecond _ _).comp q)))))
      ((projectSecond _ _).comp ((projectSecond _ _).comp q))
  optCase ((fuseSplitGP (payLB G k) dPay).comp nodes) ((0, false), ([], dPay), ([], dPay), []) fused
    (optCase ((capSplitGP (payLB G k) dPay).comp nodes) ((0, false), ([], dPay), []) capped nodes)

/-- Running the program `elimStepLP tab lt` on `(nodes, c)` returns `elimStepL tab lt c nodes`. -/
theorem elimStepLP_run (nodes : List (NodeL G k)) (c : FCtx) :
    (elimStepLP tab lt).run (nodes, c) = elimStepL tab lt c nodes := by
  simp only [elimStepLP]
  rw [optCase_run]
  simp only [Program.comp_run, projectFirst_run, fuseSplitGP_run]
  unfold elimStepL
  cases fuseSplit nodes with
  | some q =>
    obtain ⟨p, x, y, rest⟩ := q
    simp only [consP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, fuseLP_run]
  | none =>
    simp only
    rw [optCase_run]
    simp only [Program.comp_run, projectFirst_run, capSplitGP_run]
    cases capSplit nodes with
    | some q =>
      obtain ⟨p, x, rest⟩ := q
      simp only [consP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
        capLoopLP_run]
    | none => rfl

omit [Fintype (CommGroup.torsion G)] in
/-- Folding the elimination step over `n` copies of the context is the elimination. -/
theorem foldl_elimStepL (c : FCtx) : ∀ (n : ℕ) (nodes : List (NodeL G k)),
    (List.replicate n c).foldl (fun s c' => elimStepL tab lt c' s) nodes = eliminateL tab lt c n nodes
  | 0, _ => rfl
  | n + 1, nodes => by
    rw [List.replicate_succ, List.foldl_cons, foldl_elimStepL c n, eliminateL]

/-- The constant of the cap of the elimination. -/
def elimCapC : ℕ := 30000 * capT tab lt ^ 2

/-- **The greedy elimination**, one step per marker: a bounded fold of the steps. -/
def eliminateLP : Program (List (NodeL G k) × (FCtx × List ℕ)) (List (NodeL G k))
    (prodBitEncoding (nodesLB G k) (prodBitEncoding fCtxBits nsB)) (nodesLB G k) :=
  (boundedFold (nodesLB G k) fCtxBits (elimStepLP tab lt) [] (elimCapC tab lt) 5).comp
    ((projectFirst _ _).fanout (mapWithProgram ((projectSecond _ _).comp (projectSecond _ _))
      (inProgram ((projectFirst _ _).comp (projectSecond _ _)))))

/-- Running the program `eliminateLP tab lt` on `(nodes, (c, markers))` returns `eliminateL tab lt c
markers.length nodes`. -/
theorem eliminateLP_run (nodes : List (NodeL G k)) (c : FCtx) (markers : List ℕ) :
    (eliminateLP tab lt).run (nodes, (c, markers)) = eliminateL tab lt c markers.length nodes := by
  have hm : (markers.map fun a => (inProgram (eA := NB) ((projectFirst fCtxBits nsB).comp (projectSecond (nodesLB G k)
      (prodBitEncoding fCtxBits nsB)))).run (a, (nodes, (c, markers)))) = List.replicate markers.length c := by
    rw [← map_const_eq_replicate]; rfl
  simp only [eliminateLP, Program.comp_run, Program.fanout_run, mapWithProgram_run, projectSecond_run, projectFirst_run]
  rw [hm, boundedFold_run]
  · have e : (fun s x => (elimStepLP tab lt).run (s, x)) = fun s c' => elimStepL tab lt c' s := by
      funext s c'
      exact elimStepLP_run tab lt s c'
    rw [e, foldl_elimStepL]
  · intro consumed remaining hsplit
    have hc := eq_replicate_of_append hsplit
    have e : stateAfter (elimStepLP tab lt).run nodes consumed = eliminateL tab lt c consumed.length nodes := by
      rw [stateAfter]
      have e' : (fun s x => (elimStepLP tab lt).run (s, x)) = fun s c' => elimStepL tab lt c' s := by
        funext s c'
        exact elimStepLP_run tab lt s c'
      rw [e', hc, foldl_elimStepL, List.length_replicate]
    rw [e]
    set s := (prodBitEncoding (nodesLB G k) (listBitEncoding fCtxBits)).size
      (nodes, List.replicate markers.length c)
    have hs : s = 2 * (nodesLB G k).size nodes + 1 +
        (listBitEncoding fCtxBits).size (List.replicate markers.length c) := prodBitEncoding_size _ _ _
    have hlen : consumed.length ≤ s := by
      have h1 := length_le_listBitEncodingSize fCtxBits (List.replicate markers.length c)
      have h2 : consumed.length ≤ (List.replicate markers.length c).length := by rw [hsplit]; simp
      omega
    have hT : 1 ≤ capT tab lt := by unfold capT; omega
    have one : 1 ≤ (s + 1) ^ 5 * capT tab lt ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rcases Nat.eq_zero_or_pos consumed.length with h0 | hpos
    · rw [h0]
      show (nodesLB G k).size nodes ≤ elimCapC tab lt * (s + 1) ^ 5
      have : (s + 1) ^ 5 ≥ s + 1 := Nat.le_self_pow (by norm_num) _
      unfold elimCapC
      have h1 : (nodesLB G k).size nodes ≤ (s + 1) ^ 5 := by omega
      have h2 : 1 ≤ 30000 * capT tab lt ^ 2 := by
        have := Nat.one_le_pow 2 (capT tab lt) hT
        omega
      calc (nodesLB G k).size nodes ≤ (s + 1) ^ 5 := h1
        _ = 1 * (s + 1) ^ 5 := (one_mul _).symm
        _ ≤ 30000 * capT tab lt ^ 2 * (s + 1) ^ 5 := Nat.mul_le_mul_right _ h2
    · have hcmem : c ∈ List.replicate markers.length c := by
        rw [hsplit]
        refine List.mem_append_left _ ?_
        rw [hc]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      have hcs : fCtxBits.size c ≤ s := by
        have := elementSize_le_listBitEncodingSize fCtxBits hcmem
        omega
      have cap := eliminateL_cap tab lt c nodes consumed.length s (by omega) hcs hlen
      unfold elimCapC
      calc (nodesLB G k).size (eliminateL tab lt c consumed.length nodes) ≤
          30000 * ((s + 1) ^ 5 * capT tab lt ^ 2) := cap
        _ = 30000 * capT tab lt ^ 2 * (s + 1) ^ 5 := by ring

end Elim

/-! ## The closing -/

section Close

/-- One step of the closing: a node juxtaposed in front of the juxtaposition of the nodes after it. -/
def closeStepL (c : FCtx) (x acc : NodeL G k) : NodeL G k := (x.1 ++ acc.1, tensorPayL tab lt c x.2 acc.2)

omit [Fintype (CommGroup.torsion G)] in
/-- Folding the close step from the right over the nodes is closing them. -/
theorem closeL_foldr (c : FCtx) : ∀ nodes : List (NodeL G k),
    nodes.foldr (closeStepL tab lt c) (closeL tab lt c []) = closeL tab lt c nodes
  | [] => rfl
  | x :: xs => by
    rw [List.foldr_cons, closeL_foldr c xs]
    rfl

omit [Fintype (CommGroup.torsion G)] in
/-- Folding the close step from the left over the nodes is closing the reversed list. -/
theorem foldl_closeStepL (c : FCtx) (zs : List (NodeL G k)) :
    (zs.map fun x => (x, c)).foldl (fun acc e => closeStepL tab lt e.2 e.1 acc) (closeL tab lt c []) =
      closeL tab lt c zs.reverse := by
  rw [List.foldl_map, List.foldl_eq_foldr_reverse]
  exact closeL_foldr tab lt c zs.reverse

/-- The client of the closing. -/
def closeClientProgram : Program (NodeL G k × (NodeL G k × FCtx)) (NodeL G k)
    (prodBitEncoding (nodeLB G k) (prodBitEncoding (nodeLB G k) fCtxBits)) (nodeLB G k) :=
  let acc : Program (NodeL G k × (NodeL G k × FCtx)) (NodeL G k)
    (prodBitEncoding (nodeLB G k) (prodBitEncoding (nodeLB G k) fCtxBits)) (nodeLB G k) := projectFirst _ _
  let x : Program (NodeL G k × (NodeL G k × FCtx)) (NodeL G k)
    (prodBitEncoding (nodeLB G k) (prodBitEncoding (nodeLB G k) fCtxBits)) (nodeLB G k) :=
    (projectFirst _ _).comp (projectSecond _ _)
  let c : Program (NodeL G k × (NodeL G k × FCtx)) FCtx
    (prodBitEncoding (nodeLB G k) (prodBitEncoding (nodeLB G k) fCtxBits)) fCtxBits :=
    (projectSecond _ _).comp (projectSecond _ _)
  (appP ((projectFirst _ _).comp x) ((projectFirst _ _).comp acc)).fanout
    ((tensorPayLP tab lt).comp (c.fanout (((projectSecond _ _).comp x).fanout ((projectSecond _ _).comp acc))))

/-- Running the program `closeClientProgram tab lt` on `(acc, (x, c))` returns `closeStepL tab lt c x
acc`. -/
theorem closeClientProgram_run (acc x : NodeL G k) (c : FCtx) :
    (closeClientProgram tab lt).run (acc, (x, c)) = closeStepL tab lt c x acc := by
  simp only [closeClientProgram, Program.comp_run, Program.fanout_run, appP_run, projectFirst_run, projectSecond_run,
    tensorPayLP_run]
  rfl

/-- The constant of the cap of the closing. -/
def closeCapC : ℕ := 13300 * capT tab lt ^ 2

/-- **The juxtaposition of the nodes** (`closeL`), a bounded fold over the nodes from the last. -/
def closeLP : Program (FCtx × List (NodeL G k)) (NodeL G k) (prodBitEncoding fCtxBits (nodesLB G k)) (nodeLB G k) :=
  let c : Program (FCtx × List (NodeL G k)) FCtx (prodBitEncoding fCtxBits (nodesLB G k)) fCtxBits := projectFirst _ _
  let init : Program (FCtx × List (NodeL G k)) (NodeL G k) (prodBitEncoding fCtxBits (nodesLB G k)) (nodeLB G k) :=
    (constant _ (listBitEncoding PortB) []).fanout (mkPayProgram (exprIdProgram (ctxLenProgram c)) (constant _ optNB none)
      (constant _ optNB none) (constant _ LB 1))
  (boundedFold (nodeLB G k) (prodBitEncoding (nodeLB G k) fCtxBits) (closeClientProgram tab lt) ([], dPay)
    (closeCapC tab lt) 4).comp
    (init.fanout (mapWithProgram (revProgram (projectSecond _ _)) ((entProgram (nodeLB G k)).fanout (inProgram c))))

/-- Running the program `closeLP tab lt` on `(c, nodes)` returns `closeL tab lt c nodes`. -/
theorem closeLP_run (c : FCtx) (nodes : List (NodeL G k)) :
    (closeLP tab lt).run (c, nodes) = closeL tab lt c nodes := by
  have hinit : (([] : List (ℕ × Bool)), ((Expr.identity c.1, none, none, 1) : PayL G k)) = closeL tab lt c [] := rfl
  simp only [closeLP, Program.comp_run, Program.fanout_run, mapWithProgram_run, revProgram_run, projectSecond_run,
    projectFirst_run, constant_run, mkPayProgram_run, exprIdProgram_run, ctxLenProgram_run, entProgram_run, inProgram_run]
  rw [hinit, boundedFold_run]
  · have e : (fun s x => (closeClientProgram tab lt).run (s, x)) = fun acc e => closeStepL tab lt e.2 e.1 acc := by
      funext s x
      exact closeClientProgram_run tab lt s x.1 x.2
    rw [e, foldl_closeStepL, List.reverse_reverse]
  · intro consumed remaining hsplit
    set entries := nodes.reverse.map fun x => (x, c) with hentries
    have e : stateAfter (closeClientProgram tab lt).run (closeL tab lt c []) consumed =
        closeL tab lt c (consumed.map Prod.fst).reverse := by
      rw [stateAfter]
      have e' : (fun s x => (closeClientProgram tab lt).run (s, x)) = fun acc e => closeStepL tab lt e.2 e.1 acc := by
        funext s x
        exact closeClientProgram_run tab lt s x.1 x.2
      have hcons : consumed = (consumed.map Prod.fst).map fun x => (x, c) := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id consumed]
        refine List.map_congr_left fun e he => ?_
        have : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp this
        rfl
      rw [e', hcons, foldl_closeStepL, List.map_map]
      simp [Function.comp_def]
    rw [e]
    set s := (prodBitEncoding (nodeLB G k) (listBitEncoding (prodBitEncoding (nodeLB G k) fCtxBits))).size
      (closeL tab lt c [], entries)
    have hs : s = 2 * (nodeLB G k).size (closeL tab lt c []) + 1 +
        (listBitEncoding (prodBitEncoding (nodeLB G k) fCtxBits)).size entries := prodBitEncoding_size _ _ _
    have hT : 1 ≤ capT tab lt := by unfold capT; omega
    have one : 1 ≤ (s + 1) ^ 4 * capT tab lt ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsub : List.Sublist consumed entries := by rw [hsplit]; exact List.sublist_append_left _ _
    set ys := (consumed.map Prod.fst).reverse with hys
    have hysub : ∀ y ∈ ys, (y, c) ∈ entries := by
      intro y hy
      rw [hys, List.mem_reverse] at hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp (hsub.subset he)
      exact hsub.subset he
    rcases Nat.eq_zero_or_pos consumed.length with h0 | hpos
    · have : consumed = [] := List.eq_nil_of_length_eq_zero h0
      subst this
      show (nodeLB G k).size (closeL tab lt c []) ≤ closeCapC tab lt * (s + 1) ^ 4
      have : (s + 1) ^ 4 ≥ s + 1 := Nat.le_self_pow (by norm_num) _
      unfold closeCapC
      have h1 : (nodeLB G k).size (closeL tab lt c []) ≤ (s + 1) ^ 4 := by omega
      have h2 : 1 ≤ 13300 * capT tab lt ^ 2 := by
        have := Nat.one_le_pow 2 (capT tab lt) hT
        omega
      calc (nodeLB G k).size (closeL tab lt c []) ≤ (s + 1) ^ 4 := h1
        _ = 1 * (s + 1) ^ 4 := (one_mul _).symm
        _ ≤ 13300 * capT tab lt ^ 2 * (s + 1) ^ 4 := Nat.mul_le_mul_right _ h2
    · obtain ⟨e₀, he₀⟩ := List.exists_mem_of_length_pos hpos
      have hcmem : (e₀.1, c) ∈ entries := by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp (hsub.subset he₀)
        exact hsub.subset he₀
      have hcs : fCtxBits.size c ≤ s := by
        have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding (nodeLB G k) fCtxBits) hcmem
        rw [prodBitEncoding_size] at h1
        dsimp only at h1
        omega
      have hx : ∀ y ∈ ys, (nodeLB G k).size y ≤ s := fun y hy => by
        have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding (nodeLB G k) fCtxBits) (hysub y hy)
        rw [prodBitEncoding_size] at h1
        dsimp only at h1
        omega
      have hsum : ∀ f : NodeL G k → ℕ, (∀ y, f y ≤ (nodeLB G k).size y) → (ys.map f).sum ≤ s := by
        intro f hf
        have h1 := CompileProg.sum_le_listSize (prodBitEncoding (nodeLB G k) fCtxBits) (fun e => f e.1) (fun e => by
          rw [prodBitEncoding_size]; have := hf e.1; omega) entries
        have h2 : (ys.map f).sum = (consumed.map fun e => f e.1).sum := by
          rw [hys, List.map_reverse, List.sum_reverse, List.map_map]
          rfl
        have h3 : (consumed.map fun e => f e.1).sum ≤ (entries.map fun e => f e.1).sum :=
          (hsub.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
        omega
      have hP : lPorts ys ≤ s := hsum (fun y => y.1.length) (fun y => by
        obtain ⟨row, q⟩ := y
        show row.length ≤ (prodBitEncoding (listBitEncoding PortB) (payLB G k)).size (row, q)
        rw [prodBitEncoding_size]
        have := length_le_listBitEncodingSize PortB row
        dsimp only
        omega)
      have hS : lSize ys ≤ s := hsum (fun y => y.2.1.nodeCount) (fun y => by
        obtain ⟨row, map, rest⟩ := y
        show map.nodeCount ≤ (prodBitEncoding (listBitEncoding PortB) (payLB G k)).size (row, (map, rest))
        simp only [prodBitEncoding_size]
        have := nodeCount_le_exprSize map
        omega)
      have hlen : ys.length ≤ s := by
        have h1 := length_le_listBitEncodingSize (prodBitEncoding (nodeLB G k) fCtxBits) entries
        have h2 : ys.length ≤ entries.length := by
          rw [hys, List.length_reverse, List.length_map]; exact hsub.length_le
        omega
      have cap := closeL_cap tab lt c ys s hx hP hS hlen hcs
      unfold closeCapC
      calc (nodeLB G k).size (closeL tab lt c ys) ≤ 13300 * ((s + 1) ^ 4 * capT tab lt ^ 2) := cap
        _ = 13300 * capT tab lt ^ 2 * (s + 1) ^ 4 := by ring

end Close

end SymPlGH.Record.Direct.CoreProg
