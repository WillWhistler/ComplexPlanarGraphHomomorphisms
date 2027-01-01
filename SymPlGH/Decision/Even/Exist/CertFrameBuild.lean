module

public import SymPlGH.Decision.Even.Exist.CertFrameTerms
public import SymPlGH.Decision.Even.Bound.EvenBound

/-!
# The frame of the construction at FRT

Theorem 42.2, the construction at FRT: the integer data of the even
certificate constructed at FRT, from the numbers of the construction (`FrameNums`): the colours, the replica base and
the grades; the bank letters of both shores with the outputs of their products and transports; the terms of the
junctions and of the edge coupon; the vertex coupons with their grades, field pairs and terms; the dimensions of the
letters; the names with their dimensions, the numbers and codes of the blocks of the decompositions and the paths of
the names.

The letters of the frame (`FrameNums.frame`) are the strings of the two shores, one per grade, then the bank letters
of both shores, then one letter per vertex coupon for the word of its decoder. Every bank letter carries two currents,
one per orientation, dual to each other (`curIdx`). The products are those of all ordered pairs of currents of one
shore, the transports those of every oriented letter and current, each with the current of its output letter in the
first orientation. The completion generators are those of every name or the unit, oriented letter and block
(`genKeys`); their terms are put in afterwards (`CertFrame.withTerms`).

When the numbers are well formed at a cyclic datum (`NumsOK`), the frame with the terms of its generators is well
formed (`frameOK_of`), and when they satisfy the counts of the construction (`NumsCounts`) the frame satisfies the
counts of the input bound (`frameCounts_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound
open scoped BigOperators

/-- **The numbers of the construction at FRT** (Theorem 42.2): the colours `q`, the replica base `q₀`, the grades
`N`; the number of bank letters of each shore; the bank letter of the output of a product of two oriented bank
letters of a shore and of a transport of an oriented bank letter through an oriented letter; the terms of the
junctions and of the edge coupon; the vertex coupons of each shore (grade, field pair, term); the dimensions of the
letters; the names with their dimensions; the numbers and codes of the blocks; the paths of the names. -/
structure FrameNums where
  q : ℕ
  q₀ : ℕ
  N : ℕ
  nB : Bool → ℕ
  pOut : Bool → ℕ → Bool → ℕ → Bool → ℕ
  tOut : Letter → Bool → ℕ → Bool → ℕ
  jnT : Bool → ℕ → FTerm
  edgeT : FTerm
  vsel : Bool → List (ℕ × ℕ × FTerm)
  ldim : ℕ → ℕ
  nN : ℕ
  ndim : ℕ → ℕ
  bm : ℕ → ℕ → ℕ
  bcode : ℕ → ℕ → ℕ → ℕ
  path : ℕ → List (Letter × ℕ)

namespace FrameNums

variable (U : FrameNums)

/-! ### The letters and currents -/

/-- The number of bank letters of both shores. -/
def nBT : ℕ := U.nB false + U.nB true

/-- The offset of the bank letters of a shore among the bank letters of both shores. -/
def off (s : Bool) : ℕ := if s then U.nB false else 0

/-- The shore of a bank letter of both shores. -/
def shoreK (k : ℕ) : Bool := decide (U.nB false ≤ k)

/-- The number of a bank letter of both shores within its shore. -/
def mK (k : ℕ) : ℕ := k - U.off (U.shoreK k)

/-- The number of vertex coupons of a shore. -/
def nZ (sh : Bool) : ℕ := (U.vsel sh).length

/-- **The number of letters**: the strings of the grades of both shores, the bank letters and the letters of the
words of the decoders of the vertex coupons. -/
def nL : ℕ := 2 * U.N + U.nBT + U.nZ false + U.nZ true

/-- The letter of the string of a shore and a grade. -/
def xs (sh : Bool) (j : ℕ) : ℕ := (if sh then U.N else 0) + (j - 1)

/-- The letter of a bank letter of a shore. -/
def bankX (s : Bool) (m : ℕ) : ℕ := 2 * U.N + U.off s + m

/-- The letter of the word of the decoder of a vertex coupon. -/
def zX (sh : Bool) (n : ℕ) : ℕ := 2 * U.N + U.nBT + (if sh then U.nZ false else 0) + n

/-- **The current of a bank letter of a shore in an orientation.** -/
def curIdx (s : Bool) (m : ℕ) (o : Bool) : ℕ := 2 * (U.off s + m) + if o then 1 else 0

/-- The orientation of a current. -/
def oI (i : ℕ) : Bool := decide (i % 2 = 1)

/-- The dual current of a current. -/
def dualI (i : ℕ) : ℕ := if i % 2 = 1 then i - 1 else i + 1

/-- **The currents**: two per bank letter, one per orientation, dual to each other. -/
def curs : List (Bool × Letter × ℕ) :=
  (List.range (2 * U.nBT)).map fun i => (U.shoreK (i / 2), (2 * U.N + i / 2, oI i), dualI i)

/-- The output current of the product of two currents. -/
def prodO (i j : ℕ) : ℕ :=
  U.curIdx (U.shoreK (i / 2)) (U.pOut (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i) (U.mK (j / 2)) (oI j)) false

/-- **The products**: of every ordered pair of currents of one shore. -/
def prods : List (ℕ × ℕ × ℕ) :=
  (List.range (2 * U.nBT)).flatMap fun i =>
    ((List.range (2 * U.nBT)).filter fun j => U.shoreK (j / 2) = U.shoreK (i / 2)).map fun j => (i, j, U.prodO i j)

/-- The output current of the transport of a current through an oriented letter. -/
def transO (a : Letter) (i : ℕ) : ℕ := U.curIdx (U.shoreK (i / 2)) (U.tOut a (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i)) false

/-- **The transports**: of every current through every oriented letter. -/
def trans : List (Letter × ℕ × ℕ) :=
  (List.range U.nL).flatMap fun x => [false, true].flatMap fun b =>
    (List.range (2 * U.nBT)).map fun i => ((x, b), i, U.transO (x, b) i)

/-- **The vertex coupons**: their grades, pairs and terms, with the letters of the words of their decoders. -/
def vns (sh : Bool) : List FVn := (U.vsel sh).mapIdx fun n e => (e.1, e.2.1, U.zX sh n, e.2.2)

/-- **The completion generators**: every name or the unit, oriented letter and block. -/
def genKeys : List (ℕ × Letter × ℕ) :=
  (List.range (U.nN + 1)).flatMap fun k => (List.range U.nL).flatMap fun x => [false, true].flatMap fun b =>
    (List.range (U.bm k (pieceRem U.nN (x, b)))).map fun j => (k, (x, b), j)

/-- **The frame of the construction**, with no terms of the completion generators. -/
def frame : CertFrame where
  q := U.q
  q₀ := U.q₀
  N := U.N
  nN := U.nN
  ndim := U.ndim
  nL := U.nL
  ldim := U.ldim
  xs := U.xs
  curs := U.curs
  prods := U.prods
  trans := U.trans
  jnT := U.jnT
  vns := U.vns
  edgeT := U.edgeT
  bm := U.bm
  bcode := U.bcode
  path := U.path
  gens := U.genKeys.map fun key => (key, [])

/-! ### Reading the frame -/

/-- An in-range lookup in a list gives a member of the list. -/
theorem getD_mem {α : Type} {l : List α} {p : ℕ} (d : α) (hp : p < l.length) : l.getD p d ∈ l := by
  rw [List.getD_eq_getElem _ _ hp]
  exact List.getElem_mem hp

/-- Every member of a list is the lookup at some in-range position. -/
theorem exists_getD_eq {α : Type} {l : List α} {e : α} (d : α) (he : e ∈ l) : ∃ p < l.length, l.getD p d = e := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem he
  exact ⟨p, hp, by rw [List.getD_eq_getElem _ _ hp]⟩

/-- The built frame has `2 nBT` currents. -/
theorem nC_frame : U.frame.nC = 2 * U.nBT := by simp [CertFrame.nC, frame, curs]

/-- The `i`-th current of the built frame is the listed triple of shore, letter and dual index. -/
theorem cur_frame {i : ℕ} (hi : i < 2 * U.nBT) :
    U.frame.cur i = (U.shoreK (i / 2), (2 * U.N + i / 2, oI i), dualI i) := by
  show U.curs.getD i default = _
  rw [List.getD_eq_getElem _ _ (by simpa [curs] using hi)]
  simp [curs]

/-- The shore of the current index of a bank of shore `s` is `s`. -/
theorem shoreK_curIdx {s : Bool} {m : ℕ} (hm : m < U.nB s) (o : Bool) :
    U.shoreK (U.curIdx s m o / 2) = s := by
  have e : U.curIdx s m o / 2 = U.off s + m := by unfold curIdx; split_ifs <;> omega
  rw [e]
  unfold shoreK off
  cases s
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add, decide_eq_false_iff_not, not_le]
    exact hm
  · simp

/-- Every current index is below `2 nBT`. -/
theorem curIdx_lt {s : Bool} {m : ℕ} (hm : m < U.nB s) (o : Bool) : U.curIdx s m o < 2 * U.nBT := by
  unfold curIdx off nBT
  cases s <;> cases o <;> simp <;> omega

/-- The bank index of the `k`-th bank table is below the number of banks of its shore. -/
theorem mK_lt {k : ℕ} (hk : k < U.nBT) : U.mK k < U.nB (U.shoreK k) := by
  unfold mK off shoreK nBT at *
  by_cases h : U.nB false ≤ k
  · simp [h]; omega
  · simp [h]; omega

/-- The current at the index of `(s, m, o)` is the bank letter of `m` with its dual at `!o`. -/
theorem cur_curIdx {s : Bool} {m : ℕ} (hm : m < U.nB s) (o : Bool) :
    U.frame.cur (U.curIdx s m o) = (s, (U.bankX s m, o), U.curIdx s m (!o)) := by
  rw [U.cur_frame (U.curIdx_lt hm o), U.shoreK_curIdx hm o]
  have e : U.curIdx s m o / 2 = U.off s + m := by unfold curIdx; split_ifs <;> omega
  have eo : oI (U.curIdx s m o) = o := by unfold oI curIdx; cases o <;> simp
  have ed : dualI (U.curIdx s m o) = U.curIdx s m (!o) := by unfold dualI curIdx; cases o <;> simp
  rw [e, eo, ed, show 2 * U.N + (U.off s + m) = U.bankX s m by unfold bankX; omega]

/-- The built frame has `nZ sh` vertices on each shore. -/
theorem nV_frame (sh : Bool) : U.frame.nV sh = U.nZ sh := by
  simp [CertFrame.nV, frame, vns, nZ]

/-- The `n`-th vertex of the built frame is read from the vertex selection. -/
theorem vn_frame {sh : Bool} {n : ℕ} (hn : n < U.nZ sh) :
    U.frame.vn sh n = (((U.vsel sh).getD n default).1, ((U.vsel sh).getD n default).2.1, U.zX sh n,
      ((U.vsel sh).getD n default).2.2) := by
  show (U.vns sh).getD n default = _
  have hn' : n < (U.vns sh).length := by simpa [vns, nZ] using hn
  rw [List.getD_eq_getElem _ _ hn', List.getD_eq_getElem _ _ hn]
  simp only [vns, List.getElem_mapIdx]
  rfl

/-- The built frame has one generator for each generator key. -/
theorem nG_frame : U.frame.nG = U.genKeys.length := by simp [CertFrame.nG, frame]

/-- The key of the `g`-th generator of the built frame is the `g`-th generator key. -/
theorem gen_frame_fst {g : ℕ} (hg : g < U.genKeys.length) : (U.frame.gen g).1 = U.genKeys.getD g default := by
  show ((U.genKeys.map fun key => (key, ([] : List FTerm))).getD g default).1 = _
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map, List.getD_eq_getElem _ _ hg]

/-- A triple is a generator key exactly when its name, letter and block index are in range. -/
theorem mem_genKeys {key : ℕ × Letter × ℕ} :
    key ∈ U.genKeys ↔ key.1 ≤ U.nN ∧ key.2.1.1 < U.nL ∧ key.2.2 < U.bm key.1 (pieceRem U.nN key.2.1) := by
  obtain ⟨k, ⟨x, b⟩, j⟩ := key
  simp only [genKeys, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', x', hx', b', -, j', hj', rfl, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨by omega, hx', hj'⟩
  · rintro ⟨hk, hx, hj⟩
    exact ⟨k, by omega, x, hx, b, by cases b <;> simp, j, hj, rfl, ⟨rfl, rfl⟩, rfl⟩

/-! ### The terms -/

/-- A term of the frame is well formed when its vacua are the currents of bank letters of the shores `R` and `L` in
the second orientation. -/
theorem termOK_of {v : FTerm} (h₁ : ∀ i, v.1 = some i → ∃ m < U.nB true, i = U.curIdx true m true)
    (h₂ : ∀ i, v.2 = some i → ∃ m < U.nB false, i = U.curIdx false m true) : U.frame.TermOK v := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := h₁ i hi
    rw [U.nC_frame, U.cur_curIdx hm]
    exact ⟨U.curIdx_lt hm true, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := h₂ i hi
    rw [U.nC_frame, U.cur_curIdx hm]
    exact ⟨U.curIdx_lt hm true, rfl⟩

/-- A product of the frame is the product of two currents of one shore. -/
theorem prod_mem {p : ℕ} (hp : p < U.frame.nP) : ∃ i j, i < 2 * U.nBT ∧ j < 2 * U.nBT ∧
    U.shoreK (j / 2) = U.shoreK (i / 2) ∧ U.frame.prod p = (i, j, U.prodO i j) := by
  have hmem : U.frame.prod p ∈ U.prods := getD_mem _ hp
  simp only [prods, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨i, hi, j, ⟨hj, hs⟩, he⟩ := hmem
  exact ⟨i, j, hi, hj, hs, he.symm⟩

/-- A transport of the frame is the transport of a current through an oriented letter. -/
theorem tr_mem {t : ℕ} (ht : t < U.frame.nT) : ∃ x b i, x < U.nL ∧ i < 2 * U.nBT ∧
    U.frame.tr t = ((x, b), i, U.transO (x, b) i) := by
  have hmem : U.frame.tr t ∈ U.trans := getD_mem _ ht
  simp only [trans, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  obtain ⟨x, hx, b, -, i, hi, he⟩ := hmem
  exact ⟨x, b, i, hx, hi, he.symm⟩

/-! ### Well-formed numbers -/

/-- **The numbers are well formed** at the cyclic datum `d` with the terms `Tm` of the completion generators:
positive counts, the replica base and the labels of the datum, the grade modulus dividing twice the grades, letters
of positive dimension, outputs of products and transports among the bank letters, well-formed terms, the vertex
coupons covering the field pairs of the datum, blocks ending at names and not at the unit from a name, paths from the
unit of whole letters, and at least one term of every generator. -/
structure NumsOK (d : CycCode) (Tm : ℕ → List FTerm) : Prop where
  q_pos : 0 < U.q
  N_pos : 0 < U.N
  replica : U.q₀ ^ 4 = U.q
  labels : d.2.2.1 = U.q₀
  modDvd : d.2.1 ∣ 2 * U.N
  ldim_pos : ∀ x < U.nL, 0 < U.ldim x
  pOut_lt : ∀ s m₁ o₁ m₂ o₂, m₁ < U.nB s → m₂ < U.nB s → U.pOut s m₁ o₁ m₂ o₂ < U.nB s
  tOut_lt : ∀ a s m o, m < U.nB s → U.tOut a s m o < U.nB s
  jn_term : ∀ sh j, 1 ≤ j → j ≤ U.N → U.frame.TermOK (U.jnT sh j)
  edge_term : U.frame.TermOK U.edgeT
  vsel_ok : ∀ sh, ∀ e ∈ U.vsel sh, 1 ≤ e.1 ∧ e.1 ≤ U.N ∧ e.2.1 < (shorePairs d sh).length ∧ U.frame.TermOK e.2.2
  vsel_cover : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
    ∀ g, 1 ≤ g → g ≤ U.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
      ∃ e ∈ U.vsel sh, e.2.1 = p ∧ e.1 = g
  bcode_le : ∀ c ≤ U.nN + 2 * U.nL, ∀ l < U.nN + 2 * U.nL, ∀ k < U.bm c l, U.bcode c l k ≤ U.nN
  bcode_unit : ∀ l < U.nN, ∀ k < U.bm 0 l, U.bcode 0 l k ≠ 0
  path_zero : U.path 0 = []
  path_lt : ∀ k ≤ U.nN, ∀ a ∈ pathWord (U.path k), a.1 < U.nL
  terms : ∀ g < U.genKeys.length, Tm g ≠ [] ∧ ∀ v ∈ Tm g, U.frame.TermOK v

variable {U} {d : CycCode} {Tm : ℕ → List FTerm}

/-- Replacing the terms of a frame keeps every valid term valid. -/
theorem termOK_withTerms {v : FTerm} (h : U.frame.TermOK v) : (U.frame.withTerms Tm).TermOK v := h

/-- The bank index of every current is below the number of banks of its shore. -/
theorem shoreK_lt {i : ℕ} (hi : i < 2 * U.nBT) : U.mK (i / 2) < U.nB (U.shoreK (i / 2)) :=
  U.mK_lt (Nat.div_lt_of_lt_mul hi)

/-- **The frame of well-formed numbers with the terms of its generators is well formed.** -/
theorem frameOK_of (h : U.NumsOK d Tm) : (U.frame.withTerms Tm).FrameOK d := by
  have hC : (U.frame.withTerms Tm).nC = 2 * U.nBT := U.nC_frame
  have hcur : ∀ i < 2 * U.nBT, (U.frame.withTerms Tm).cur i = (U.shoreK (i / 2), (2 * U.N + i / 2, oI i), dualI i) :=
    fun i hi => U.cur_frame hi
  have hnL : (U.frame.withTerms Tm).nL = U.nL := rfl
  have hBT : 2 * U.N + U.nBT ≤ U.nL := by unfold nL; omega
  refine ⟨h.q_pos, h.N_pos, h.replica, h.labels, h.modDvd, h.ldim_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.jn_term, h.edge_term, ?_, ?_, h.bcode_le, h.bcode_unit, h.path_zero, h.path_lt, ?_, ?_⟩
  · -- xs_lt
    intro sh j h1 hj
    have hj' : j ≤ U.N := hj
    show U.xs sh j < U.nL
    unfold xs nL
    cases sh <;> simp <;> omega
  · -- cur_lt
    intro i hi
    rw [hC] at hi
    rw [hcur i hi]
    show 2 * U.N + i / 2 < U.nL
    omega
  · -- cur_dual
    intro i hi
    rw [hC] at hi ⊢
    have hd : dualI i < 2 * U.nBT := by unfold dualI; split_ifs <;> omega
    have hd2 : dualI i / 2 = i / 2 := by unfold dualI; split_ifs <;> omega
    have ho : oI (dualI i) = !oI i := by
      unfold oI dualI
      by_cases h2 : i % 2 = 1 <;> simp [h2] <;> omega
    refine ⟨by rw [hcur i hi]; exact hd, ?_, ?_⟩
    · rw [hcur i hi, hcur _ hd, hd2]
    · rw [hcur i hi, hcur _ hd, hd2, ho]
  · -- cur_nodup
    show (U.curs.map fun m => m.2.1).Nodup
    rw [curs, List.map_map]
    refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
    simp only [Function.comp, Prod.mk.injEq, oI, decide_eq_decide] at hij
    omega
  · -- prod_ok
    intro p hp
    have hmem : (U.frame.withTerms Tm).prod p ∈ U.prods := getD_mem _ hp
    simp only [prods, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq] at hmem
    obtain ⟨i, hi, j, ⟨hj, hs⟩, he⟩ := hmem
    rw [← he, hC]
    have hm := h.pOut_lt (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i) (U.mK (j / 2)) (oI j) (shoreK_lt hi)
      (by rw [← hs]; exact shoreK_lt hj)
    refine ⟨hi, hj, U.curIdx_lt hm false, ?_⟩
    show ((U.frame.withTerms Tm).cur (U.curIdx (U.shoreK (i / 2))
      (U.pOut (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i) (U.mK (j / 2)) (oI j)) false)).1 =
        ((U.frame.withTerms Tm).cur i).1
    rw [hcur _ (U.curIdx_lt hm false), hcur i hi]
    exact U.shoreK_curIdx hm false
  · -- prod_cover
    intro i hi j hj hs
    rw [hC] at hi hj
    have hmem : (i, j, U.prodO i j) ∈ U.prods := by
      simp only [prods, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨i, hi, j, ⟨hj, ?_⟩, rfl⟩
      rw [hcur i hi, hcur j hj] at hs
      exact hs.symm
    obtain ⟨p, hp, he⟩ := exists_getD_eq default hmem
    exact ⟨p, hp, by show (U.prods.getD p default).1 = i; rw [he], by show (U.prods.getD p default).2.1 = j; rw [he]⟩
  · -- trans_ok
    intro t ht
    have hmem : (U.frame.withTerms Tm).tr t ∈ U.trans := getD_mem _ ht
    simp only [trans, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    obtain ⟨x, hx, b, -, i, hi, he⟩ := hmem
    rw [← he, hC]
    have hm := h.tOut_lt (x, b) (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i) (shoreK_lt hi)
    refine ⟨hx, hi, U.curIdx_lt hm false, ?_⟩
    show ((U.frame.withTerms Tm).cur (U.curIdx (U.shoreK (i / 2))
      (U.tOut (x, b) (U.shoreK (i / 2)) (U.mK (i / 2)) (oI i)) false)).1 = ((U.frame.withTerms Tm).cur i).1
    rw [hcur _ (U.curIdx_lt hm false), hcur i hi]
    exact U.shoreK_curIdx hm false
  · -- trans_cover
    intro x hx b i hi
    rw [hC] at hi
    have hmem : ((x, b), i, U.transO (x, b) i) ∈ U.trans := by
      simp only [trans, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false]
      exact ⟨x, hx, b, by cases b <;> simp, i, hi, rfl⟩
    obtain ⟨t, ht, he⟩ := exists_getD_eq default hmem
    exact ⟨t, ht, by show (U.trans.getD t default).1 = (x, b); rw [he],
      by show (U.trans.getD t default).2.1 = i; rw [he]⟩
  · -- vn_ok
    intro sh n hn
    have hn' : n < U.nZ sh := by rwa [← U.nV_frame sh]
    have hmem := (h.vsel_ok sh _ (getD_mem default hn'))
    show 1 ≤ (U.frame.vn sh n).1 ∧ (U.frame.vn sh n).1 ≤ U.N ∧ (U.frame.vn sh n).2.2.1 < U.nL ∧
      (U.frame.vn sh n).2.1 < (shorePairs d sh).length ∧ (U.frame.withTerms Tm).TermOK (U.frame.vn sh n).2.2.2
    rw [U.vn_frame hn']
    refine ⟨hmem.1, hmem.2.1, ?_, hmem.2.2.1, hmem.2.2.2⟩
    unfold zX nL
    cases sh <;> simp <;> omega
  · -- vn_cover
    intro sh p hp hz g h1 hg hres
    obtain ⟨e, he, hep, heg⟩ := h.vsel_cover sh p hp hz g h1 hg hres
    obtain ⟨n, hn, hne⟩ := exists_getD_eq default he
    refine ⟨n, by rw [show (U.frame.withTerms Tm).nV sh = U.nZ sh from U.nV_frame sh]; exact hn, ?_, ?_⟩
    · show (U.frame.vn sh n).2.1 = p
      rw [U.vn_frame hn, hne, hep]
    · show (U.frame.vn sh n).1 = g
      rw [U.vn_frame hn, hne, heg]
  · -- gen_ok
    intro g hg
    rw [CertFrame.nG_withTerms, U.nG_frame] at hg
    have hk := (U.mem_genKeys (key := U.genKeys.getD g default)).1 (getD_mem default hg)
    rw [CertFrame.gen_withTerms _ _ (by rw [U.nG_frame]; exact hg)]
    rw [U.gen_frame_fst hg]
    exact ⟨hk.1, hk.2.1, hk.2.2, (h.terms g hg).1, fun v hv => (h.terms g hg).2 v hv⟩
  · -- gen_cover
    intro k hk x hx b j hj
    have hmem : (k, (x, b), j) ∈ U.genKeys := (U.mem_genKeys).2 ⟨hk, hx, hj⟩
    obtain ⟨g, hg, he⟩ := exists_getD_eq default hmem
    refine ⟨g, by rw [CertFrame.nG_withTerms, U.nG_frame]; exact hg, ?_⟩
    rw [CertFrame.gen_withTerms_fst, U.gen_frame_fst hg, he]

/-! ### The counts -/

variable (U) in
/-- **The counts of the construction** at the bank bound `P`, the name bound `B` and the letter bound `L`. -/
structure NumsCounts (d : CycCode) (Tm : ℕ → List FTerm) (P B L : ℕ) : Prop where
  nN : U.nN ≤ B
  ndim : ∀ i < U.nN, U.ndim i ≤ B
  ldim : ∀ x < U.nL, U.ldim x ≤ L
  nB : ∀ s, U.nB s ≤ P
  nZ : ∀ sh, U.nZ sh ≤ (shorePairs d sh).length * U.N
  bm : ∀ c ≤ U.nN + 2 * U.nL, ∀ l < U.nN + 2 * U.nL, U.bm c l ≤ U.frame.cdimF c * U.frame.cdimF (l + 1)
  pathLen : ∀ k ≤ U.nN, (U.path k).length ≤ U.nN
  pathIdx : ∀ k ≤ U.nN, ∀ a ∈ U.path k, ∃ c ≤ U.nN, a.2 < U.bm c (pieceRem U.nN a.1)
  terms : ∀ g < U.genKeys.length, (Tm g).length ≤ U.frame.wd (U.frame.genW g)

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n, Finset.sum_range_succ]; simp

/-- The number of generator keys is the sum of the block counts over nodes and oriented letters. -/
theorem length_genKeys : U.genKeys.length = ∑ k ∈ Finset.range (U.nN + 1), ∑ x ∈ Finset.range U.nL,
    (U.bm k (pieceRem U.nN (x, false)) + U.bm k (pieceRem U.nN (x, true))) := by
  rw [genKeys, List.length_flatMap, ← list_sum_range]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [List.length_flatMap, ← list_sum_range]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp

/-- There are at most `(2 nBT)²` bank products. -/
theorem length_prods_le : U.prods.length ≤ (2 * U.nBT) ^ 2 := by
  rw [prods, List.length_flatMap, pow_two]
  have h : ∀ i ∈ List.range (2 * U.nBT), (((List.range (2 * U.nBT)).filter fun j => U.shoreK (j / 2) =
      U.shoreK (i / 2)).map fun j => (i, j, U.prodO i j)).length ≤ 2 * U.nBT := fun i _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  calc ((List.range (2 * U.nBT)).map fun i => (((List.range (2 * U.nBT)).filter fun j => U.shoreK (j / 2) =
        U.shoreK (i / 2)).map fun j => (i, j, U.prodO i j)).length).sum
      ≤ ((List.range (2 * U.nBT)).map fun _ => 2 * U.nBT).sum := List.sum_le_sum (fun i hi => h i hi)
    _ = 2 * U.nBT * (2 * U.nBT) := by simp

/-- There are `nL · 2 · (2 nBT)` bank transitions. -/
theorem length_trans : U.trans.length = U.nL * (2 * (2 * U.nBT)) := by
  rw [trans, List.length_flatMap]
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_map, List.length_range,
    List.append_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- **The frame of numbers with the counts of the construction has the counts of the input bound.** -/
theorem frameCounts_of {P B L : ℕ} (h : U.NumsCounts d Tm P B L) : FrameCounts (U.frame.withTerms Tm) d P B L := by
  have hC : (U.frame.withTerms Tm).nC = 2 * U.nBT := U.nC_frame
  have hB := h.nB false
  have hB' := h.nB true
  refine ⟨h.nN, h.ndim, h.ldim, ?_, ?_, ?_, ?_, ?_, h.bm, h.pathLen, h.pathIdx, ?_, ?_⟩
  · rw [hC]; unfold nBT; omega
  · show U.nL ≤ 2 * U.N + 2 * P + U.frame.nV false + U.frame.nV true
    rw [U.nV_frame, U.nV_frame]
    unfold nL nBT
    omega
  · show U.prods.length ≤ (U.frame.withTerms Tm).nC ^ 2
    rw [hC]
    exact U.length_prods_le
  · show U.trans.length ≤ 2 * U.nL * (U.frame.withTerms Tm).nC
    rw [hC, U.length_trans]
    exact le_of_eq (by ring)
  · intro sh
    show U.frame.nV sh ≤ _
    rw [U.nV_frame]
    exact h.nZ sh
  · rw [CertFrame.nG_withTerms, U.nG_frame, U.length_genKeys]
    exact le_rfl
  · intro g hg
    rw [CertFrame.nG_withTerms, U.nG_frame] at hg
    rw [CertFrame.gen_withTerms _ _ (by rw [U.nG_frame]; exact hg), CertFrame.genW_withTerms]
    exact h.terms g hg

end FrameNums

end SymPlGH.Decision.Even.Exist
