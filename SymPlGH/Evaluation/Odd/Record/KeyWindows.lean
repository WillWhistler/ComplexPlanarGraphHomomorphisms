module

public import SymPlGH.Evaluation.Odd.Record.RouteKeys
public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeyScheme
public import SymPlGH.Evaluation.Odd.Record.VecTrack

/-!
# Windows, selections and three-cycle states of the keys of a node

See Section 15.

The keys of a node of a tree of intervals are read on the lifts of the routings of at most three moving letters, all
of one piece `a`. The data of such a key are numbered:

* the window `R × R × idx(W)` of `k` wires `W = a^k` (`Win`), numbered by `winEquiv` below `winSize k a`;
* a selection of at most three positions (`Sel3`): canonical when increasing below the length of the node
  (`Sel3.Canon`); at a cut it splits into a prefix and a shifted suffix (`Sel3.splitL`, `Sel3.splitR`), and the
  selections of natural positions of the halves are the cut selections (`cutSelL_selOf`, `cutSelR_selOf`);
* the three-cycle state of three wires (`cycY`).

`schemeClause_of_rangeSplit`: the clause of `SchemeSplits` for a key split over a range of natural indices, the form
in which a program prints the schemes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

/-! ## Sums over ranges -/

/-- Summing a list mapped over `0, …, n - 1` is the finite sum over `Finset.range n`. -/
theorem list_sum_map_range {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range g n, Finset.sum_range_succ]
    simp

/-- A sum over the numbers below a bound of a function vanishing above a smaller bound. -/
theorem sum_range_dite {M : Type} [AddCommMonoid M] {s W : ℕ} (hs : s ≤ W) (f : Fin s → M) :
    ∑ m ∈ Finset.range W, (if h : m < s then f ⟨m, h⟩ else 0) = ∑ i, f i := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le s) hs,
    Finset.sum_eq_zero (s := Finset.Ico s W) fun m hm => dite_eq_right (fun h => absurd h
      (Nat.not_lt.mpr (Finset.mem_Ico.mp hm).1)), add_zero, ← Finset.range_eq_Ico, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (list_sum_flatMap)

/-! ## The clause of a split over a range -/

/-- **The clause of `SchemeSplits` for a key split over a range of indices** (Section 15): if a key of `A ++ B` acts on
chain composites as `∑_{m < M} (A_m X₁) ⋆ (B_m X₂)`, its pairings are given by the terms `(i₁ m, s, s', i₂ m s s')`,
`m < M` and `s, s' < |R|`, as soon as the keys of the first half at `i₁ m` are `A_m` and those of the second half at
`i₂ m s s'` are `(E_{s s'} ⊗ 1) B_m`. -/
theorem schemeClause_of_rangeSplit (A B : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K) (M : ℕ)
    (Af : ℕ → Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (Bf : ℕ → Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K)
    (hsplit : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      splitKey A B K * R.chainComp X₁ X₂ = ∑ m ∈ Finset.range M, R.chainComp (Af m * X₁) (Bf m * X₂))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K))
    (i₁ : ℕ → ℕ) (i₂ : ℕ → ℕ → ℕ → ℕ)
    (h₁ : ∀ m < M, ops₁.getD (i₁ m) 0 = Af m)
    (h₂ : ∀ m < M, ∀ s s' : Fin (Fintype.card R.Reg),
      ops₂.getD (i₂ m s s') 0 = R.lineInsert (lineUnit R s s') * Bf m)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) :
    linePair R (chainOn A B X₁' X₂') K (chainOn A B X₁ X₂) t t' =
      (((List.range M).flatMap fun m => (List.range (Fintype.card R.Reg)).flatMap fun s =>
          (List.range (Fintype.card R.Reg)).map fun s' => (i₁ m, s, s', i₂ m s s')).map
        fun e : Term => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum := by
  have hs : splitKey A B K * R.chainComp X₁ X₂ = ∑ n : Fin M, R.chainComp (Af n * X₁) (Bf n * X₂) :=
    (hsplit X₁ X₂ hX₁ hX₂).trans (Finset.sum_range fun m => R.chainComp (Af m * X₁) (Bf m * X₂))
  rw [linePair_chainOn, linePair_of_chainSplit _ (fun n : Fin M => Af n) (fun n : Fin M => Bf n) X₁ X₁' X₂ X₂' hs]
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, list_sum_map_range]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [h₁ m m.isLt, h₂ m m.isLt s s']

end VerShared

namespace VerificationData

open VerShared (chainOn opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Windows of wires of one piece -/

variable (V) in
/-- **The window of a word of wires**: the two `R` indices and a coordinate of the wires. -/
abbrev Win (X : List (Fin V.pieces)) : Type := R.Reg × R.Reg × WordIdx R.letterDim (R.jflat V.base X)

variable (V) in
/-- The number of coordinates of the wire of one piece. -/
def wdim (a : Fin V.pieces) : ℕ := Fintype.card (WordIdx R.letterDim (R.jflat V.base [a]))

variable (V) in
/-- **The number of window codes** of `k` wires of the piece `a`. -/
def winSize (k : ℕ) (a : Fin V.pieces) : ℕ := Fintype.card R.Reg * Fintype.card R.Reg * V.wdim a ^ k

/-- The index set of the `k`-fold repetition of a piece has `wdim a ^ k` elements. -/
theorem card_wordIdx_jflat_replicate (a : Fin V.pieces) :
    ∀ k : ℕ, Fintype.card (WordIdx R.letterDim (R.jflat V.base (List.replicate k a))) = V.wdim a ^ k
  | 0 => rfl
  | k + 1 => by
    have e : R.jflat V.base (List.replicate (k + 1) a) = R.jflat V.base [a] ++ R.jflat V.base (List.replicate k a) := by
      simp [jflat, List.replicate_succ]
    rw [e, Fintype.card_congr (appendEquiv R.letterDim _ _), Fintype.card_prod, card_wordIdx_jflat_replicate a k,
      pow_succ, mul_comm]
    rfl

variable (V) in
/-- **The numbering of the window of `k` wires of the piece `a`**: `(t, t', i) ↦ (t c + t') · wdim^k + i`. -/
def winEquiv (k : ℕ) (a : Fin V.pieces) : V.Win (List.replicate k a) ≃ Fin (V.winSize k a) :=
  (Equiv.prodAssoc R.Reg R.Reg _).symm.trans
    ((Equiv.prodCongr ((Equiv.prodCongr (Fintype.equivFin R.Reg) (Fintype.equivFin R.Reg)).trans finProdFinEquiv)
      (Fintype.equivFinOfCardEq (card_wordIdx_jflat_replicate a k))).trans finProdFinEquiv)

/-- At depth `0` the window equivalence numbers a pair of regular indices `(t, t')` as `t · |Reg| + t'`. -/
theorem winEquiv_zero_val (a : Fin V.pieces) (t t' : R.Reg) (i : WordIdx R.letterDim (R.jflat V.base [])) :
    (V.winEquiv 0 a (t, t', i)).val = (Fintype.equivFin R.Reg t).val * Fintype.card R.Reg +
      (Fintype.equivFin R.Reg t').val := by
  have hi : (Fintype.equivFinOfCardEq (card_wordIdx_jflat_replicate (V := V) a 0) i).val = 0 := by
    have := (Fintype.equivFinOfCardEq (card_wordIdx_jflat_replicate (V := V) a 0) i).isLt
    simp only [pow_zero] at this
    omega
  change (finProdFinEquiv (finProdFinEquiv (Fintype.equivFin R.Reg t, Fintype.equivFin R.Reg t'),
    Fintype.equivFinOfCardEq (card_wordIdx_jflat_replicate (V := V) a 0) i)).val = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, hi, pow_zero]
  ring

variable (V) in
/-- **A window along an equality of words of wires.** -/
def castWin {X Y : List (Fin V.pieces)} (h : X = Y) : V.Win X ≃ V.Win Y :=
  Equiv.cast (congrArg V.Win h)

/-- **A sum over the window of a word of wires `a^k`** is the sum over the window codes below any bound of the window
size. -/
theorem sum_win_range {M : Type} [AddCommMonoid M] {X : List (Fin V.pieces)} {k : ℕ} {a : Fin V.pieces}
    (hX : X = List.replicate k a) {Wn : ℕ} (hW : V.winSize k a ≤ Wn) (F : V.Win X → M) :
    ∑ n : V.Win X, F n = ∑ m ∈ Finset.range Wn,
      (if h : m < V.winSize k a then F ((V.castWin hX).symm ((V.winEquiv k a).symm ⟨m, h⟩)) else 0) := by
  rw [sum_range_dite hW (fun i => F ((V.castWin hX).symm ((V.winEquiv k a).symm i)))]
  exact (Equiv.sum_comp ((V.winEquiv k a).symm.trans (V.castWin hX).symm) F).symm

/-! ## Selections of at most three positions -/

/-- **The selection of a node with its leaving wires**: the positions of `ps` among the first `n`, and `β` at the
wires. -/
def selOf (ps : List ℕ) (n : ℕ) (β : Bool) : ℕ → Bool := fun q => if q < n then decide (q ∈ ps) else β

/-- Cutting the selection of `ps` to its left part of length `nl` gives the selection of the positions below `nl`. -/
theorem cutSelL_selOf (ps : List ℕ) {n nl : ℕ} (h : nl ≤ n) (β : Bool) :
    cutSelL nl (selOf ps n β) = selOf (ps.filter (· < nl)) nl true := by
  funext q
  simp only [cutSelL, selOf]
  by_cases hq : q < nl
  · rw [dite_eq_left hq, ite_eq_left (show q < n by omega), ite_eq_left hq]
    simp [hq]
  · rw [dite_eq_right hq, ite_eq_right hq]

/-- Cutting the selection of `ps` to its right part gives the selection of the positions at least `nl`, shifted down
by `nl`. -/
theorem cutSelR_selOf (ps : List ℕ) (nl nr : ℕ) (β : Bool) :
    cutSelR nl (selOf ps (nl + nr) β) = selOf ((ps.filter (nl ≤ ·)).map (· - nl)) nr β := by
  funext j
  simp only [cutSelR, selOf]
  by_cases hj : j < nr
  · rw [ite_eq_left (show nl + j < nl + nr by omega), ite_eq_left hj]
    congr 1
    apply propext
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hm
      exact ⟨nl + j, ⟨hm, by omega⟩, by omega⟩
    · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
      rwa [Nat.add_sub_cancel' hle]
  · rw [ite_eq_right (show ¬ (nl + j < nl + nr) by omega), ite_eq_right hj]

/-- **A selection of at most three positions**: the number `k` and the positions `p₁, p₂, p₃`, of which the first
`k` count. -/
structure Sel3 where
  k : ℕ
  p₁ : ℕ
  p₂ : ℕ
  p₃ : ℕ

namespace Sel3

/-- The selected positions. -/
def ps (S : Sel3) : List ℕ := [S.p₁, S.p₂, S.p₃].take S.k

/-- **Canonical below `n`**: the selected positions increase and lie below `n`, the others are `0`. -/
def Canon (S : Sel3) (n : ℕ) : Prop :=
  (S.k = 0 ∧ S.p₁ = 0 ∧ S.p₂ = 0 ∧ S.p₃ = 0) ∨ (S.k = 1 ∧ S.p₁ < n ∧ S.p₂ = 0 ∧ S.p₃ = 0) ∨
    (S.k = 2 ∧ S.p₁ < S.p₂ ∧ S.p₂ < n ∧ S.p₃ = 0) ∨ (S.k = 3 ∧ S.p₁ < S.p₂ ∧ S.p₂ < S.p₃ ∧ S.p₃ < n)

/-- The selection of a list of at most three positions. -/
instance (S : Sel3) (n : ℕ) : Decidable (S.Canon n) := by unfold Canon; infer_instance

/-- The selection of a list of at most three positions. -/
def ofList (l : List ℕ) : Sel3 := ⟨l.length, l.getD 0 0, l.getD 1 0, l.getD 2 0⟩

/-- A list of at most three increasing positions below `n`. -/
def CanonL (l : List ℕ) (n : ℕ) : Prop := l.length ≤ 3 ∧ l.Pairwise (· < ·) ∧ ∀ q ∈ l, q < n

/-- **The selection of the left half** of a cut at `nl`: the selected positions below `nl`. -/
def splitL (S : Sel3) (nl : ℕ) : Sel3 := ofList (S.ps.filter (· < nl))

/-- **The selection of the right half** of a cut at `nl`: the selected positions from `nl` on, shifted by `nl`. -/
def splitR (S : Sel3) (nl : ℕ) : Sel3 := ofList ((S.ps.filter (nl ≤ ·)).map (· - nl))

/-- The positions of the selection built from a list of at most three positions are the list. -/
theorem ps_ofList : ∀ l : List ℕ, l.length ≤ 3 → (ofList l).ps = l
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => absurd h (by simp)

/-- A selection is canonical exactly when its positions are canonical and it is the selection built from them. -/
theorem canon_iff {S : Sel3} {n : ℕ} : S.Canon n ↔ CanonL S.ps n ∧ S = ofList S.ps := by
  obtain ⟨k, p₁, p₂, p₃⟩ := S
  constructor
  · intro h
    unfold Canon at h
    simp only at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ | ⟨rfl, h1, h2, rfl⟩ | ⟨rfl, h1, h2, h3⟩
    · exact ⟨⟨by simp [ps], by simp [ps], by simp [ps]⟩, rfl⟩
    · exact ⟨⟨by simp [ps], by simp [ps], by simpa [ps] using h1⟩, rfl⟩
    · exact ⟨⟨by simp [ps], by simpa [ps] using h1, by simp [ps]; omega⟩, rfl⟩
    · exact ⟨⟨by simp [ps], by simp [ps]; omega, by simp [ps]; omega⟩, rfl⟩
  · rintro ⟨⟨-, hs, hb⟩, he⟩
    have hk : k ≤ 3 := by
      have := congrArg Sel3.k he
      simp only [ofList, ps, List.length_take, List.length_cons, List.length_nil] at this
      omega
    unfold Canon
    simp only
    interval_cases k
    · simp only [ps, ofList, List.take_zero, List.length_nil, List.getD_nil, Sel3.mk.injEq] at he
      omega
    · simp only [ps, ofList, List.take, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.getD_nil, Sel3.mk.injEq] at he
      simp only [ps, List.take, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hb
      omega
    · simp only [ps, ofList, List.take, List.length_cons, List.length_nil, List.getD_cons_zero,
        List.getD_cons_succ, List.getD_nil, Sel3.mk.injEq] at he
      simp only [ps, List.take, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
      simp only [ps, List.take, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, forall_const, IsEmpty.forall_iff] at hs
      omega
    · simp only [ps, List.take, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
      simp only [ps, List.take, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, forall_const, IsEmpty.forall_iff] at hs
      omega

/-- The selection built from a canonical position list is canonical. -/
theorem canon_ofList {l : List ℕ} {n : ℕ} (h : CanonL l n) : (ofList l).Canon n := by
  rw [canon_iff, ps_ofList l h.1]
  exact ⟨h, rfl⟩

/-- The positions of a canonical selection are canonical. -/
theorem canonL_ps {S : Sel3} {n : ℕ} (h : S.Canon n) : CanonL S.ps n := (canon_iff.mp h).1

/-- The left part of a canonical selection is canonical. -/
theorem canon_splitL {S : Sel3} {n nl : ℕ} (h : S.Canon n) : (S.splitL nl).Canon nl := by
  obtain ⟨hl, hs, -⟩ := canonL_ps h
  refine canon_ofList ⟨(List.length_filter_le _ _).trans hl, hs.filter _, fun q hq => ?_⟩
  simpa using (List.mem_filter.mp hq).2

/-- The right part of a canonical selection is canonical. -/
theorem canon_splitR {S : Sel3} {nl nr : ℕ} (h : S.Canon (nl + nr)) : (S.splitR nl).Canon nr := by
  obtain ⟨hl, hs, hb⟩ := canonL_ps h
  refine canon_ofList ⟨by rw [List.length_map]; exact (List.length_filter_le _ _).trans hl, ?_, fun q hq => ?_⟩
  · refine List.pairwise_map.mpr ((hs.filter _).imp_of_mem fun {a b} ha hb' hab => ?_)
    have ha' := (List.mem_filter.mp ha).2
    have hb'' := (List.mem_filter.mp hb').2
    simp only [decide_eq_true_eq] at ha' hb''
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have h1 := hb x (List.mem_filter.mp hx).1
    have h2 := (List.mem_filter.mp hx).2
    simp only [decide_eq_true_eq] at h2
    omega

/-- The positions of the left part of a canonical selection are its positions below `nl`. -/
theorem ps_splitL {S : Sel3} {n nl : ℕ} (h : S.Canon n) : (S.splitL nl).ps = S.ps.filter (· < nl) :=
  ps_ofList _ ((List.length_filter_le _ _).trans (canonL_ps h).1)

/-- The positions of the right part of a canonical selection are its positions at least `nl`, shifted down by `nl`. -/
theorem ps_splitR {S : Sel3} {nl nr : ℕ} (h : S.Canon (nl + nr)) :
    (S.splitR nl).ps = (S.ps.filter (nl ≤ ·)).map (· - nl) :=
  ps_ofList _ (by rw [List.length_map]; exact (List.length_filter_le _ _).trans (canonL_ps h).1)

/-- A canonical selection has `k` positions. -/
theorem length_ps {S : Sel3} {n : ℕ} (h : S.Canon n) : S.ps.length = S.k := by
  have he := (canon_iff.mp h).2
  conv_rhs => rw [he]
  rfl

/-- The sizes of the left and right parts of a canonical selection add up to its size. -/
theorem kL_add_kR {S : Sel3} {n nl : ℕ} (h : S.Canon n) : (S.splitL nl).k + (S.splitR nl).k = S.k := by
  show (S.ps.filter (· < nl)).length + ((S.ps.filter (nl ≤ ·)).map (· - nl)).length = S.k
  rw [List.length_map, ← length_ps h, List.length_eq_length_filter_add (l := S.ps) (· < nl)]
  congr 2
  exact List.filter_congr fun q _ => by rw [← decide_not]; simp only [Nat.not_lt]

/-- A canonical selection has at most three positions. -/
theorem canon_k_le {S : Sel3} {n : ℕ} (h : S.Canon n) : S.k ≤ 3 := by
  rw [← length_ps h]
  exact (canonL_ps h).1

/-- The positions of a canonical selection of a word of length `n` are below `n`. -/
theorem lt_of_mem_ps {S : Sel3} {n : ℕ} (h : S.Canon n) {q : ℕ} (hq : q ∈ S.ps) : q < n := (canonL_ps h).2.2 q hq

/-- The positions of a canonical selection are distinct. -/
theorem nodup_ps {S : Sel3} {n : ℕ} (h : S.Canon n) : S.ps.Nodup := (canonL_ps h).2.1.nodup

end Sel3

/-! ## The entering wires of a canonical selection of letters of one piece -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The letters of a word at the positions of a list are the piece `a`. -/
def LettersAt (w : List (Fin V.pieces)) (ps : List ℕ) (a : Fin V.pieces) : Prop := ∀ q ∈ ps, w[q]? = some a

instance (w : List (Fin V.pieces)) (ps : List ℕ) (a : Fin V.pieces) : Decidable (LettersAt w ps a) := by
  unfold LettersAt
  infer_instance

/-- If every selected position of `B` carries the piece `a`, the selected word is a repetition of `a`. -/
theorem selWord_eq_replicate (B : List (Fin V.pieces)) (P : Fin B.length → Bool) (a : Fin V.pieces)
    (ha : ∀ i, P i = true → B.get i = a) :
    selWord B P = List.replicate ((List.finRange B.length).filter P).length a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [selWord], fun x hx => ?_⟩
  simp only [selWord, selIdx, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact ha i hi

end VerShared

namespace VerificationData

open VerShared (chainOn opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Filtering `Fin N` by a predicate on values has as many elements as filtering `0, …, N - 1`. -/
theorem length_filter_finRange_val (N : ℕ) (P : ℕ → Bool) :
    ((List.finRange N).filter fun i => P i.val).length = ((List.range N).filter P).length := by
  have e : (fun i : Fin N => P i.val) = P ∘ Fin.val := rfl
  rw [← List.length_map (f := Fin.val), e, ← List.filter_map, List.map_coe_finRange]

/-- **The number of positions selected by `selOf`** with `w` wires: the selected positions, and the wires when `β`. -/
theorem length_filter_selOf (n w : ℕ) (ps : List ℕ) (hps : ps.Nodup) (hlt : ∀ q ∈ ps, q < n) (β : Bool) :
    ((List.range (n + w)).filter (selOf ps n β)).length = ps.length + (if β then w else 0) := by
  rw [List.range_add, List.filter_append, List.length_append]
  congr 1
  · have e : (List.range n).filter (selOf ps n β) = (List.range n).filter fun q => decide (q ∈ ps) :=
      List.filter_congr fun q hq => by
        simp only [selOf, ite_eq_left (List.mem_range.mp hq)]
    rw [e]
    refine List.Perm.length_eq ?_
    rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) hps]
    intro q
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hlt q h, h⟩⟩
  · rw [List.filter_map]
    have e : (List.range w).filter ((selOf ps n β) ∘ (n + ·)) = (List.range w).filter fun _ => β :=
      List.filter_congr fun j _ => by simp [selOf]
    rw [e, List.length_map]
    cases β <;> simp

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (Sel3 Sel3.length_ps Sel3.lt_of_mem_ps Sel3.nodup_ps length_filter_finRange_val
  length_filter_selOf selOf)

/-- **The wires entering a node at a canonical selection of letters of one piece** with leaving wires of that piece
are copies of the piece. -/
theorem srcWord_replicate (t : ITree V.pieces) (S : Sel3) (hS : S.Canon t.word.length) (a : Fin V.pieces)
    (ha : LettersAt t.word S.ps a) (w : ℕ) (β : Bool) (hβ : β = false → w = 0) :
    V.srcWord t (List.replicate w a) (selOf S.ps t.word.length β) = List.replicate (S.k + w) a := by
  rw [srcWord_eq]
  have hlen : (t.word ++ List.replicate w a).length = t.word.length + w := by simp
  rw [selWord_eq_replicate _ _ a]
  · congr 1
    have h := length_filter_selOf t.word.length w S.ps (Sel3.nodup_ps hS) (fun q hq => Sel3.lt_of_mem_ps hS hq) β
    rw [Sel3.length_ps hS] at h
    have h2 : ((List.finRange (t.word ++ List.replicate w a).length).filter
        (selFin (t.word ++ List.replicate w a) (selOf S.ps t.word.length β))).length =
        ((List.range (t.word ++ List.replicate w a).length).filter (selOf S.ps t.word.length β)).length :=
      length_filter_finRange_val _ _
    rw [h2, hlen, h]
    cases β
    · simp [hβ rfl]
    · rfl
  · intro i hi
    simp only [selFin, selOf] at hi
    by_cases hin : i.val < t.word.length
    · rw [ite_eq_left hin] at hi
      have hq := ha i.val (by simpa using hi)
      rw [List.get_eq_getElem, List.getElem_append_left hin]
      rw [List.getElem?_eq_getElem hin] at hq
      exact Option.some.inj hq
    · rw [List.get_eq_getElem, List.getElem_append_right (Nat.not_lt.mp hin)]
      simp

end VerShared

namespace VerificationData

open VerShared (chainOn opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The three-cycle state of three wires -/

/-- **The three-cycle `0 → 1 → 2 → 0`** of three positions (orientation `0`) or its inverse (any other orientation). -/
def cyc3 (o : ℕ) : Equiv.Perm (Fin 3) :=
  if o = 0 then Equiv.swap 0 2 * Equiv.swap 0 1 else Equiv.swap 0 1 * Equiv.swap 0 2

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cyc3)

/-- The three-cycle of the positions of a word of three letters. -/
def cycPerm (W : List (Fin V.pieces)) (o : ℕ) : Equiv.Perm (Fin W.length) :=
  if h : W.length = 3 then (finCongr h.symm).permCongr (cyc3 o) else 1

end VerShared

namespace VerificationData
open VerShared (cycPerm)

open VerShared (chainOn opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

open Classical in
variable (V) in
/-- **The three-cycle state of three wires**: the actual state reading as the graded place permutation of the
three-cycle, when there is one. -/
def cycY (W : List (Fin V.pieces)) (o : ℕ) : R.OMap [] (R.jflat V.base W) :=
  if h : ∃ (y : R.OMap [] (R.jflat V.base W)) (hy : y ∈ V.actual [] W),
      NMor.ω (V := V) ⟨y, hy⟩ = opCoords W (V.permOp W (cycPerm W o)) then Classical.choose h else 0

end VerificationData

end SymPlGH.Evaluation.Odd.Record
