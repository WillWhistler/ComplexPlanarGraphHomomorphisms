module

public import SymPlGH.Evaluation.Odd.Record.RouteKeysAt
public import SymPlGH.Evaluation.Odd.Record.KeySplits

/-!
# The keys of a node of a tree of intervals at the members of a family, and their splits at a join

Lemma 15.24 (the invariance under each required three-cycle is tested by compressing it to this space; each entry is
computed down the tree, a moving neutral input passing every ordinary letter by a fixed map and meeting its action at
its letter, keeping at every interval cut its two end indices and those of the at most two other
moving inputs), Lemma 15.17.

The windows of the moving wires are read on the neutral words of the action: the window `R × R × idx(A.nw W)` of `k`
wires of the piece `a` (`PhaseAction.Win`) is numbered below `PhaseAction.winSize k a` (`PhaseAction.winEquiv`), and
`PhaseAction.winBound` bounds the window sizes of at most three wires. The three-cycle state of three wires at a
member is `PhaseComp.cycYAt`.

The keys of a node `t` at the member `i` of a family are read from codes:

* `PhaseWire.rmCodeAt Wa F i t g β S w a mi mo`: the key `liftKeyAt` of the routing of the letters at the canonical
  selection `S` (all of the piece `a`) with `w` leaving wires of the piece `a`, the `R`-line matrix `lineG g`, the
  wires selected or not by `β`, read at the window codes `mi`, `mo`;
* `PhaseWire.tlCodeAt Wa F i t S o a m`: the key `tlLiftKeyAt` of the three-cycle state of orientation `o` of three
  wires of the piece `a` carried by the routing of `S` with `3 - k` leaving wires, read at the window code `m`;
* `PhaseWire.testCodeAt F i t p₁ p₂ p₃ o a`: the action of the three-cycle state of three wires of the piece `a`,
  of orientation `o`, carried by the lift of the routing of the positions `p₁ < p₂ < p₃`.

Each is `0` on codes that are not canonical. At a join `node l r` whose left word reaches `j` from `i`, each splits
on chain composites over a range of window codes into keys of the left child at `i` and of the right child at `j`
(`tlCodeAt_split`, `rmCodeAt_split`, `testCodeAt_split`); the key of the right child with the `R`-line matrix
`E_{s s'}` inserted is again a key (`lineInsert_rmCodeAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Windows of wires of one piece -/

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-- **The window of a word of wires**: the two `R` indices and a coordinate of the neutral word of the wires. -/
abbrev Win (X : List (Fin V.pieces)) : Type := R.Reg × R.Reg × WordIdx R.letterDim (A.nw X)

/-- The number of coordinates of the wire of one piece. -/
def wdim (a : Fin V.pieces) : ℕ := Fintype.card (WordIdx R.letterDim (A.nw [a]))

/-- **The number of window codes** of `k` wires of the piece `a`. -/
def winSize (k : ℕ) (a : Fin V.pieces) : ℕ := Fintype.card R.Reg * Fintype.card R.Reg * A.wdim a ^ k

/-- **The bound of the window codes**: at least the window size of at most three wires of any piece. -/
def winBound : ℕ := ∑ a, ∑ k ∈ Finset.range 4, A.winSize k a

/-- The window size of a piece at a depth at most `3` is at most the window bound. -/
theorem winSize_le_winBound (a : Fin V.pieces) {k : ℕ} (hk : k ≤ 3) : A.winSize k a ≤ A.winBound := by
  unfold winBound
  calc A.winSize k a ≤ ∑ k' ∈ Finset.range 4, A.winSize k' a :=
        Finset.single_le_sum (f := fun k' => A.winSize k' a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
    _ ≤ ∑ a', ∑ k' ∈ Finset.range 4, A.winSize k' a' :=
        Finset.single_le_sum (f := fun a' => ∑ k' ∈ Finset.range 4, A.winSize k' a') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)

/-- The index set of the `k`-fold repetition of a piece has `wdim a ^ k` elements. -/
theorem card_wordIdx_nw_replicate (a : Fin V.pieces) :
    ∀ k : ℕ, Fintype.card (WordIdx R.letterDim (A.nw (List.replicate k a))) = A.wdim a ^ k
  | 0 => by
    rw [List.replicate_zero, A.nw_nil, pow_zero]
    rfl
  | k + 1 => by
    have e : A.nw (List.replicate (k + 1) a) = A.nw [a] ++ A.nw (List.replicate k a) := by
      rw [← A.nw_append]
      rfl
    rw [e, Fintype.card_congr (appendEquiv R.letterDim _ _), Fintype.card_prod, card_wordIdx_nw_replicate a k,
      pow_succ, mul_comm]
    rfl

/-- **The numbering of the window of `k` wires of the piece `a`**: `(t, t', i) ↦ (t c + t') · wdim^k + i`. -/
def winEquiv (k : ℕ) (a : Fin V.pieces) : A.Win (List.replicate k a) ≃ Fin (A.winSize k a) :=
  (Equiv.prodAssoc R.Reg R.Reg _).symm.trans
    ((Equiv.prodCongr ((Equiv.prodCongr (Fintype.equivFin R.Reg) (Fintype.equivFin R.Reg)).trans finProdFinEquiv)
      (Fintype.equivFinOfCardEq (A.card_wordIdx_nw_replicate a k))).trans finProdFinEquiv)

/-- At depth `0` the window equivalence numbers a pair of regular indices `(t, t')` as `t · |Reg| + t'`. -/
theorem winEquiv_zero_val (a : Fin V.pieces) (t t' : R.Reg) (i : WordIdx R.letterDim (A.nw [])) :
    (A.winEquiv 0 a (t, t', i)).val = (Fintype.equivFin R.Reg t).val * Fintype.card R.Reg +
      (Fintype.equivFin R.Reg t').val := by
  have hi : (Fintype.equivFinOfCardEq (A.card_wordIdx_nw_replicate a 0) i).val = 0 := by
    have := (Fintype.equivFinOfCardEq (A.card_wordIdx_nw_replicate a 0) i).isLt
    simp only [pow_zero] at this
    omega
  change (finProdFinEquiv (finProdFinEquiv (Fintype.equivFin R.Reg t, Fintype.equivFin R.Reg t'),
    Fintype.equivFinOfCardEq (A.card_wordIdx_nw_replicate a 0) i)).val = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, hi, pow_zero]
  ring

/-- **A window along an equality of words of wires.** -/
def castWin {X Y : List (Fin V.pieces)} (h : X = Y) : A.Win X ≃ A.Win Y :=
  Equiv.cast (congrArg A.Win h)

/-- Casting a window back along an equality of words gives a heterogeneously equal window. -/
theorem castWin_symm_heq {X Y : List (Fin V.pieces)} (h : X = Y) (w : A.Win Y) : HEq ((A.castWin h).symm w) w := by
  subst h
  rfl

/-- Windows numbered by the same `m` at equal depths are heterogeneously equal. -/
theorem winEquiv_symm_heq {k k' : ℕ} (hk : k = k') (a : Fin V.pieces) {m : ℕ} (h : m < A.winSize k a)
    (h' : m < A.winSize k' a) : HEq ((A.winEquiv k a).symm ⟨m, h⟩) ((A.winEquiv k' a).symm ⟨m, h'⟩) := by
  subst hk
  rfl

/-- **A sum over the window of a word of wires `a^k`** is the sum over the window codes below any bound of the window
size. -/
theorem sum_win_range {M : Type} [AddCommMonoid M] {X : List (Fin V.pieces)} {k : ℕ} {a : Fin V.pieces}
    (hX : X = List.replicate k a) {Wn : ℕ} (hW : A.winSize k a ≤ Wn) (F : A.Win X → M) :
    ∑ n : A.Win X, F n = ∑ m ∈ Finset.range Wn,
      (if h : m < A.winSize k a then F ((A.castWin hX).symm ((A.winEquiv k a).symm ⟨m, h⟩)) else 0) := by
  rw [sum_range_dite hW (fun i => F ((A.castWin hX).symm ((A.winEquiv k a).symm i)))]
  exact (Equiv.sum_comp ((A.winEquiv k a).symm.trans (A.castWin hX).symm) F).symm

end PhaseAction

/-! ## The three-cycle state of three wires at a member -/

namespace PhaseComp

open VerificationData (isThreeCycle_cyc3)
open VerShared (cycPerm cycPerm_replicate)
open VerShared (opCoords permOp)

variable {V : VerShared R laws} {A : PhaseAction V} (C : PhaseComp A)

open Classical in
/-- **The three-cycle state of three wires** at the member: the actual state reading as the graded place permutation
of the three-cycle, when there is one. -/
def cycYAt (W : List (Fin V.pieces)) (o : ℕ) : R.OMap (A.nw []) (A.nw W) :=
  if h : ∃ y : C.NMor [] W, y.ω = opCoords W (V.permOp W (cycPerm W o)) then (Classical.choose h).1 else 0

variable {C}

/-- The three-cycle state of three wires is an actual state (zero when there is none). -/
theorem cycYAt_mem (W : List (Fin V.pieces)) (o : ℕ) : C.cycYAt W o ∈ C.actual [] W := by
  classical
  unfold cycYAt
  split_ifs with h
  · exact (Classical.choose h).2
  · exact Submodule.zero_mem _

/-- The three-cycle state at a member is a bimodule map. -/
theorem obimod_cycYAt (W : List (Fin V.pieces)) (o : ℕ) : R.OBimod laws (C.cycYAt W o) :=
  C.actual_bimodule _ (cycYAt_mem W o)

/-- The three-cycle state at a member is congruent under equality of words. -/
theorem cycYAt_heq {W W' : List (Fin V.pieces)} (h : W = W') (o : ℕ) : HEq (C.cycYAt W o) (C.cycYAt W' o) := by
  subst h
  rfl

/-- **The three-cycle state of three wires of one read piece exists.** -/
theorem exists_cycStateAt (a : Fin V.pieces) (ha : C.Live a) (o : ℕ) :
    ∃ y : C.NMor [] (List.replicate 3 a),
      y.ω = opCoords (List.replicate 3 a) (V.permOp (List.replicate 3 a) (cycPerm (List.replicate 3 a) o)) := by
  obtain ⟨D, -, hD⟩ := placedCycle (C := C) (List.replicate 3 a)
    (fun p hp => (List.eq_of_mem_replicate hp).symm ▸ ha) (cycPerm (List.replicate 3 a) o)
    (by rw [cycPerm_replicate]; exact isThreeCycle_cyc3 o)
    (fun i _ => by rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate])
  exact ⟨D, hD⟩

open Classical in
/-- **On three wires of one read piece the three-cycle state reads as the three-cycle.** -/
theorem cycYAt_spec (W : List (Fin V.pieces)) (o : ℕ) (hW : ∃ a, W = List.replicate 3 a) (hl : C.LiveWord W) :
    ∃ y : C.NMor [] W, y.1 = C.cycYAt W o ∧ y.ω = opCoords W (V.permOp W (cycPerm W o)) := by
  obtain ⟨a, rfl⟩ := hW
  have h := exists_cycStateAt (C := C) a (hl a (by simp)) o
  refine ⟨Classical.choose h, ?_, Classical.choose_spec h⟩
  unfold cycYAt
  rw [dite_eq_left h]

end PhaseComp

/-! ## The keys of a node at a member -/

namespace PhaseWire

open VerificationData (Sel3 selOf cutSelL cutSelR cutSelL_selOf cutSelR_selOf lineG lineG_zero lineG_unit
  canon_sel3_three sum_range_mul_divmod)
open VerShared (LettersAt srcWord_replicate lettersAt_splitL lettersAt_splitR not_lettersAt_split splitKey
  splitKey_zero_mul chainComp_zero_mul_left chainComp_zero_mul_right length_word_node)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)

/-- **The key of a routing of the letters at a selection with leaving wires** at a node at the member `i`, from its
code: the `R`-line matrix `lineG g`, the wires selected when `β`, the canonical selection `S` of letters of the piece
`a`, `w` leaving wires of the piece `a`, the window codes `mi` (entering) and `mo` (leaving); `0` on other codes. -/
def rmCodeAt (i : F.ι) (t : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a then
    Wa.liftKeyAt F i (lineG R g) t (List.replicate w a) (selOf S.ps t.word.length β)
      ((A.castWin (srcWord_replicate t S h.1 a h.2.1 w β h.2.2.2.1)).symm
        ((A.winEquiv (S.k + w) a).symm ⟨mi, h.2.2.2.2.1⟩))
      ((A.winEquiv w a).symm ⟨mo, h.2.2.2.2.2⟩)
  else 0

/-- **The key of a carried three-cycle state with leaving wires** at a node at the member `i`, from its code: the
canonical selection `S` of letters of the piece `a` moved inside the node, the orientation `o`, the window code `m` of
the `3 - k` leaving wires of the piece `a`; `0` on other codes. -/
def tlCodeAt (i : F.ι) (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < A.winSize (3 - S.k) a then
    Wa.tlLiftKeyAt F i t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)
      ((F.F i).cycYAt (V.srcWord t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)) o)
      ((A.winEquiv (3 - S.k) a).symm ⟨m, h.2.2⟩)
  else 0

/-- **The key of a three-cycle test** at a node at the member `i`, from its code: the action of the three-cycle state
of three wires of the piece `a`, of orientation `o`, carried by the lift of the routing of the positions
`p₁ < p₂ < p₃` (letters of the piece `a`); `0` on other codes. -/
def testCodeAt (i : F.ι) (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if (p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length) ∧ LettersAt t.word [p₁, p₂, p₃] a then
    atUnit (R.regAlgebra laws) (A.act t.word (ocast R rfl (congrArg A.nw (List.append_nil t.word))
      (ocomp laws (F.liftAt i t [] (selOf [p₁, p₂, p₃] t.word.length false))
        ((F.F i).cycYAt (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o))))
  else 0

variable {Wa F}

/-- The removal code at a member vanishes when its selection is not canonical, does not read the piece, or its window
indices are out of range. -/
theorem rmCodeAt_of_not {i : F.ι} {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces}
    {mi mo : ℕ} (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a)) : Wa.rmCodeAt F i t g β S w a mi mo = 0 := by
  unfold rmCodeAt
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- The tail code at a member vanishes when its selection is not canonical, does not read the piece, or its window
index is out of range. -/
theorem tlCodeAt_of_not {i : F.ι} {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < A.winSize (3 - S.k) a)) :
    Wa.tlCodeAt F i t S o a m = 0 := by
  unfold tlCodeAt
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- **The `R`-line matrix `E_{s s'}` inserted before a key of a routing** is the key with that `R`-line matrix. -/
theorem lineInsert_rmCodeAt (i : F.ι) (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) (β : Bool) (S : Sel3)
    (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ) :
    R.lineInsert (lineUnit R s s') * Wa.rmCodeAt F i t 0 β S w a mi mo =
      Wa.rmCodeAt F i t (1 + s.val * Fintype.card R.Reg + s'.val) β S w a mi mo := by
  unfold rmCodeAt
  split_ifs with h
  · simp only [liftKeyAt, rmKey, lineG_zero]
    rw [lineInsert_mul_lineKron, lineG_unit]
  · exact Matrix.mul_zero _

/-! ## Congruence of the keys along equalities of words -/

/-- The tail lift key at a member is congruent under equality of the word, of the selection and heterogeneous equality
of the state and the window. -/
theorem tlLiftKeyAt_congr (i : F.ι) (t : ITree V.pieces) {W W' : List (Fin V.pieces)} (hW : W = W')
    {s s' : ℕ → Bool} (hs : s = s') {y : R.OMap (A.nw []) (A.nw (V.srcWord t W s))}
    {y' : R.OMap (A.nw []) (A.nw (V.srcWord t W' s'))} (hy : HEq y y') {m : A.Win W} {m' : A.Win W'}
    (hm : HEq m m') : Wa.tlLiftKeyAt F i t W s y m = Wa.tlLiftKeyAt F i t W' s' y' m' := by
  subst hW hs
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hm
  rfl

/-- The lift key at a member is congruent under equality of the word, of the selection and heterogeneous equality of
the windows. -/
theorem liftKeyAt_congr (i : F.ι) (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) {W W' : List (Fin V.pieces)}
    (hW : W = W') {s s' : ℕ → Bool} (hs : s = s') {mi : A.Win (V.srcWord t W s)} {mi' : A.Win (V.srcWord t W' s')}
    (hmi : HEq mi mi') {mo : A.Win W} {mo' : A.Win W'} (hmo : HEq mo mo') :
    Wa.liftKeyAt F i G t W s mi mo = Wa.liftKeyAt F i G t W' s' mi' mo' := by
  subst hW hs
  obtain rfl := eq_of_heq hmi
  obtain rfl := eq_of_heq hmo
  rfl

/-! ## The splits of the keys -/

/-- **The key of a carried three-cycle state splits at a join** (Section 15): along the left word reaching `j` from
`i`, on chain composites the key of `node l r` at `i` is `∑_{m'} (tlCodeAt i l) ⋆ (rmCodeAt j r)` over the window
codes `m'` below any bound of the window sizes, the left key with the selected positions of the left half, the right
key with those of the right half and the leaving wires of the node. -/
theorem tlCodeAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m Wn : ℕ)
    (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (Wa.tlCodeAt F i (.node l r) S o a m) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp (Wa.tlCodeAt F i l (S.splitL l.word.length) o a m' * X₁)
        (Wa.rmCodeAt F j r 0 true (S.splitR l.word.length) (3 - S.k) a m' m * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hk3 := Sel3.canon_k_le hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ m < A.winSize (3 - S.k) a
  · set nl := l.word.length with hnl
    set W := List.replicate (3 - S.k) a with hWdef
    set s := selOf S.ps (ITree.node l r).word.length true with hs
    have hkey : Wa.tlCodeAt F i (.node l r) S o a m = Wa.tlLiftKeyAt F i (.node l r) W s
        ((F.F i).cycYAt (V.srcWord (.node l r) W s) o) ((A.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) := by
      unfold tlCodeAt
      rw [dite_eq_left ⟨hS, hv.1, hv.2⟩]
    rw [hkey, tlLiftKeyAt_split hA hF hW hC l r htr W s _ (PhaseComp.obimod_cycYAt _ o)]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length true := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + (3 - S.k)) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ true (by simp)
    rw [A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hm'L : m' < A.winSize (3 - (S.splitL nl).k) a := by
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega]
      have hTL : Wa.tlLiftKeyAt F i l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s)
          ((F.F i).cycYAt (V.srcWord (.node l r) W s) o)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩)) =
          Wa.tlCodeAt F i l (S.splitL nl) o a m' := by
        unfold tlCodeAt
        rw [dite_eq_left ⟨hc_l, hlL, hm'L⟩]
        have hW' : V.srcWord r W (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX]
          congr 1
          omega
        refine tlLiftKeyAt_congr i l hW' hsL ?_ ?_
        · exact PhaseComp.cycYAt_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (A.castWin_symm_heq _ _).trans (A.winEquiv_symm_heq (by omega) a _ _)
      have hRM : Wa.liftKeyAt F j 1 r W (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩))
          ((A.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) = Wa.rmCodeAt F j r 0 true (S.splitR nl) (3 - S.k) a m' m := by
        unfold rmCodeAt
        rw [dite_eq_left ⟨hcR, hlR, by omega, by simp, hm', hv.2⟩, lineG_zero]
        exact liftKeyAt_congr j 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) HEq.rfl
      rw [hTL, hRM]
    · rw [tlCodeAt_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega] at h3)), chainComp_zero_mul_left]
  · rw [tlCodeAt_of_not (fun h => hv ⟨h.2.1, h.2.2⟩), splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hm
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [tlCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
      · rw [rmCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]
    · rw [rmCodeAt_of_not (fun h => hm h.2.2.2.2.2), chainComp_zero_mul_right]

/-- **The key of a routing splits at a join** (Section 15): along the left word reaching `j` from `i`, on chain
composites the key of `node l r` at `i` is `∑_{m'} (rmCodeAt i l) ⋆ (rmCodeAt j r)` over the window codes `m'` below
any bound of the window sizes; the left key keeps the `R`-line matrix and the entering window and has the wires
entering the right half as leaving wires, the right key has the unit `R`-line matrix. -/
theorem rmCodeAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces)
    (mi mo Wn : ℕ) (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (Wa.rmCodeAt F i (.node l r) g β S w a mi mo) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp
        (Wa.rmCodeAt F i l g true (S.splitL l.word.length) ((S.splitR l.word.length).k + w) a mi m' * X₁)
        (Wa.rmCodeAt F j r 0 β (S.splitR l.word.length) w a m' mo * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < A.winSize (S.k + w) a ∧ mo < A.winSize w a
  · set nl := l.word.length with hnl
    set W := List.replicate w a with hWdef
    set s := selOf S.ps (ITree.node l r).word.length β with hs
    have hsrc := srcWord_replicate (.node l r) S hS a hv.1 w β hv.2.2.1
    have hkey : Wa.rmCodeAt F i (.node l r) g β S w a mi mo = Wa.liftKeyAt F i (lineG R g) (.node l r) W s
        ((A.castWin hsrc).symm ((A.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
        ((A.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) := by
      unfold rmCodeAt
      rw [dite_eq_left ⟨hS, hv⟩]
    rw [hkey, liftKeyAt_split hA hF hW hC _ l r htr]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length β := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + w) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ β hv.2.2.1
    rw [A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hL : Wa.liftKeyAt F i (lineG R g) l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s)
          ((A.castWin hsrc).symm ((A.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩)) =
          Wa.rmCodeAt F i l g true (S.splitL nl) ((S.splitR nl).k + w) a mi m' := by
        unfold rmCodeAt
        rw [dite_eq_left ⟨hc_l, hlL, by omega, by simp,
          by rw [show (S.splitL nl).k + ((S.splitR nl).k + w) = S.k + w by omega]; exact hv.2.2.2.1, hm'⟩]
        refine liftKeyAt_congr i _ l hX hsL ?_ ((A.castWin_symm_heq _ _).trans HEq.rfl)
        exact (A.castWin_symm_heq _ _).trans ((A.winEquiv_symm_heq (by omega) a _ _).trans
          (A.castWin_symm_heq _ _).symm)
      have hR : Wa.liftKeyAt F j 1 r W (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩))
          ((A.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) = Wa.rmCodeAt F j r 0 β (S.splitR nl) w a m' mo := by
        unfold rmCodeAt
        rw [dite_eq_left ⟨hcR, hlR, by omega, hv.2.2.1, hm', hv.2.2.2.2⟩, lineG_zero]
        exact liftKeyAt_congr j 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) HEq.rfl
      rw [hL, hR]
    · rw [rmCodeAt_of_not (fun h => hm' h.2.2.2.2.2), chainComp_zero_mul_left]
  · rw [rmCodeAt_of_not (fun h => hv h.2), splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hk | hβ | hmi | hmo
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [rmCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
      · rw [rmCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]
    · rw [rmCodeAt_of_not (fun h => hk (by have := h.2.2.1; omega)), chainComp_zero_mul_left]
    · rw [rmCodeAt_of_not (fun h => hβ h.2.2.2.1), chainComp_zero_mul_right]
    · rw [rmCodeAt_of_not (fun h => hmi (by
        have h4 := h.2.2.2.2.1
        rwa [show (S.splitL l.word.length).k + ((S.splitR l.word.length).k + w) = S.k + w by omega] at h4)),
        chainComp_zero_mul_left]
    · rw [rmCodeAt_of_not (fun h => hmo h.2.2.2.2.2), chainComp_zero_mul_right]

/-- **The key of a three-cycle test splits at a join** (Section 15): along the left word reaching
`j` from `i`, on chain composites the key of `node l r` at `i` is `∑_{t, m} (tlCodeAt i l) ⋆ (rmCodeAt j r)` over the
diagonal cuts `t` of the `R` line and the window codes `m` below any bound of the window sizes, numbered
`i' = t · Wn + m`; the left key carries the three-cycle state with the positions of the left half, the right key
routes the positions of the right half with no leaving wires. -/
theorem testCodeAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) (Wn : ℕ)
    (hWn : ∀ k ≤ 3, A.winSize k a ≤ Wn) (hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (testCodeAt F i (.node l r) p₁ p₂ p₃ o a) * R.chainComp X₁ X₂ =
      ∑ i' ∈ Finset.range (Fintype.card R.Reg * Wn), R.chainComp
        (Wa.tlCodeAt F i l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o a (i' % Wn) * X₁)
        (Wa.rmCodeAt F j r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 a (i' % Wn)
          (i' / Wn * Fintype.card R.Reg + i' / Wn) * X₂) := by
  set S := Sel3.mk 3 p₁ p₂ p₃ with hSdef
  have hS : S.Canon (ITree.node l r).word.length := canon_sel3_three hp
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hk3' : S.k = 3 := rfl
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  rw [sum_range_mul_divmod (Fintype.card R.Reg) Wn (fun x y => R.chainComp
    (Wa.tlCodeAt F i l (S.splitL l.word.length) o a y * X₁)
    (Wa.rmCodeAt F j r 0 false (S.splitR l.word.length) 0 a y (x * Fintype.card R.Reg + x) * X₂))]
  by_cases ha : LettersAt (ITree.node l r).word S.ps a
  · set nl := l.word.length with hnl
    set s := selOf [p₁, p₂, p₃] (ITree.node l r).word.length false with hs
    have hkey : testCodeAt F i (.node l r) p₁ p₂ p₃ o a = atUnit (R.regAlgebra laws) (A.act (ITree.node l r).word
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
          (ocomp laws (F.liftAt i (.node l r) [] s) ((F.F i).cycYAt (V.srcWord (.node l r) [] s) o)))) := by
      unfold testCodeAt
      rw [ite_eq_left ⟨hp, ha⟩]
    rw [hkey]
    refine (testKeyAt_split hA hF hW hC l r htr s _ (PhaseComp.obimod_cycYAt _ o) X₁ X₂).trans ?_
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
      rfl
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length false := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
      rfl
    have hlR := lettersAt_splitR hS' ha
    have hlL := lettersAt_splitL hS' ha
    have hX : V.srcWord r [] (cutSelR nl s) = List.replicate ((S.splitR nl).k + 0) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR 0 false (fun _ => rfl)
    rw [← (Fintype.equivFin R.Reg).symm.sum_comp, ← sum_range_dite (le_refl _)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxc : x < Fintype.card R.Reg := Finset.mem_range.mp hx
    rw [dite_eq_left hxc, A.sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hk3 : 3 - (S.splitL nl).k = (S.splitR nl).k + 0 := by omega
      have hTL : Wa.tlLiftKeyAt F i l (V.srcWord r [] (cutSelR nl s)) (cutSelL nl s)
          ((F.F i).cycYAt (V.srcWord (.node l r) [] s) o)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩)) =
          Wa.tlCodeAt F i l (S.splitL nl) o a m' := by
        unfold tlCodeAt
        rw [dite_eq_left ⟨hc_l, hlL, by rw [hk3]; exact hm'⟩]
        have hW' : V.srcWord r [] (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX, hk3]
        refine tlLiftKeyAt_congr i l hW' hsL ?_ ?_
        · exact PhaseComp.cycYAt_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (A.castWin_symm_heq _ _).trans (A.winEquiv_symm_heq hk3.symm a _ _)
      have hx0 : x * Fintype.card R.Reg + x < A.winSize 0 a := by
        simp only [PhaseAction.winSize, pow_zero, mul_one]
        nlinarith
      have hmo : (A.winEquiv 0 a).symm ⟨x * Fintype.card R.Reg + x, hx0⟩ =
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, wireNil A) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [A.winEquiv_zero_val]
        simp
      have hRM : Wa.liftKeyAt F j 1 r [] (cutSelR nl s)
          ((A.castWin hX).symm ((A.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩))
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, wireNil A) =
          Wa.rmCodeAt F j r 0 false (S.splitR nl) 0 a m' (x * Fintype.card R.Reg + x) := by
        unfold rmCodeAt
        rw [dite_eq_left ⟨hcR, hlR, by omega, fun _ => rfl, hm', hx0⟩, lineG_zero]
        refine liftKeyAt_congr j 1 r rfl hsR ((A.castWin_symm_heq _ _).trans (A.castWin_symm_heq _ _).symm) ?_
        rw [hmo]
      rw [hTL, hRM]
    · rw [tlCodeAt_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + 0 by omega] at h3)), chainComp_zero_mul_left]
  · have h0 : testCodeAt F i (.node l r) p₁ p₂ p₃ o a = 0 := by
      unfold testCodeAt
      rw [ite_eq_right (fun h => ha h.2)]
    rw [h0, splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m' _ => ?_).symm
    rcases not_lettersAt_split hS' ha with hl' | hl'
    · rw [tlCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
    · rw [rmCodeAt_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
