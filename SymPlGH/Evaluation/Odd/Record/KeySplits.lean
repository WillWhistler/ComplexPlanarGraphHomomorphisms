module

public import SymPlGH.Evaluation.Odd.Record.KeyWindows

/-!
# The keys of a node of a tree of intervals and their splits at a join

Lemma 15.24 (the invariance under each required three-cycle is tested by compressing it to this space; each entry is
computed down the tree, a moving neutral input passing every ordinary letter by a fixed map and meeting its action at
its letter, keeping at every interval cut its two end indices and those of the at most two other moving inputs).

The keys of a node `t` are read from codes:

* `rmCode t g β S w a mi mo`: the key `liftKey` of the routing of the letters at the canonical selection `S` (all of
  the piece `a`) with `w` leaving wires of the piece `a`, the `R`-line matrix `lineG g`, the wires selected or not by
  `β`, read at the window codes `mi`, `mo`;
* `tlCode t S o a m`: the key `tlLiftKey` of the three-cycle state of orientation `o` of three wires of the piece `a`
  carried by the routing of `S` with `3 - k` leaving wires, read at the window code `m`;
* `testCode t p₁ p₂ p₃ o a`: the action of the state of the three-cycle of the positions `p₁ < p₂ < p₃` of the piece
  `a`, of orientation `o`.

Each is `0` on codes that are not canonical. At a join `node l r` each splits on chain composites over a range of
window codes into keys of the two children (`tlCode_split`, `rmCode_split`, `testCode_split`); the key of the second
child with the `R`-line matrix `E_{s s'}` inserted is again a key (`lineInsert_rmCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

namespace VerificationData
open VerShared (opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## `R`-line matrices of numbers -/

variable (R) in
/-- **The `R`-line matrix unit at two numbers**, `0` out of range. -/
def lineUnitN (i j : ℕ) : Matrix R.Reg R.Reg L.K :=
  if h : i < Fintype.card R.Reg ∧ j < Fintype.card R.Reg then
    Matrix.of fun r r' => lineUnit R ⟨i, h.1⟩ ⟨j, h.2⟩ (r, ()) (r', ())
  else 0

variable (R) in
/-- **The `R`-line matrix of a number**: `1` at `0`, `E_{s s'}` at `1 + s c + s'`. -/
def lineG (g : ℕ) : Matrix R.Reg R.Reg L.K :=
  if g = 0 then 1 else lineUnitN R ((g - 1) / Fintype.card R.Reg) ((g - 1) % Fintype.card R.Reg)

/-- The line operator at index `0` is the identity. -/
theorem lineG_zero : lineG R 0 = 1 := by simp [lineG]

/-- The line operator at index `1 + s |Reg| + s'` is the line unit at `(s, s')`. -/
theorem lineG_unit (s s' : Fin (Fintype.card R.Reg)) :
    lineG R (1 + s.val * Fintype.card R.Reg + s'.val) =
      Matrix.of fun r r' => lineUnit R s s' (r, ()) (r', ()) := by
  have hc : 0 < Fintype.card R.Reg := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hq : (1 + s.val * Fintype.card R.Reg + s'.val - 1) / Fintype.card R.Reg = s.val := by
    rw [show 1 + s.val * Fintype.card R.Reg + s'.val - 1 = s'.val + s.val * Fintype.card R.Reg by omega,
      Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt s'.isLt, Nat.zero_add]
  have hr : (1 + s.val * Fintype.card R.Reg + s'.val - 1) % Fintype.card R.Reg = s'.val := by
    rw [show 1 + s.val * Fintype.card R.Reg + s'.val - 1 = s'.val + s.val * Fintype.card R.Reg by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s'.isLt]
  unfold lineG
  rw [ite_eq_right (by omega), hq, hr]
  unfold lineUnitN
  rw [dite_eq_left ⟨s.isLt, s'.isLt⟩]

/-! ## Congruence of the keys along equalities of words -/

/-- The tail lift key is congruent under equality of the word, of the selection and heterogeneous equality of the
state and the window. -/
theorem tlLiftKey_congr (t : ITree V.pieces) {W W' : List (Fin V.pieces)} (hW : W = W') {s s' : ℕ → Bool}
    (hs : s = s') {y : R.OMap [] (R.jflat V.base (V.srcWord t W s))} {y' : R.OMap [] (R.jflat V.base (V.srcWord t W' s'))}
    (hy : HEq y y') {m : V.Win W} {m' : V.Win W'} (hm : HEq m m') :
    V.tlLiftKey t W s y m = V.tlLiftKey t W' s' y' m' := by
  subst hW hs
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hm
  rfl

/-- The lift key is congruent under equality of the word, of the selection and heterogeneous equality of the windows.
-/
theorem liftKey_congr (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) {W W' : List (Fin V.pieces)} (hW : W = W')
    {s s' : ℕ → Bool} (hs : s = s') {mi : V.Win (V.srcWord t W s)} {mi' : V.Win (V.srcWord t W' s')}
    (hmi : HEq mi mi') {mo : V.Win W} {mo' : V.Win W'} (hmo : HEq mo mo') :
    V.liftKey G t W s mi mo = V.liftKey G t W' s' mi' mo' := by
  subst hW hs
  obtain rfl := eq_of_heq hmi
  obtain rfl := eq_of_heq hmo
  rfl

/-- The three-cycle state is congruent under equality of words. -/
theorem cycY_heq {W W' : List (Fin V.pieces)} (h : W = W') (o : ℕ) : HEq (V.cycY W o) (V.cycY W' o) := by
  subst h
  rfl

/-! ## The three-cycle state of three wires of one piece -/

/-- The permutation `cyc3 o` of `Fin 3` is a three-cycle. -/
theorem isThreeCycle_cyc3 (o : ℕ) : (cyc3 o).IsThreeCycle := by
  unfold cyc3
  split_ifs
  · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cyc3)

/-- The cycle permutation of a repeated piece of length three is `cyc3 o`. -/
theorem cycPerm_replicate (a : Fin V.pieces) (o : ℕ) : cycPerm (List.replicate 3 a) o = cyc3 o := by
  unfold cycPerm
  rw [dite_eq_left (by simp)]
  exact Equiv.ext fun x => rfl

end VerShared

namespace VerificationData
open VerShared (LettersAt cycPerm cycPerm_replicate srcWord_replicate)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The three-cycle state of three wires of one live piece exists.** -/
theorem exists_cycState (a : Fin V.pieces) (ha : V.Live a) (o : ℕ) :
    ∃ y : V.NMor [] (List.replicate 3 a),
      y.ω = opCoords (List.replicate 3 a) (V.permOp (List.replicate 3 a) (cycPerm (List.replicate 3 a) o)) := by
  obtain ⟨D, -, hD⟩ := placedCycle (V := V) (List.replicate 3 a)
    (fun p hp => (List.eq_of_mem_replicate hp).symm ▸ ha) (cycPerm (List.replicate 3 a) o)
    (by rw [cycPerm_replicate]; exact isThreeCycle_cyc3 o)
    (fun i _ => by rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_replicate, List.getElem_replicate])
  exact ⟨D, hD⟩

open Classical in
/-- On a live word of three equal pieces, the three-cycle state is a normal morphism whose coordinates are those of
the permutation operator of the cycle. -/
theorem cycY_spec (W : List (Fin V.pieces)) (o : ℕ) (hW : ∃ a, W = List.replicate 3 a) (hl : V.LiveWord W) :
    ∃ y : V.NMor [] W, y.1 = V.cycY W o ∧ y.ω = opCoords W (V.permOp W (cycPerm W o)) := by
  obtain ⟨a, rfl⟩ := hW
  obtain ⟨y, hy⟩ := exists_cycState (V := V) a (hl a (by simp)) o
  have h : ∃ (y : R.OMap [] (R.jflat V.base (List.replicate 3 a))) (hy : y ∈ V.actual [] (List.replicate 3 a)),
      NMor.ω (V := V) ⟨y, hy⟩ = opCoords (List.replicate 3 a)
        (V.permOp (List.replicate 3 a) (cycPerm (List.replicate 3 a) o)) := ⟨y.1, y.2, hy⟩
  obtain ⟨hmem, hω⟩ := Classical.choose_spec h
  refine ⟨⟨Classical.choose h, hmem⟩, ?_, hω⟩
  unfold cycY
  rw [dite_eq_left h]
  rfl

/-- The three-cycle state of three wires is an actual state (zero when there is none). -/
theorem cycY_mem (W : List (Fin V.pieces)) (o : ℕ) : V.cycY W o ∈ V.actual [] W := by
  classical
  unfold cycY
  split_ifs with h
  · obtain ⟨hmem, -⟩ := Classical.choose_spec h
    exact hmem
  · exact Submodule.zero_mem _

/-- The three-cycle state is a bimodule map. -/
theorem obimod_cycY (W : List (Fin V.pieces)) (o : ℕ) (_hW : ∃ a, W = List.replicate 3 a) :
    R.OBimod laws (V.cycY W o) :=
  V.obimod_actual (cycY_mem W o)

/-! ## The keys -/

variable (V) in
/-- **The key of a routing of the letters at a selection with leaving wires** at a node, from its code: the
`R`-line matrix `lineG g`, the wires selected when `β`, the canonical selection `S` of letters of the piece `a`, `w`
leaving wires of the piece `a`, the window codes `mi` (entering) and `mo` (leaving); `0` on other codes. -/
def rmCode (t : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < V.winSize (S.k + w) a ∧ mo < V.winSize w a then
    V.liftKey (lineG R g) t (List.replicate w a) (selOf S.ps t.word.length β)
      ((V.castWin (srcWord_replicate t S h.1 a h.2.1 w β h.2.2.2.1)).symm
        ((V.winEquiv (S.k + w) a).symm ⟨mi, h.2.2.2.2.1⟩))
      ((V.winEquiv w a).symm ⟨mo, h.2.2.2.2.2⟩)
  else 0

variable (V) in
/-- **The key of a carried three-cycle state with leaving wires** at a node, from its code: the canonical selection
`S` of letters of the piece `a` moved inside the node, the orientation `o`, the window code `m` of the `3 - k` leaving
wires of the piece `a`; `0` on other codes. -/
def tlCode (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < V.winSize (3 - S.k) a then
    V.tlLiftKey t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)
      (V.cycY (V.srcWord t (List.replicate (3 - S.k) a) (selOf S.ps t.word.length true)) o)
      ((V.winEquiv (3 - S.k) a).symm ⟨m, h.2.2⟩)
  else 0

/-- The removal code vanishes when its selection is not canonical, does not read the piece, or its window indices are
out of range. -/
theorem rmCode_of_not {t : ITree V.pieces} {g : ℕ} {β : Bool} {S : Sel3} {w : ℕ} {a : Fin V.pieces} {mi mo : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < V.winSize (S.k + w) a ∧ mo < V.winSize w a)) : V.rmCode t g β S w a mi mo = 0 := by
  unfold rmCode
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- The tail code vanishes when its selection is not canonical, does not read the piece, or its window index is out of
range. -/
theorem tlCode_of_not {t : ITree V.pieces} {S : Sel3} {o : ℕ} {a : Fin V.pieces} {m : ℕ}
    (h : ¬ (S.Canon t.word.length ∧ LettersAt t.word S.ps a ∧ m < V.winSize (3 - S.k) a)) :
    V.tlCode t S o a m = 0 := by
  unfold tlCode
  rw [dite_eq_right_iff]
  exact fun h' => absurd h' h

/-- **The `R`-line matrix `E_{s s'}` inserted before a key of a routing** is the key with that `R`-line matrix. -/
theorem lineInsert_rmCode (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) (β : Bool) (S : Sel3) (w : ℕ)
    (a : Fin V.pieces) (mi mo : ℕ) :
    R.lineInsert (lineUnit R s s') * V.rmCode t 0 β S w a mi mo =
      V.rmCode t (1 + s.val * Fintype.card R.Reg + s'.val) β S w a mi mo := by
  unfold rmCode
  split_ifs with h
  · simp only [liftKey, rmKey, lineG_zero]
    rw [lineInsert_mul_lineKron, lineG_unit]
  · exact Matrix.mul_zero _

/-! ## Letters at the halves of a selection -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (Sel3 Sel3.ps_splitL Sel3.ps_splitR)

/-- If a canonical selection of `A ++ B` reads the piece `a`, so does its left part in `A`. -/
theorem lettersAt_splitL {A B : List (Fin V.pieces)} {S : Sel3} (hS : S.Canon (A.length + B.length))
    {a : Fin V.pieces} (h : LettersAt (A ++ B) S.ps a) : LettersAt A (S.splitL A.length).ps a := by
  intro q hq
  rw [Sel3.ps_splitL hS] at hq
  obtain ⟨hq, hlt⟩ := List.mem_filter.mp hq
  have := h q hq
  rwa [List.getElem?_append_left (by simpa using hlt)] at this

/-- If a canonical selection of `A ++ B` reads the piece `a`, so does its right part in `B`. -/
theorem lettersAt_splitR {A B : List (Fin V.pieces)} {S : Sel3} (hS : S.Canon (A.length + B.length))
    {a : Fin V.pieces} (h : LettersAt (A ++ B) S.ps a) : LettersAt B (S.splitR A.length).ps a := by
  intro q hq
  rw [Sel3.ps_splitR hS] at hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hx, hle⟩ := List.mem_filter.mp hx
  simp only [decide_eq_true_eq] at hle
  have := h x hx
  rwa [List.getElem?_append_right hle] at this

/-- If a canonical selection of `A ++ B` does not read the piece `a`, then its left part in `A` or its right part in
`B` does not. -/
theorem not_lettersAt_split {A B : List (Fin V.pieces)} {S : Sel3} (hS : S.Canon (A.length + B.length))
    {a : Fin V.pieces} (h : ¬ LettersAt (A ++ B) S.ps a) :
    ¬ LettersAt A (S.splitL A.length).ps a ∨ ¬ LettersAt B (S.splitR A.length).ps a := by
  by_contra hc
  simp only [not_or, not_not] at hc
  apply h
  intro q hq
  by_cases hlt : q < A.length
  · have hq' : q ∈ (S.splitL A.length).ps := by
      rw [Sel3.ps_splitL hS]
      exact List.mem_filter.mpr ⟨hq, by simpa using hlt⟩
    rw [List.getElem?_append_left hlt]
    exact hc.1 q hq'
  · have hq' : q - A.length ∈ (S.splitR A.length).ps := by
      rw [Sel3.ps_splitR hS]
      exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hlt⟩, rfl⟩
    rw [List.getElem?_append_right (Nat.not_lt.mp hlt)]
    exact hc.2 _ hq'

end VerShared

namespace VerificationData

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Casting a window back along an equality of words gives a heterogeneously equal window. -/
theorem castWin_symm_heq {X Y : List (Fin V.pieces)} (h : X = Y) (w : V.Win Y) : HEq ((V.castWin h).symm w) w := by
  subst h
  rfl

/-- Windows numbered by the same `m` at equal depths are heterogeneously equal. -/
theorem winEquiv_symm_heq {k k' : ℕ} (hk : k = k') (a : Fin V.pieces) {m : ℕ} (h : m < V.winSize k a)
    (h' : m < V.winSize k' a) : HEq ((V.winEquiv k a).symm ⟨m, h⟩) ((V.winEquiv k' a).symm ⟨m, h'⟩) := by
  subst hk
  rfl

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The split of the zero key times any vector is zero. -/
theorem splitKey_zero_mul (l r : ITree V.pieces)
    (X : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base ++ r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (0 : Matrix (R.Reg × WordIdx R.letterDim ((ITree.node l r).word.map V.base))
      (R.Reg × WordIdx R.letterDim ((ITree.node l r).word.map V.base)) L.K) * X = 0 := by
  show Matrix.submatrix (0 : Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base))
    (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) L.K) _ _ * X = 0
  ext p q
  simp [Matrix.mul_apply]

/-- The chain composition with a zero left factor is zero. -/
theorem chainComp_zero_mul_left {A B : List (Fin V.pieces)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    R.chainComp ((0 : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base))
      (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K) * X₁) Y = 0 := by
  rw [Matrix.zero_mul]
  ext p q
  simp [RecordDatum.chainComp]

/-- The chain composition with a zero right factor is zero. -/
theorem chainComp_zero_mul_right {A B : List (Fin V.pieces)}
    (Y : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    R.chainComp Y ((0 : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base))
      (R.Reg × WordIdx R.letterDim (B.map V.base)) L.K) * X₂) = 0 := by
  rw [Matrix.zero_mul]
  ext p q
  simp [RecordDatum.chainComp]

/-- The word of a node has the combined length of the words of its children. -/
theorem length_word_node (l r : ITree V.pieces) : (ITree.node l r).word.length = l.word.length + r.word.length := by
  simp

end VerShared

namespace VerificationData
open VerShared (LettersAt chainComp_zero_mul_left chainComp_zero_mul_right length_word_node lettersAt_splitL
  lettersAt_splitR not_lettersAt_split splitKey splitKey_zero_mul srcWord_replicate)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The splits of the keys -/

/-- **The key of a carried three-cycle state splits at a join** (Section 15): on chain composites, the key of
`node l r` is `∑_{m'} (tlCode l) ⋆ (rmCode r)` over the window codes `m'` below any bound of the window sizes, the
left key with the selected positions of the left half, the right key with those of the right half and the leaving
wires of the node. -/
theorem tlCode_split (l r : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m Wn : ℕ)
    (hWn : ∀ k ≤ 3, V.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.tlCode (.node l r) S o a m) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp (V.tlCode l (S.splitL l.word.length) o a m' * X₁)
        (V.rmCode r 0 true (S.splitR l.word.length) (3 - S.k) a m' m * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hk3 := Sel3.canon_k_le hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ m < V.winSize (3 - S.k) a
  · set nl := l.word.length with hnl
    set W := List.replicate (3 - S.k) a with hW
    set s := selOf S.ps (ITree.node l r).word.length true with hs
    have hsrc : V.srcWord (.node l r) W s = List.replicate 3 a := by
      rw [srcWord_replicate (.node l r) S hS a hv.1 (3 - S.k) true (by simp)]
      congr 1
      omega
    have hkey : V.tlCode (.node l r) S o a m = V.tlLiftKey (.node l r) W s (V.cycY (V.srcWord (.node l r) W s) o)
        ((V.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) := by
      unfold tlCode
      rw [dite_eq_left ⟨hS, hv.1, hv.2⟩]
    rw [hkey, tlLiftKey_split l r W s _ (obimod_cycY _ o ⟨a, hsrc⟩)]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length true := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + (3 - S.k)) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ true (by simp)
    rw [sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hm'L : m' < V.winSize (3 - (S.splitL nl).k) a := by
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega]
      have hTL : V.tlLiftKey l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s) (V.cycY (V.srcWord (.node l r) W s) o)
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩)) =
          V.tlCode l (S.splitL nl) o a m' := by
        unfold tlCode
        rw [dite_eq_left ⟨hc_l, hlL, hm'L⟩]
        have hW' : V.srcWord r W (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX]
          congr 1
          omega
        refine tlLiftKey_congr l hW' hsL ?_ ?_
        · exact cycY_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (castWin_symm_heq _ _).trans (winEquiv_symm_heq (by omega) a _ _)
      have hRM : V.liftKey 1 r W (cutSelR nl s)
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + (3 - S.k)) a).symm ⟨m', hm'⟩))
          ((V.winEquiv (3 - S.k) a).symm ⟨m, hv.2⟩) = V.rmCode r 0 true (S.splitR nl) (3 - S.k) a m' m := by
        unfold rmCode
        rw [dite_eq_left ⟨hcR, hlR, by omega, by simp, hm', hv.2⟩, lineG_zero]
        exact liftKey_congr 1 r rfl hsR ((castWin_symm_heq _ _).trans (castWin_symm_heq _ _).symm) HEq.rfl
      rw [hTL, hRM]
    · rw [tlCode_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + (3 - S.k) by omega] at h3)), chainComp_zero_mul_left]
  · rw [tlCode_of_not (fun h => hv ⟨h.2.1, h.2.2⟩), splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hm
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [tlCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
      · rw [rmCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]
    · rw [rmCode_of_not (fun h => hm h.2.2.2.2.2), chainComp_zero_mul_right]

/-- **The key of a routing splits at a join** (Section 15): on chain composites, the key of `node l r` is
`∑_{m'} (rmCode l) ⋆ (rmCode r)` over the window codes `m'` below any bound of the window sizes; the left key keeps
the `R`-line matrix and the entering window and has the wires entering the right half as leaving wires, the right key
has the unit `R`-line matrix. -/
theorem rmCode_split (l r : ITree V.pieces) (g : ℕ) (β : Bool) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo Wn : ℕ)
    (hWn : ∀ k ≤ 3, V.winSize k a ≤ Wn) (hS : S.Canon (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.rmCode (.node l r) g β S w a mi mo) * R.chainComp X₁ X₂ =
      ∑ m' ∈ Finset.range Wn, R.chainComp
        (V.rmCode l g true (S.splitL l.word.length) ((S.splitR l.word.length).k + w) a mi m' * X₁)
        (V.rmCode r 0 β (S.splitR l.word.length) w a m' mo * X₂) := by
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  by_cases hv : LettersAt (ITree.node l r).word S.ps a ∧ S.k + w ≤ 3 ∧ (β = false → w = 0) ∧
      mi < V.winSize (S.k + w) a ∧ mo < V.winSize w a
  · set nl := l.word.length with hnl
    set W := List.replicate w a with hW
    set s := selOf S.ps (ITree.node l r).word.length β with hs
    have hsrc := srcWord_replicate (.node l r) S hS a hv.1 w β hv.2.2.1
    have hkey : V.rmCode (.node l r) g β S w a mi mo = V.liftKey (lineG R g) (.node l r) W s
        ((V.castWin hsrc).symm ((V.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
        ((V.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) := by
      unfold rmCode
      rw [dite_eq_left ⟨hS, hv⟩]
    rw [hkey, liftKey_split]
    have hsL : cutSelL nl s = selOf (S.splitL nl).ps nl true := by
      rw [hs, cutSelL_selOf _ (by simp [hnl]), Sel3.ps_splitL hS]
    have hsR : cutSelR nl s = selOf (S.splitR nl).ps r.word.length β := by
      rw [hs, length_word_node, cutSelR_selOf, Sel3.ps_splitR hS']
    have hlR := lettersAt_splitR hS' hv.1
    have hlL := lettersAt_splitL hS' hv.1
    have hX : V.srcWord r W (cutSelR nl s) = List.replicate ((S.splitR nl).k + w) a := by
      rw [hsR]
      exact srcWord_replicate r _ hcR a hlR _ β hv.2.2.1
    rw [sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hL : V.liftKey (lineG R g) l (V.srcWord r W (cutSelR nl s)) (cutSelL nl s)
          ((V.castWin hsrc).symm ((V.winEquiv (S.k + w) a).symm ⟨mi, hv.2.2.2.1⟩))
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩)) =
          V.rmCode l g true (S.splitL nl) ((S.splitR nl).k + w) a mi m' := by
        unfold rmCode
        rw [dite_eq_left ⟨hc_l, hlL, by omega, by simp,
          by rw [show (S.splitL nl).k + ((S.splitR nl).k + w) = S.k + w by omega]; exact hv.2.2.2.1, hm'⟩]
        refine liftKey_congr _ l hX hsL ?_ ((castWin_symm_heq _ _).trans HEq.rfl)
        exact (castWin_symm_heq _ _).trans ((winEquiv_symm_heq (by omega) a _ _).trans (castWin_symm_heq _ _).symm)
      have hR : V.liftKey 1 r W (cutSelR nl s)
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + w) a).symm ⟨m', hm'⟩))
          ((V.winEquiv w a).symm ⟨mo, hv.2.2.2.2⟩) = V.rmCode r 0 β (S.splitR nl) w a m' mo := by
        unfold rmCode
        rw [dite_eq_left ⟨hcR, hlR, by omega, hv.2.2.1, hm', hv.2.2.2.2⟩, lineG_zero]
        exact liftKey_congr 1 r rfl hsR ((castWin_symm_heq _ _).trans (castWin_symm_heq _ _).symm) HEq.rfl
      rw [hL, hR]
    · rw [rmCode_of_not (fun h => hm' h.2.2.2.2.2), chainComp_zero_mul_left]
  · rw [rmCode_of_not (fun h => hv h.2), splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun m' _ => ?_).symm
    simp only [not_and_or] at hv
    rcases hv with hl | hk | hβ | hmi | hmo
    · rcases not_lettersAt_split hS' hl with hl' | hl'
      · rw [rmCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
      · rw [rmCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]
    · rw [rmCode_of_not (fun h => hk (by have := h.2.2.1; omega)), chainComp_zero_mul_left]
    · rw [rmCode_of_not (fun h => hβ h.2.2.2.1), chainComp_zero_mul_right]
    · rw [rmCode_of_not (fun h => hmi (by
        have h4 := h.2.2.2.2.1
        rwa [show (S.splitL l.word.length).k + ((S.splitR l.word.length).k + w) = S.k + w by omega] at h4)),
        chainComp_zero_mul_left]
    · rw [rmCode_of_not (fun h => hmo h.2.2.2.2.2), chainComp_zero_mul_right]

/-! ## The three-cycle tests -/

/-- **The three-cycle of three positions** `p₁ < p₂ < p₃ < n`: `p₁ → p₂ → p₃ → p₁` at orientation `0`, its inverse at
any other orientation. -/
def cycAt (n p₁ p₂ p₃ o : ℕ) (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n) : Equiv.Perm (Fin n) :=
  if o = 0 then Equiv.swap ⟨p₁, by omega⟩ ⟨p₃, h.2.2⟩ * Equiv.swap ⟨p₁, by omega⟩ ⟨p₂, by omega⟩
  else Equiv.swap ⟨p₁, by omega⟩ ⟨p₂, by omega⟩ * Equiv.swap ⟨p₁, by omega⟩ ⟨p₃, h.2.2⟩

/-- The cycle at three increasing positions `p₁ < p₂ < p₃ < n` is a three-cycle. -/
theorem isThreeCycle_cycAt {n p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n) :
    (cycAt n p₁ p₂ p₃ o h).IsThreeCycle := by
  unfold cycAt
  split_ifs
  · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)
  · exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)

/-- The values of the three-cycle at its three positions and elsewhere. -/
theorem cycAt_val {n p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n) (x : Fin n) :
    (cycAt n p₁ p₂ p₃ o h x).val =
      if x.val = p₁ then (if o = 0 then p₂ else p₃) else if x.val = p₂ then (if o = 0 then p₃ else p₁)
      else if x.val = p₃ then (if o = 0 then p₁ else p₂) else x.val := by
  unfold cycAt
  by_cases ho : o = 0
  · simp only [ho, ite_true, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega
  · simp only [ho, ite_false, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega

/-- The positions moved by the cycle at `p₁, p₂, p₃` are exactly those three positions. -/
theorem movedSel_cycAt {n p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n) :
    movedSel (cycAt n p₁ p₂ p₃ o h) = selOf [p₁, p₂, p₃] n false := by
  funext q
  simp only [movedSel, selOf]
  by_cases hq : q < n
  · rw [dite_eq_left hq, ite_eq_left hq]
    congr 1
    apply propext
    rw [ne_eq, Fin.ext_iff, cycAt_val h]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    split_ifs <;> omega
  · rw [dite_eq_right hq, ite_eq_right hq]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- If the word reads `a` at `p₁, p₂, p₃`, then it reads `a` at each of them. -/
theorem lettersAt_three {w : List (Fin V.pieces)} {p₁ p₂ p₃ : ℕ} {a : Fin V.pieces}
    (h : LettersAt w [p₁, p₂, p₃] a) (q : ℕ) (hq : q = p₁ ∨ q = p₂ ∨ q = p₃) : w[q]? = some a :=
  h q (by simp; omega)

end VerShared

namespace VerificationData
open VerShared (LettersAt)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

open Classical in
variable (V) in
/-- **The key of a three-cycle test** at a node, from its code: the action of the state of the three-cycle of the
positions `p₁ < p₂ < p₃` (letters of the piece `a`) of orientation `o`; `0` on other codes. -/
def testCode (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : (p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length) ∧ LettersAt t.word [p₁, p₂, p₃] a then
    if hS : ∃ S : V.NMor [] t.word,
        S.ω = opCoords t.word (V.permOp t.word (cycAt t.word.length p₁ p₂ p₃ o h.1)) then
      V.stateMat t.word (Classical.choose hS)
    else 0
  else 0

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cycAt cycAt_val)

/-- A cycle at three positions carrying the same piece preserves the piece at every moved position. -/
theorem hlet_cycAt {w : List (Fin V.pieces)} {p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < w.length)
    {a : Fin V.pieces} (ha : LettersAt w [p₁, p₂, p₃] a) (i : Fin w.length)
    (hi : cycAt w.length p₁ p₂ p₃ o h i ≠ i) : w.get (cycAt w.length p₁ p₂ p₃ o h i) = w.get i := by
  have hv := cycAt_val (o := o) h i
  have hmem : i.val = p₁ ∨ i.val = p₂ ∨ i.val = p₃ := by
    by_contra hn
    simp only [not_or] at hn
    apply hi
    apply Fin.ext
    rw [hv]
    simp [hn.1, hn.2.1, hn.2.2]
  have hmem' : (cycAt w.length p₁ p₂ p₃ o h i).val = p₁ ∨ (cycAt w.length p₁ p₂ p₃ o h i).val = p₂ ∨
      (cycAt w.length p₁ p₂ p₃ o h i).val = p₃ := by
    rw [hv]
    split_ifs <;> omega
  have e1 := lettersAt_three ha _ hmem
  have e2 := lettersAt_three ha _ hmem'
  rw [List.getElem?_eq_getElem i.isLt] at e1
  rw [List.getElem?_eq_getElem (cycAt w.length p₁ p₂ p₃ o h i).isLt] at e2
  rw [List.get_eq_getElem, List.get_eq_getElem, Option.some.inj e1, Option.some.inj e2]

end VerShared

namespace VerificationData
open VerShared (LettersAt hlet_cycAt)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- On a live word with the same piece at three increasing positions, there is a normal morphism whose coordinates are
those of the permutation operator of the cycle there. -/
theorem exists_testState (w : List (Fin V.pieces)) {p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < w.length)
    {a : Fin V.pieces} (ha : LettersAt w [p₁, p₂, p₃] a) (hw : V.LiveWord w) :
    ∃ S : V.NMor [] w, S.ω = opCoords w (V.permOp w (cycAt w.length p₁ p₂ p₃ o h)) := by
  obtain ⟨D, -, hD⟩ := placedCycle (V := V) w hw (cycAt w.length p₁ p₂ p₃ o h) (isThreeCycle_cycAt h)
    (hlet_cycAt h ha)
  exact ⟨D, hD⟩

/-- The values of the cycle `cyc3 o`: the forward cycle for `o = 0` and the backward one otherwise. -/
theorem cyc3_val (o : ℕ) (i : Fin 3) :
    (cyc3 o i).val = if i.val = 0 then (if o = 0 then 1 else 2) else if i.val = 1 then (if o = 0 then 2 else 0)
      else (if o = 0 then 0 else 1) := by
  unfold cyc3
  by_cases ho : o = 0 <;> fin_cases i <;> simp [ho] <;> decide

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cyc3 selOf)

/-- On a word of length three, the cycle permutation acts as `cyc3 o`. -/
theorem cycPerm_val (W : List (Fin V.pieces)) (h : W.length = 3) (o : ℕ) (q : Fin W.length) :
    (cycPerm W o q).val = (cyc3 o ⟨q.val, h ▸ q.isLt⟩).val := by
  unfold cycPerm
  rw [dite_eq_left h]
  rfl

/-- **The selected positions of three positions**, in order. -/
theorem selIdx_three (B : List (Fin V.pieces)) {p₁ p₂ p₃ : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < B.length) :
    selIdx B (selFin B (selOf [p₁, p₂, p₃] B.length false)) =
      [⟨p₁, by omega⟩, ⟨p₂, by omega⟩, ⟨p₃, h.2.2⟩] := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_finRange _).filter _) ?_ ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Fin.mk_lt_mk, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    omega
  · intro x
    simp only [selIdx, List.mem_filter, List.mem_finRange, true_and, selFin, selOf, ite_eq_left x.isLt,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]

/-- The selection route of three increasing positions sends them to `0`, `1` and `2`. -/
theorem selRoute_three (B : List (Fin V.pieces)) {p₁ p₂ p₃ : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < B.length) :
    selRoute B (selFin B (selOf [p₁, p₂, p₃] B.length false)) p₁ = 0 ∧
      selRoute B (selFin B (selOf [p₁, p₂, p₃] B.length false)) p₂ = 1 ∧
      selRoute B (selFin B (selOf [p₁, p₂, p₃] B.length false)) p₃ = 2 := by
  have hsel : ∀ q (hq : q < B.length), q = p₁ ∨ q = p₂ ∨ q = p₃ →
      selFin B (selOf [p₁, p₂, p₃] B.length false) ⟨q, hq⟩ = true := by
    intro q hq hq'
    simp only [selFin, selOf, ite_eq_left hq, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact hq'
  refine ⟨?_, ?_, ?_⟩
  · unfold selRoute
    rw [dite_eq_left (by omega), ite_eq_left (hsel _ (by omega) (Or.inl rfl)), selIdx_three B h]
    exact List.idxOf_cons_eq _ rfl
  · unfold selRoute
    rw [dite_eq_left (by omega), ite_eq_left (hsel _ (by omega) (Or.inr (Or.inl rfl))), selIdx_three B h,
      List.idxOf_cons_ne _ (by simp [Fin.ext_iff]; omega), List.idxOf_cons_eq _ rfl]
  · unfold selRoute
    rw [dite_eq_left h.2.2, ite_eq_left (hsel _ h.2.2 (Or.inr (Or.inr rfl))), selIdx_three B h,
      List.idxOf_cons_ne _ (by simp [Fin.ext_iff]; omega), List.idxOf_cons_ne _ (by simp [Fin.ext_iff]; omega),
      List.idxOf_cons_eq _ rfl]

end VerShared

namespace VerificationData
open VerShared (LettersAt chainComp_zero_mul_left chainComp_zero_mul_right cycPerm cycPerm_val hlet_cycAt
  length_word_node lettersAt_splitL lettersAt_splitR lettersAt_three letters_inv_of_moved not_lettersAt_split selFin
  selRoute selRoute_three splitKey splitKey_zero_mul srcWord_replicate)

open VerShared (opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Three increasing positions below `n` form a canonical selection. -/
theorem canon_sel3_three {n p₁ p₂ p₃ : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n) : (Sel3.mk 3 p₁ p₂ p₃).Canon n :=
  Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))

/-- **A three-cycle state is the lift of the routing of its moved letters after the three-cycle state of three wires**
(Section 15): for the three-cycle of the positions `p₁ < p₂ < p₃` of letters of one piece, every state reading
as its graded place permutation is `z ∘ y` with `z` the lift of the routing of the three positions and `y` the
three-cycle state of three wires of the same orientation. -/
theorem testState_lift (t : ITree V.pieces) {p₁ p₂ p₃ o : ℕ} (h : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < t.word.length)
    {a : Fin V.pieces} (ha : LettersAt t.word [p₁, p₂, p₃] a) (S : V.NMor [] t.word)
    (hS : S.ω = opCoords t.word (V.permOp t.word (cycAt t.word.length p₁ p₂ p₃ o h))) :
    HEq S.1 (ocomp laws (V.liftTree t [] (selOf [p₁, p₂, p₃] t.word.length false))
      (V.cycY (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o)) := by
  obtain ⟨y, g', hy, hrel, hS'⟩ := cycleState_lift t (cycAt t.word.length p₁ p₂ p₃ o h) (isThreeCycle_cycAt h)
    (hlet_cycAt h ha) S hS
  have hW : V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false) = List.replicate 3 a :=
    srcWord_replicate t (Sel3.mk 3 p₁ p₂ p₃) (canon_sel3_three h) a ha 0 false (fun _ => rfl)
  generalize hs₀ : movedSel (cycAt t.word.length p₁ p₂ p₃ o h) = s₀ at y g' hy hrel hS'
  rw [movedSel_cycAt h] at hs₀
  subst hs₀
  have hlt : V.LiveWord t.word :=
    liveWord_of_permState (letters_inv_of_moved t.word _ (hlet_cycAt h ha)) hS
  have hla : V.Live a := by
    have e := lettersAt_three ha p₁ (Or.inl rfl)
    rw [List.getElem?_eq_getElem (by omega)] at e
    exact Option.some.inj e ▸ hlt _ (List.getElem_mem _)
  obtain ⟨y₀, hy₀1, hy₀ω⟩ := cycY_spec (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o ⟨a, hW⟩
    (by rw [hW]; exact fun p hp => (List.eq_of_mem_replicate hp).symm ▸ hla)
  have hlen : (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)).length = 3 := by rw [hW]; simp
  have hr := selRoute_three t.word h
  have hg' : g' = cycPerm (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)) o := by
    refine Equiv.ext fun q => Fin.ext ?_
    rw [cycPerm_val _ hlen, cyc3_val]
    simp only
    have hq3 : q.val < 3 := hlen ▸ q.isLt
    have key : ∀ (p : ℕ) (hp : p < t.word.length), p = p₁ ∨ p = p₂ ∨ p = p₃ → q.val = selRoute t.word
        (selFin t.word (selOf [p₁, p₂, p₃] t.word.length false)) p →
        cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩ ≠ ⟨p, hp⟩ →
        (g' q).val = selRoute t.word (selFin t.word (selOf [p₁, p₂, p₃] t.word.length false))
          (cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩).val := by
      intro p hp hp' hq hne
      have hlt : selRoute t.word (selFin t.word (selOf [p₁, p₂, p₃] t.word.length false))
          (cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩).val <
            (V.srcWord t [] (selOf [p₁, p₂, p₃] t.word.length false)).length := by
        rw [hlen]
        have hv := cycAt_val (o := o) h ⟨p, hp⟩
        have him : (cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩).val = p₁ ∨
            (cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩).val = p₂ ∨
            (cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩).val = p₃ := by
          rw [hv]
          simp only
          split_ifs <;> omega
        rcases him with e | e | e <;> rw [e] <;> omega
      exact congrArg Fin.val (hrel ⟨p, hp⟩ q ⟨_, hlt⟩ hne hq rfl)
    have hne : ∀ (p : ℕ) (hp : p < t.word.length), p = p₁ ∨ p = p₂ ∨ p = p₃ →
        cycAt t.word.length p₁ p₂ p₃ o h ⟨p, hp⟩ ≠ ⟨p, hp⟩ := by
      intro p hp hp' heq
      have hv := cycAt_val (o := o) h ⟨p, hp⟩
      rw [heq] at hv
      simp only at hv
      rcases hp' with rfl | rfl | rfl <;> split_ifs at hv <;> omega
    rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 by omega) with h0 | h1 | h2
    · rw [key p₁ (by omega) (Or.inl rfl) (by rw [h0, hr.1]) (hne _ _ (Or.inl rfl)), cycAt_val]
      simp only [ite_true, h0]
      split_ifs <;> simp_all
    · rw [key p₂ (by omega) (Or.inr (Or.inl rfl)) (by rw [h1, hr.2.1]) (hne _ _ (Or.inr (Or.inl rfl))), cycAt_val]
      simp only [show p₂ ≠ p₁ by omega, ite_false, ite_true, h1]
      split_ifs <;> simp_all
    · rw [key p₃ h.2.2 (Or.inr (Or.inr rfl)) (by rw [h2, hr.2.2]) (hne _ _ (Or.inr (Or.inr rfl))), cycAt_val]
      simp only [show p₃ ≠ p₁ by omega, show p₃ ≠ p₂ by omega, ite_false, ite_true, h2]
      split_ifs <;> simp_all
  have hyy : y = y₀ := NMor.ω_injective (by rw [hy, hy₀ω, hg'])
  rw [← hy₀1, ← hyy]
  exact hS'

/-- A sum over `0, …, A B - 1` of `f (i / B) (i % B)` is the double sum over `A` and `B`. -/
theorem sum_range_mul_divmod {M : Type} [AddCommMonoid M] (A B : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (A * B), f (i / B) (i % B) = ∑ x ∈ Finset.range A, ∑ y ∈ Finset.range B, f x y := by
  rw [Finset.sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) y.isLt
  have hv : (finProdFinEquiv (x, y)).val = y.val + B * x.val := finProdFinEquiv_apply_val (x, y)
  rw [hv, show y.val + B * x.val = y.val + x.val * B by ring, Nat.add_mul_div_right _ _ hB,
    Nat.div_eq_of_lt y.isLt, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]

/-- **The key of a three-cycle test splits at a join** (Section 15): on chain composites, the key
of `node l r` is `∑_{t, m} (tlCode l) ⋆ (rmCode r)` over the diagonal cuts `t` of the `R` line and the window codes `m`
below any bound of the window sizes, numbered `i = t · Wn + m`; the left key carries the three-cycle state with the
positions of the left half, the right key routes the positions of the right half with no leaving wires. -/
theorem testCode_split (l r : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces) (Wn : ℕ)
    (hWn : ∀ k ≤ 3, V.winSize k a ≤ Wn) (hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (V.testCode (.node l r) p₁ p₂ p₃ o a) * R.chainComp X₁ X₂ =
      ∑ i ∈ Finset.range (Fintype.card R.Reg * Wn), R.chainComp
        (V.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o a (i % Wn) * X₁)
        (V.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 a (i % Wn)
          (i / Wn * Fintype.card R.Reg + i / Wn) * X₂) := by
  set S := Sel3.mk 3 p₁ p₂ p₃ with hSdef
  have hS : S.Canon (ITree.node l r).word.length := canon_sel3_three hp
  have hS' : S.Canon (l.word.length + r.word.length) := length_word_node l r ▸ hS
  have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
  have hk3' : S.k = 3 := rfl
  have hc_l := Sel3.canon_splitL (nl := l.word.length) hS
  have hcR := Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS'
  rw [sum_range_mul_divmod (Fintype.card R.Reg) Wn (fun x y => R.chainComp (V.tlCode l (S.splitL l.word.length) o a y * X₁)
    (V.rmCode r 0 false (S.splitR l.word.length) 0 a y (x * Fintype.card R.Reg + x) * X₂))]
  by_cases ha : LettersAt (ITree.node l r).word S.ps a
  · set nl := l.word.length with hnl
    set s := selOf [p₁, p₂, p₃] (ITree.node l r).word.length false with hs
    have hW : V.srcWord (.node l r) [] s = List.replicate 3 a :=
      srcWord_replicate (.node l r) S hS a ha 0 false (fun _ => rfl)
    -- the key is the action of the state carried by the lift of the three-cycle state: on a word of live pieces the
    -- state of the three-cycle, on a word with a dead piece the zero state
    obtain ⟨S₀, hkey, hlift⟩ : ∃ S₀ : V.NMor [] (ITree.node l r).word,
        V.testCode (.node l r) p₁ p₂ p₃ o a = V.stateMat (ITree.node l r).word S₀ ∧
        HEq S₀.1 (ocomp laws (V.liftTree (.node l r) [] s) (V.cycY (V.srcWord (.node l r) [] s) o)) := by
      by_cases hlive : V.LiveWord (ITree.node l r).word
      · have hst := exists_testState (V := V) (ITree.node l r).word (o := o) hp ha hlive
        refine ⟨Classical.choose hst, ?_, testState_lift (.node l r) hp ha (Classical.choose hst)
          (Classical.choose_spec hst)⟩
        unfold testCode
        rw [dite_eq_left ⟨hp, ha⟩, dite_eq_left hst]
      · have hnone : ¬ ∃ S' : V.NMor [] (ITree.node l r).word, S'.ω = opCoords (ITree.node l r).word
            (V.permOp (ITree.node l r).word (cycAt (ITree.node l r).word.length p₁ p₂ p₃ o hp)) := by
          rintro ⟨S', hS'⟩
          exact hlive (liveWord_of_permState (letters_inv_of_moved _ _ (hlet_cycAt hp ha)) hS')
        have hdead : ¬ V.LiveWord ((ITree.node l r).word ++ []) := by rwa [List.append_nil]
        have hn := V.liftTree_neutral (.node l r) [] s
        have hb := V.obimod_neutral hn
        have hy := cycY_mem (V := V) (V.srcWord (.node l r) [] s) o
        have h0 : ocomp laws (V.liftTree (.node l r) [] s) (V.cycY (V.srcWord (.node l r) [] s) o) = 0 := by
          calc ocomp laws (V.liftTree (.node l r) [] s) (V.cycY (V.srcWord (.node l r) [] s) o)
              = ocomp laws (V.liftTree (.node l r) [] s) (ocut R V.comp (V.cycY (V.srcWord (.node l r) [] s) o)) :=
                congrArg (ocomp laws (V.liftTree (.node l r) [] s)) (V.actual_cut _ _ _ hy).symm
            _ = ocut R V.comp (ocomp laws (V.liftTree (.node l r) [] s) (V.cycY (V.srcWord (.node l r) [] s) o)) :=
                ocomp_ocut_right laws V.comp_central _ _ hb.1 hb.2.1
            _ = ocomp laws (ocut R V.comp (projWord laws V.proj ((ITree.node l r).word ++ [])))
                  (ocomp laws (V.liftTree (.node l r) [] s) (V.cycY (V.srcWord (.node l r) [] s) o)) := by
                rw [← ocut_ocomp, ocomp_assoc laws, V.projWord_ocomp_neutral hn]
            _ = 0 := by rw [V.toComp.ocut_projWord_eq_zero_of_not hdead, ocomp_zero_left]
        refine ⟨⟨0, Submodule.zero_mem _⟩, ?_, ?_⟩
        · unfold testCode
          rw [dite_eq_left ⟨hp, ha⟩, dite_eq_right hnone]
          show 0 = atUnit (R.regAlgebra laws) (act laws V.pass _ 0)
          rw [act_zero]
          ext p q
          simp only [atUnit, Matrix.zero_apply, Matrix.of_apply, mul_zero, Finset.sum_const_zero]
        · rw [h0]
          exact heq_zero rfl (congrArg (R.jflat V.base) (List.append_nil _).symm)
    rw [hkey]
    refine (testKey_split l r s _ (obimod_cycY _ o ⟨a, hW⟩) S₀ hlift X₁ X₂).trans ?_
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
    rw [dite_eq_left hxc, sum_win_range hX (hWn _ (by omega))]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs with hm'
    · have hk3 : 3 - (S.splitL nl).k = (S.splitR nl).k + 0 := by omega
      have hTL : V.tlLiftKey l (V.srcWord r [] (cutSelR nl s)) (cutSelL nl s)
          (V.cycY (V.srcWord (.node l r) [] s) o)
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩)) =
          V.tlCode l (S.splitL nl) o a m' := by
        unfold tlCode
        rw [dite_eq_left ⟨hc_l, hlL, by rw [hk3]; exact hm'⟩]
        have hW' : V.srcWord r [] (cutSelR nl s) = List.replicate (3 - (S.splitL nl).k) a := by
          rw [hX, hk3]
        refine tlLiftKey_congr l hW' hsL ?_ ?_
        · exact cycY_heq (by rw [← hW', ← hsL]; rfl) o
        · exact (castWin_symm_heq _ _).trans (winEquiv_symm_heq hk3.symm a _ _)
      have hx0 : x * Fintype.card R.Reg + x < V.winSize 0 a := by
        simp only [winSize, pow_zero, mul_one]
        nlinarith
      have hmo : (V.winEquiv 0 a).symm ⟨x * Fintype.card R.Reg + x, hx0⟩ =
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, V.wireNil) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [winEquiv_zero_val]
        simp
      have hRM : V.liftKey 1 r [] (cutSelR nl s)
          ((V.castWin hX).symm ((V.winEquiv ((S.splitR nl).k + 0) a).symm ⟨m', hm'⟩))
          ((Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, (Fintype.equivFin R.Reg).symm ⟨x, hxc⟩, V.wireNil) =
          V.rmCode r 0 false (S.splitR nl) 0 a m' (x * Fintype.card R.Reg + x) := by
        unfold rmCode
        rw [dite_eq_left ⟨hcR, hlR, by omega, fun _ => rfl, hm', hx0⟩, lineG_zero]
        refine liftKey_congr 1 r rfl hsR ((castWin_symm_heq _ _).trans (castWin_symm_heq _ _).symm) ?_
        rw [hmo]
      rw [hTL, hRM]
    · rw [tlCode_of_not (fun h => hm' (by
        have h3 := h.2.2
        rwa [show 3 - (S.splitL nl).k = (S.splitR nl).k + 0 by omega] at h3)), chainComp_zero_mul_left]
  · have h0 : V.testCode (.node l r) p₁ p₂ p₃ o a = 0 := by
      unfold testCode
      rw [dite_eq_right_iff]
      exact fun h => absurd h.2 ha
    rw [h0, splitKey_zero_mul]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m' _ => ?_).symm
    rcases not_lettersAt_split hS' ha with hl' | hl'
    · rw [tlCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_left]
    · rw [rmCode_of_not (fun h => hl' h.2.1), chainComp_zero_mul_right]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
