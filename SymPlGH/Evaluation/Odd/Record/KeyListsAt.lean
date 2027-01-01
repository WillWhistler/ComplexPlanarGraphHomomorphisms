module

public import SymPlGH.Evaluation.Odd.Record.KeySplitsAt
public import SymPlGH.Evaluation.Odd.Record.KeyLists

/-!
# The keys of a node of a tree of intervals at a member, in code order, and the schemes of a join

Lemmas 15.17 and 15.24 (at a join, tensor the two child matrices and contract the common indices; there are
polynomially many keys).

The codes of the keys of a node with `n` positions at the member `i` of a family are numbered in five blocks, each the
lexicographic enumeration of a box of digit lists: the Gram key; the `R`-line matrix units; the three-cycle tests
`(p₁, p₂, p₃, o, a)`; the carried three-cycle states `(p₁, p₂, p₃, k, o, a, m)`; the routings
`(p₁, p₂, p₃, g, b, k, w, a, mi, mo)`, the positions with radix `n + 1`, the window codes with the radix
`PhaseAction.winBound` of the action and the other digits with fixed radices (`PhaseWire.keysAt`). The schemes of a
join `node l r` list, for each code of the node, the terms of its split into codes of the children
(`PhaseAction.schOf`); they depend only on the lengths of the two halves and on the window bound.
`PhaseWire.keysAt_schemeSplits`: **along the left word of a join reaching `j` from `i`, the schemes split the keys of
the join at `i` into the keys of its left child at `i` and of its right child at `j`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The radices, the numbers and the schemes of the codes -/

namespace PhaseAction

open VerificationData (Sel3 selD lineR rangeTerms idxLine)

variable {V : VerShared R laws} (A : PhaseAction V)

/-- The radices of the carried three-cycle states: `p₁, p₂, p₃, k, o, a, m`. -/
abbrev tlR (n : ℕ) : List ℕ := [n + 1, n + 1, n + 1, 4, 2, V.pieces, A.winBound]

/-- The radices of the routings: `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
abbrev rmR (n : ℕ) : List ℕ :=
  [n + 1, n + 1, n + 1, 1 + Fintype.card R.Reg * Fintype.card R.Reg, 2, 4, 4, V.pieces, A.winBound, A.winBound]

/-- The number of a carried three-cycle state at a node of `n` positions. -/
def idxTL (n : ℕ) (S : Sel3) (o a m : ℕ) : ℕ :=
  1 + (lineR R).prod + (V.testR n).prod + boxIdx (A.tlR n) [S.p₁, S.p₂, S.p₃, S.k, o, a, m]

/-- The number of a routing at a node of `n` positions. -/
def idxRM (n g b : ℕ) (S : Sel3) (w a mi mo : ℕ) : ℕ :=
  1 + (lineR R).prod + (V.testR n).prod + (A.tlR n).prod +
    boxIdx (A.rmR n) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a, mi, mo]

/-- The scheme of a three-cycle test `p₁, p₂, p₃, o, a` at a join of halves of `nl` and `nr` positions: over the cuts
`t` and the window codes `m`, numbered `t Wn + m`. -/
def testTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < nl + nr then
    rangeTerms R (Fintype.card R.Reg * A.winBound)
      (fun i => A.idxTL nl ((Sel3.mk 3 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0)).splitL nl) (xs.getD 3 0)
        (xs.getD 4 0) (i % A.winBound))
      (fun i s s' => A.idxRM nr (1 + s * Fintype.card R.Reg + s') 0
        ((Sel3.mk 3 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0)).splitR nl) 0 (xs.getD 4 0) (i % A.winBound)
        (i / A.winBound * Fintype.card R.Reg + i / A.winBound))
  else []

/-- The scheme of a carried three-cycle state `p₁, p₂, p₃, k, o, a, m`. -/
def tlTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if (selD xs 3).Canon (nl + nr) then
    rangeTerms R A.winBound (fun m' => A.idxTL nl ((selD xs 3).splitL nl) (xs.getD 4 0) (xs.getD 5 0) m')
      (fun m' s s' => A.idxRM nr (1 + s * Fintype.card R.Reg + s') 1 ((selD xs 3).splitR nl) (3 - (selD xs 3).k)
        (xs.getD 5 0) m' (xs.getD 6 0))
  else []

/-- The scheme of a routing `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
def rmTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if (selD xs 5).Canon (nl + nr) ∧ (selD xs 5).k + xs.getD 6 0 ≤ 3 ∧ (xs.getD 4 0 = 0 → xs.getD 6 0 = 0) then
    rangeTerms R A.winBound
      (fun m' => A.idxRM nl (xs.getD 3 0) 1 ((selD xs 5).splitL nl) (((selD xs 5).splitR nl).k + xs.getD 6 0)
        (xs.getD 7 0) (xs.getD 8 0) m')
      (fun m' s s' => A.idxRM nr (1 + s * Fintype.card R.Reg + s') (xs.getD 4 0) ((selD xs 5).splitR nl)
        (xs.getD 6 0) (xs.getD 7 0) m' (xs.getD 9 0))
  else []

/-- **The schemes of a join** of halves of `nl` and `nr` positions, in the code order of the keys of the node. -/
def schOf (nl nr : ℕ) : List (List Term) :=
  [VerificationData.gramTerms R] ++ boxList (lineR R) (VerificationData.lineTermsD R) ++
    boxList (V.testR (nl + nr)) (A.testTermsD nl nr) ++
    boxList (A.tlR (nl + nr)) (A.tlTermsD nl nr) ++ boxList (A.rmR (nl + nr)) (A.rmTermsD nl nr)

/-- The window bound is positive when some index lies below a multiple of it. -/
theorem winBound_pos_of_lt {i M : ℕ} (h : i < M * A.winBound) : 0 < A.winBound :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

end PhaseAction

/-! ## The keys of a node at a member -/

namespace PhaseWire

open VerificationData (Sel3 selD lineR lineIns idxLine canon_inBox linePair_zero_key gramTerms lineTermsD
  canon_sel3_three rel_getD_blocks)
open VerShared (idxTest splitKey splitKey_one splitKey_lineInsert schemeClause_of_rangeSplit length_word_node)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)

/-- The three-cycle test of a digit list `p₁, p₂, p₃, o, a` at the member `i`. -/
def testKeyDAt (i : F.ι) (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 4 0 < V.pieces then
    testCodeAt F i t (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) ⟨xs.getD 4 0, h⟩
  else 0

/-- The carried three-cycle state of a digit list `p₁, p₂, p₃, k, o, a, m` at the member `i`. -/
def tlKeyDAt (i : F.ι) (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 5 0 < V.pieces then Wa.tlCodeAt F i t (selD xs 3) (xs.getD 4 0) ⟨xs.getD 5 0, h⟩ (xs.getD 6 0)
  else 0

/-- The routing of a digit list `p₁, p₂, p₃, g, b, k, w, a, mi, mo` at the member `i`. -/
def rmKeyDAt (i : F.ι) (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 7 0 < V.pieces then
    Wa.rmCodeAt F i t (xs.getD 3 0) (xs.getD 4 0 == 1) (selD xs 5) (xs.getD 6 0) ⟨xs.getD 7 0, h⟩ (xs.getD 8 0)
      (xs.getD 9 0)
  else 0

/-- **The keys of a node at the member `i` in code order** (Section 15): the Gram key, the `R`-line
matrix units, the three-cycle tests, the carried three-cycle states, the routings, read on the lifts at `i`. -/
def keysAt (i : F.ι) (t : ITree V.pieces) :
    List (Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base))
      (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K) :=
  [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
    boxList (V.testR t.word.length) (testKeyDAt F i t) ++ boxList (A.tlR t.word.length) (Wa.tlKeyDAt F i t) ++
    boxList (A.rmR t.word.length) (Wa.rmKeyDAt F i t)

variable {Wa F}

/-- The key list of a tree at a member has one Gram key followed by the line, test, tail and removal keys, as many as
the products of their boxes. -/
theorem length_keysAt (i : F.ι) (t : ITree V.pieces) :
    (Wa.keysAt F i t).length = 1 + (lineR R).prod + (V.testR t.word.length).prod + (A.tlR t.word.length).prod +
      (A.rmR t.word.length).prod := by
  simp only [keysAt, List.length_append, List.length_singleton, length_boxList]

/-- The first key at a member is the identity. -/
theorem keysAt_getD_gram (i : F.ι) (t : ITree V.pieces) : (Wa.keysAt F i t).getD 0 0 = 1 := rfl

/-- The key at the index of a line pair is the inserted line unit. -/
theorem keysAt_getD_line (i : F.ι) (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    (Wa.keysAt F i t).getD (idxLine R s s') 0 = R.lineInsert (lineUnit R s s') := by
  have hin : InBox (lineR R) [s.val, s'.val] := ⟨s.isLt, s'.isLt, trivial⟩
  unfold keysAt idxLine
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.2
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [lineIns, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left ⟨s.isLt, s'.isLt⟩]

/-- The key at the index of a test is its test code. -/
theorem keysAt_getD_test (i : F.ι) (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces)
    (hin : InBox (V.testR t.word.length) [p₁, p₂, p₃, o, a.val]) :
    (Wa.keysAt F i t).getD (V.idxTest t.word.length p₁ p₂ p₃ o a) 0 = testCodeAt F i t p₁ p₂ p₃ o a := by
  unfold keysAt idxTest
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [testKeyDAt, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]

/-- The key at the index of a tail is its tail code at the member. -/
theorem keysAt_getD_tl (i : F.ι) (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (A.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) :
    (Wa.keysAt F i t).getD (A.idxTL t.word.length S o a m) 0 = Wa.tlCodeAt F i t S o a m := by
  unfold keysAt PhaseAction.idxTL
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [tlKeyDAt, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-- The key at the index of a removal is its removal code at the member. -/
theorem keysAt_getD_rm (i : F.ι) (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ)
    (hin : InBox (A.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    (Wa.keysAt F i t).getD (A.idxRM t.word.length g b S w a mi mo) 0 = Wa.rmCodeAt F i t g (b == 1) S w a mi mo := by
  unfold keysAt PhaseAction.idxRM
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).1,
    getD_boxList_boxIdx _ _ _ _ hin]
  simp only [rmKeyDAt, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-! ## The schemes split the keys -/

/-- The clause of `SchemeSplits` at one key, with the schemes and the keys `ops₁`, `ops₂` of the children of
`node l r`. -/
def KeyClauseAt (l r : ITree V.pieces)
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base))
      (R.Reg × WordIdx R.letterDim (l.word.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base))
      (R.Reg × WordIdx R.letterDim (r.word.map V.base)) L.K))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ)
    (K : Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base))
      (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) L.K) (terms : List Term) : Prop :=
  linePair R (VerShared.chainOn l.word r.word X₁' X₂') K (VerShared.chainOn l.word r.word X₁ X₂) t t' =
    (terms.map fun e : Term => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
      linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum

/-- The key clause at the zero key holds with the empty scheme. -/
theorem keyClauseAt_zero (l r : ITree V.pieces)
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base))
      (R.Reg × WordIdx R.letterDim (l.word.map V.base)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base))
      (R.Reg × WordIdx R.letterDim (r.word.map V.base)) L.K))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    KeyClauseAt l r ops₁ ops₂ X₁ X₁' X₂ X₂' t t' 0 [] := by
  simp only [KeyClauseAt, linePair_zero_key, List.map_nil, List.sum_nil]

section Clauses

variable (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι} (l r : ITree V.pieces)
  (htr : F.trm i l.word = some j)
  (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
  (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
  (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ)

include hX₁ hX₂ in
/-- The key clause at the identity key holds with the Gram terms. -/
theorem keyClauseAt_gram : KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t' 1 (gramTerms R) :=
  schemeClause_of_rangeSplit l.word r.word 1 1 (fun _ => 1) (fun _ => 1)
    (fun X₁ X₂ _ _ => by
      refine Eq.trans (b := R.chainComp X₁ X₂) ?_ ?_
      · rw [splitKey_one]
        exact Matrix.one_mul _
      · rw [Finset.sum_range_one]
        exact congrArg₂ R.chainComp (Matrix.one_mul X₁).symm (Matrix.one_mul X₂).symm)
    (Wa.keysAt F i l) (Wa.keysAt F j r) (fun _ => 0) (fun _ s s' => idxLine R s s')
    (fun _ _ => keysAt_getD_gram i l)
    (fun _ _ s s' => by rw [keysAt_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

include hX₁ hX₂ in
/-- The key clause at a line key holds with its line terms. -/
theorem keyClauseAt_line (xs : List ℕ) (hxs : InBox (lineR R) xs) :
    KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t' (lineIns R (xs.getD 0 0) (xs.getD 1 0))
      (lineTermsD R xs) := by
  match xs, hxs with
  | [s, s'], ⟨hs, hs', _⟩ =>
    have hK : lineIns R (W := WordIdx R.letterDim ((l.word ++ r.word).map V.base)) s s' =
        R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) := by
      unfold lineIns
      rw [dite_eq_left ⟨hs, hs'⟩]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hK]
    exact schemeClause_of_rangeSplit l.word r.word _ 1 (fun _ => R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩))
      (fun _ => 1)
      (fun X₁ X₂ _ _ => by
        refine Eq.trans (b := R.chainComp (R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) * X₁) X₂) ?_ ?_
        · rw [splitKey_lineInsert]
          exact RecordDatum.lineInsert_mul_chainComp _ _ _
        · rw [Finset.sum_range_one]
          exact congrArg (R.chainComp _) (Matrix.one_mul X₂).symm)
      (Wa.keysAt F i l) (Wa.keysAt F j r) (fun _ => idxLine R s s') (fun _ t t' => idxLine R t t')
      (fun _ _ => keysAt_getD_line i l ⟨s, hs⟩ ⟨s', hs'⟩)
      (fun _ _ u u' => by rw [keysAt_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

include hA hF hW hC htr hX₁ hX₂ in
/-- The key clause at a test key of a node holds with its test terms. -/
theorem keyClauseAt_test (xs : List ℕ) (hxs : InBox (V.testR (l.word.length + r.word.length)) xs) :
    KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t' (testKeyDAt F i (.node l r) xs)
      (A.testTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
    simp only [testKeyDAt, PhaseAction.testTermsD, List.getD_cons_zero, List.getD_cons_succ]
    rw [dite_eq_left ha]
    by_cases hv : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < l.word.length + r.word.length
    · rw [ite_eq_left hv]
      have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hS := canon_sel3_three hp
      have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (l.word.length + r.word.length) := canon_sel3_three hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS')
      exact schemeClause_of_rangeSplit l.word r.word _ (Fintype.card R.Reg * A.winBound)
        (fun i' => Wa.tlCodeAt F i l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i' % A.winBound))
        (fun i' => Wa.rmCodeAt F j r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩
          (i' % A.winBound) (i' / A.winBound * Fintype.card R.Reg + i' / A.winBound))
        (fun X₁ X₂ _ _ => testCodeAt_split hA hF hW hC l r htr p₁ p₂ p₃ o ⟨a, ha⟩ A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hp X₁ X₂)
        (Wa.keysAt F i l) (Wa.keysAt F j r) _ _
        (fun i' hi => keysAt_getD_tl i l _ o ⟨a, ha⟩ _ (by
          exact ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i' (A.winBound_pos_of_lt hi), trivial⟩))
        (fun i' hi u u' => by
          have hWb := A.winBound_pos_of_lt hi
          have hq : i' / A.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hWb).mpr hi
          have h0 := A.winSize_le_winBound ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i' / A.winBound * Fintype.card R.Reg + i' / A.winBound < A.winSize 0 ⟨a, ha⟩ := by
            simp only [PhaseAction.winSize, pow_zero, mul_one]
            nlinarith
          rw [keysAt_getD_rm j r _ 0 _ 0 ⟨a, ha⟩ _ _ (by
            have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
              have := u.isLt
              have := u'.isLt
              nlinarith
            exact ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i' hWb,
              lt_of_lt_of_le hc h0, trivial⟩)]
          exact (lineInsert_rmCodeAt j r u u' false _ 0 ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : testCodeAt F i (.node l r) p₁ p₂ p₃ o ⟨a, ha⟩ = 0 := by
        unfold testCodeAt
        rw [ite_eq_right_iff]
        exact fun h => absurd (by rw [length_word_node] at h; exact h.1) hv
      rw [h0]
      exact keyClauseAt_zero l r _ _ X₁ X₁' X₂ X₂' t t'

include hA hF hW hC htr hX₁ hX₂ in
/-- The key clause at a tail key of a node holds with its tail terms. -/
theorem keyClauseAt_tl (xs : List ℕ) (hxs : InBox (A.tlR (l.word.length + r.word.length)) xs) :
    KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t' (Wa.tlKeyDAt F i (.node l r) xs)
      (A.tlTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, k, o, a, m] 3 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [tlKeyDAt, PhaseAction.tlTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
      have hk3 := Sel3.canon_k_le hv
      exact schemeClause_of_rangeSplit l.word r.word _ A.winBound
        (fun m' => Wa.tlCodeAt F i l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
        (fun m' => Wa.rmCodeAt F j r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) (3 - k) ⟨a, ha⟩ m' m)
        (fun X₁ X₂ _ _ => tlCodeAt_split hA hF hW hC l r htr _ o ⟨a, ha⟩ m A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
        (Wa.keysAt F i l) (Wa.keysAt F j r) _ _
        (fun m' hm' => keysAt_getD_tl i l _ o ⟨a, ha⟩ _
          ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysAt_getD_rm j r _ 1 _ (3 - k) ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, hm', hm, trivial⟩]
          exact (lineInsert_rmCodeAt j r u u' true _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv, tlCodeAt_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
      exact keyClauseAt_zero l r _ _ X₁ X₁' X₂ X₂' t t'

include hA hF hW hC htr hX₁ hX₂ in
/-- The key clause at a removal key of a node holds with its removal terms. -/
theorem keyClauseAt_rm (xs : List ℕ) (hxs : InBox (A.rmR (l.word.length + r.word.length)) xs) :
    KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t' (Wa.rmKeyDAt F i (.node l r) xs)
      (A.rmTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, g, b, k, w, a, mi, mo] 5 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [rmKeyDAt, PhaseAction.rmTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length) ∧ k + w ≤ 3 ∧ (b = 0 → w = 0)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv.1
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv.1)
      have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
      have hk' : (Sel3.mk k p₁ p₂ p₃).k = k := rfl
      exact schemeClause_of_rangeSplit l.word r.word _ A.winBound
        (fun m' => Wa.rmCodeAt F i l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
          (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
        (fun m' => Wa.rmCodeAt F j r 0 (b == 1) ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
        (fun X₁ X₂ _ _ => rmCodeAt_split hA hF hW hC l r htr g (b == 1) _ w ⟨a, ha⟩ mi mo A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
        (Wa.keysAt F i l) (Wa.keysAt F j r) _ _
        (fun m' hm' => keysAt_getD_rm i l g 1 _ _ ⟨a, ha⟩ _ _
          ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysAt_getD_rm j r _ b _ w ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩]
          exact (lineInsert_rmCodeAt j r u u' (b == 1) _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : Wa.rmCodeAt F i (.node l r) g (b == 1) ⟨k, p₁, p₂, p₃⟩ w ⟨a, ha⟩ mi mo = 0 := by
        refine rmCodeAt_of_not fun h => hv ⟨by rw [length_word_node] at h; exact h.1, h.2.2.1, fun hb0 => ?_⟩
        exact h.2.2.2.1 (by rw [hb0]; rfl)
      rw [h0]
      exact keyClauseAt_zero l r _ _ X₁ X₁' X₂ X₂' t t'

end Clauses

/-- **The schemes split the keys of every join at the members of a family** (Section 15):
at `node l r` with the left word `l` reaching `j` from `i`, the schemes `schOf` of the lengths of the two halves split
the keys of the join at `i` into the keys of its left child at `i` and of its right child at `j`. -/
theorem keysAt_schemeSplits (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) :
    V.SchemeSplits l.word r.word (Wa.keysAt F i (.node l r)) (Wa.keysAt F i l) (Wa.keysAt F j r)
      (A.schOf l.word.length r.word.length) := by
  refine ⟨?_, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  · have hlen : (Wa.keysAt F i (.node l r)).length = (A.schOf l.word.length r.word.length).length := by
      rw [length_keysAt, length_word_node]
      simp only [PhaseAction.schOf, List.length_append, List.length_singleton, length_boxList]
    exact hlen.symm
  · have hk : Wa.keysAt F i (.node l r) = [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
        boxList (V.testR (l.word.length + r.word.length)) (testKeyDAt F i (.node l r)) ++
        boxList (A.tlR (l.word.length + r.word.length)) (Wa.tlKeyDAt F i (.node l r)) ++
        boxList (A.rmR (l.word.length + r.word.length)) (Wa.rmKeyDAt F i (.node l r)) := by
      unfold keysAt
      rw [length_word_node]
    rw [hk]
    exact rel_getD_blocks (KeyClauseAt l r (Wa.keysAt F i l) (Wa.keysAt F j r) X₁ X₁' X₂ X₂' t t') _ _ _ _ 1
      (gramTerms R) _ _ _ _ _ _ _ _
      (keyClauseAt_gram l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClauseAt_line l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClauseAt_test hA hF hW hC l r htr X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClauseAt_tl hA hF hW hC l r htr X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClauseAt_rm hA hF hW hC l r htr X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClauseAt_zero l r _ _ X₁ X₁' X₂ X₂' t t') o

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
