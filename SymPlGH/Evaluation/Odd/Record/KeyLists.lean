module

public import SymPlGH.Evaluation.Odd.Record.KeySplits

/-!
# The keys of a node of a tree of intervals in code order, and the schemes of a join

Lemma 15.24 (at a join, tensor the two child matrices and contract the common indices; there are polynomially many
keys).

The codes of the keys of a node with `n` positions are numbered in five blocks, each the lexicographic enumeration of a
box of digit lists (`boxList`): the Gram key; the `R`-line matrix units; the three-cycle tests `(p₁, p₂, p₃, o, a)`; the
carried three-cycle states `(p₁, p₂, p₃, k, o, a, m)`; the routings `(p₁, p₂, p₃, g, b, k, w, a, mi, mo)`, the
positions with radix `n + 1` and the other digits with fixed radices (`keysOf`). The schemes of a join `node l r`
list, for each code of the node, the terms of its split into codes of the children (`schOf`), and depend only on the
lengths of the two halves. `keysOf_schemeSplits`: **the schemes split the keys of every join**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

/-! ## Boxes of digits -/

/-- **The lexicographic enumeration of a box of digit lists** with the radices `Rs`, mapped by `F`. -/
def boxList {α : Type} : List ℕ → (List ℕ → α) → List α
  | [], F => [F []]
  | r :: Rs, F => (List.range r).flatMap fun x => boxList Rs fun xs => F (x :: xs)

/-- The digit lists of a box. -/
def InBox : List ℕ → List ℕ → Prop
  | [], [] => True
  | r :: Rs, x :: xs => x < r ∧ InBox Rs xs
  | _, _ => False

/-- **The number of a digit list** in a box. -/
def boxIdx : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _ :: Rs, xs => xs.headD 0 * Rs.prod + boxIdx Rs xs.tail

/-- **The digit list of a number** in a box. -/
def boxDigits : List ℕ → ℕ → List ℕ
  | [], _ => []
  | _ :: Rs, o => (o / Rs.prod) :: boxDigits Rs (o % Rs.prod)

/-- Flat-mapping `0, …, r - 1` by lists of constant length `P` gives a list of length `r P`. -/
theorem length_flatMap_range_const {α : Type} (P : ℕ) (f : ℕ → List α) (hf : ∀ x, (f x).length = P) :
    ∀ r : ℕ, ((List.range r).flatMap f).length = r * P
  | 0 => by simp
  | r + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range_const P f hf r]
    simp [hf, Nat.succ_mul]

/-- Entry `x P + j` of the flat map of `0, …, r - 1` by lists of length `P` is entry `j` of the list at `x`. -/
theorem getD_flatMap_range {α : Type} (d : α) (P : ℕ) (f : ℕ → List α) (hf : ∀ x, (f x).length = P) :
    ∀ (r x j : ℕ), x < r → j < P → ((List.range r).flatMap f).getD (x * P + j) d = (f x).getD j d
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | r + 1, x, j, hx, hj => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hxr : x < r
    · rw [List.getD_append _ _ _ _ (by rw [length_flatMap_range_const P f hf]; nlinarith)]
      exact getD_flatMap_range d P f hf r x j hxr hj
    · have hx' : x = r := by omega
      subst hx'
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_range_const P f hf]; omega),
        length_flatMap_range_const P f hf, Nat.add_sub_cancel_left]
      simp

/-- The list over a box of ranges `Rs` has length the product of `Rs`. -/
theorem length_boxList {α : Type} : ∀ (Rs : List ℕ) (F : List ℕ → α), (boxList Rs F).length = Rs.prod
  | [], _ => rfl
  | r :: Rs, F => by
    rw [boxList, length_flatMap_range_const Rs.prod _ (fun x => length_boxList Rs _) r, List.prod_cons]

/-- The entry of a box list at an index below the box size is the value at the digits of the index. -/
theorem getD_boxList {α : Type} (d : α) :
    ∀ (Rs : List ℕ) (F : List ℕ → α) (o : ℕ), o < Rs.prod → (boxList Rs F).getD o d = F (boxDigits Rs o)
  | [], F, o, ho => by
    have : o = 0 := by simpa using ho
    subst this
    rfl
  | r :: Rs, F, o, ho => by
    rw [List.prod_cons] at ho
    have hP : 0 < Rs.prod := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at ho; exact Nat.not_lt_zero _ ho
    have hdiv : o / Rs.prod < r := (Nat.div_lt_iff_lt_mul hP).mpr ho
    have hmod := Nat.mod_lt o hP
    have ho' : o = o / Rs.prod * Rs.prod + o % Rs.prod := (Nat.div_add_mod' o Rs.prod).symm
    conv_lhs => rw [ho']
    rw [boxList, getD_flatMap_range d Rs.prod _ (fun x => length_boxList Rs _) r _ _ hdiv hmod, getD_boxList d Rs _ _ hmod]
    rfl

/-- The index of a point in a box is below the box size. -/
theorem boxIdx_lt : ∀ (Rs xs : List ℕ), InBox Rs xs → boxIdx Rs xs < Rs.prod
  | [], [], _ => by simp [boxIdx]
  | r :: Rs, x :: xs, ⟨hx, h⟩ => by
    have := boxIdx_lt Rs xs h
    simp only [boxIdx, List.headD_cons, List.tail_cons, List.prod_cons]
    calc x * Rs.prod + boxIdx Rs xs < x * Rs.prod + Rs.prod := by omega
      _ = (x + 1) * Rs.prod := by ring
      _ ≤ r * Rs.prod := Nat.mul_le_mul_right _ hx
  | [], _ :: _, h => absurd h (by simp [InBox])
  | _ :: _, [], h => absurd h (by simp [InBox])

/-- The digits of the index of a point in a box are the point. -/
theorem boxDigits_boxIdx : ∀ (Rs xs : List ℕ), InBox Rs xs → boxDigits Rs (boxIdx Rs xs) = xs
  | [], [], _ => rfl
  | r :: Rs, x :: xs, ⟨_, h⟩ => by
    have hlt := boxIdx_lt Rs xs h
    simp only [boxIdx, List.headD_cons, List.tail_cons, boxDigits]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), Nat.div_eq_of_lt hlt,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, boxDigits_boxIdx Rs xs h]
  | [], _ :: _, h => absurd h (by simp [InBox])
  | _ :: _, [], h => absurd h (by simp [InBox])

/-- The box list at the index of a point in the box is the value at the point. -/
theorem getD_boxList_boxIdx {α : Type} (d : α) (Rs : List ℕ) (F : List ℕ → α) (xs : List ℕ) (h : InBox Rs xs) :
    (boxList Rs F).getD (boxIdx Rs xs) d = F xs := by
  rw [getD_boxList d Rs F _ (boxIdx_lt Rs xs h), boxDigits_boxIdx Rs xs h]

/-- The digits of an index below the box size lie in the box. -/
theorem inBox_boxDigits : ∀ (Rs : List ℕ) (o : ℕ), o < Rs.prod → InBox Rs (boxDigits Rs o)
  | [], _, _ => trivial
  | r :: Rs, o, ho => by
    rw [List.prod_cons] at ho
    have hP : 0 < Rs.prod := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at ho; exact Nat.not_lt_zero _ ho
    exact ⟨(Nat.div_lt_iff_lt_mul hP).mpr ho, inBox_boxDigits Rs _ (Nat.mod_lt _ hP)⟩

/-- **The entries of five consecutive blocks** at their offsets. -/
theorem getD_blocks {M : Type} (A B C D : List M) (one d : M) (a b c j : ℕ) (hA : A.length = a) (hB : B.length = b)
    (hC : C.length = c) :
    ([one] ++ A ++ B ++ C ++ D).getD (1 + a + b + c + j) d = D.getD j d ∧
    (j < c → ([one] ++ A ++ B ++ C ++ D).getD (1 + a + b + j) d = C.getD j d) ∧
    (j < b → ([one] ++ A ++ B ++ C ++ D).getD (1 + a + j) d = B.getD j d) ∧
    (j < a → ([one] ++ A ++ B ++ C ++ D).getD (1 + j) d = A.getD j d) := by
  subst hA hB hC
  simp only [List.getD_eq_getElem?_getD]
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [List.getElem?_append_right (by simp; omega)]
    congr 2
    simp
    omega
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    congr 2
    simp
    omega
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    congr 2
    simp
    omega
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    congr 2
    simp

namespace VerificationData
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The codes of a node -/

variable (V) in
/-- **The bound of the window codes**: at least the window size of at most three wires of any piece. -/
def winBound : ℕ := ∑ a, ∑ k ∈ Finset.range 4, V.winSize k a

/-- The window size of a piece at a depth at most `3` is at most the window bound. -/
theorem winSize_le_winBound (a : Fin V.pieces) {k : ℕ} (hk : k ≤ 3) : V.winSize k a ≤ V.winBound := by
  unfold winBound
  calc V.winSize k a ≤ ∑ k' ∈ Finset.range 4, V.winSize k' a :=
        Finset.single_le_sum (f := fun k' => V.winSize k' a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
    _ ≤ ∑ a', ∑ k' ∈ Finset.range 4, V.winSize k' a' :=
        Finset.single_le_sum (f := fun a' => ∑ k' ∈ Finset.range 4, V.winSize k' a') (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)

variable (R) in
/-- The radices of the `R`-line matrix units. -/
abbrev lineR : List ℕ := [Fintype.card R.Reg, Fintype.card R.Reg]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

variable (V) in
/-- The radices of the three-cycle tests of a node of `n` positions: `p₁, p₂, p₃, o, a`. -/
abbrev testR (n : ℕ) : List ℕ := [n + 1, n + 1, n + 1, 2, V.pieces]

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- The radices of the carried three-cycle states: `p₁, p₂, p₃, k, o, a, m`. -/
abbrev tlR (n : ℕ) : List ℕ := [n + 1, n + 1, n + 1, 4, 2, V.pieces, V.winBound]

variable (V) in
/-- The radices of the routings: `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
abbrev rmR (n : ℕ) : List ℕ :=
  [n + 1, n + 1, n + 1, 1 + Fintype.card R.Reg * Fintype.card R.Reg, 2, 4, 4, V.pieces, V.winBound, V.winBound]

variable (R) in
/-- **The `R`-line matrix unit inserted at two numbers**, `0` out of range. -/
def lineIns {W : Type} [DecidableEq W] (s s' : ℕ) : Matrix (R.Reg × W) (R.Reg × W) L.K :=
  if h : s < Fintype.card R.Reg ∧ s' < Fintype.card R.Reg then R.lineInsert (lineUnit R ⟨s, h.1⟩ ⟨s', h.2⟩) else 0

variable (V) in
/-- The three-cycle test of a digit list `p₁, p₂, p₃, o, a`. -/
def testKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 4 0 < V.pieces then
    V.testCode t (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) ⟨xs.getD 4 0, h⟩
  else 0

/-- The selection of a digit list `p₁, p₂, p₃` with `k` selected. -/
def selD (xs : List ℕ) (ik : ℕ) : Sel3 := ⟨xs.getD ik 0, xs.getD 0 0, xs.getD 1 0, xs.getD 2 0⟩

variable (V) in
/-- The carried three-cycle state of a digit list `p₁, p₂, p₃, k, o, a, m`. -/
def tlKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 5 0 < V.pieces then V.tlCode t (selD xs 3) (xs.getD 4 0) ⟨xs.getD 5 0, h⟩ (xs.getD 6 0) else 0

variable (V) in
/-- The routing of a digit list `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
def rmKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  if h : xs.getD 7 0 < V.pieces then
    V.rmCode t (xs.getD 3 0) (xs.getD 4 0 == 1) (selD xs 5) (xs.getD 6 0) ⟨xs.getD 7 0, h⟩ (xs.getD 8 0) (xs.getD 9 0)
  else 0

variable (V) in
/-- **The keys of a node in code order**: the Gram key, the `R`-line matrix units, the three-cycle tests, the carried
three-cycle states, the routings. -/
def keysOf (t : ITree V.pieces) :
    List (Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K) :=
  [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
    boxList (V.testR t.word.length) (V.testKeyD t) ++ boxList (V.tlR t.word.length) (V.tlKeyD t) ++
    boxList (V.rmR t.word.length) (V.rmKeyD t)

/-! ## The numbers of the codes -/

variable (R) in
/-- The number of the `R`-line matrix unit `E_{s s'}`. -/
def idxLine (s s' : ℕ) : ℕ := 1 + boxIdx (lineR R) [s, s']

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (lineR)

variable (V) in
/-- The number of a three-cycle test at a node of `n` positions. -/
def idxTest (n p₁ p₂ p₃ o a : ℕ) : ℕ := 1 + (lineR R).prod + boxIdx (V.testR n) [p₁, p₂, p₃, o, a]

end VerShared

namespace VerificationData
open VerShared (idxTest)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- The number of a carried three-cycle state at a node of `n` positions. -/
def idxTL (n : ℕ) (S : Sel3) (o a m : ℕ) : ℕ :=
  1 + (lineR R).prod + (V.testR n).prod + boxIdx (V.tlR n) [S.p₁, S.p₂, S.p₃, S.k, o, a, m]

variable (V) in
/-- The number of a routing at a node of `n` positions. -/
def idxRM (n g b : ℕ) (S : Sel3) (w a mi mo : ℕ) : ℕ :=
  1 + (lineR R).prod + (V.testR n).prod + (V.tlR n).prod +
    boxIdx (V.rmR n) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a, mi, mo]

/-- The key list of a tree has one Gram key followed by the line, test, tail and removal keys, as many as the products
of their boxes. -/
theorem length_keysOf (t : ITree V.pieces) :
    (V.keysOf t).length = 1 + (lineR R).prod + (V.testR t.word.length).prod + (V.tlR t.word.length).prod +
      (V.rmR t.word.length).prod := by
  simp only [keysOf, List.length_append, List.length_singleton, length_boxList]

/-- The first key is the identity. -/
theorem keysOf_getD_gram (t : ITree V.pieces) : (V.keysOf t).getD 0 0 = 1 := rfl

/-- The key at the index of a line pair is the inserted line unit. -/
theorem keysOf_getD_line (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    (V.keysOf t).getD (idxLine R s s') 0 = R.lineInsert (lineUnit R s s') := by
  have hin : InBox (lineR R) [s.val, s'.val] := ⟨s.isLt, s'.isLt, trivial⟩
  unfold keysOf idxLine
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.2
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [lineIns, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left ⟨s.isLt, s'.isLt⟩]

/-- The key at the index of a test is its test code. -/
theorem keysOf_getD_test (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces)
    (hin : InBox (V.testR t.word.length) [p₁, p₂, p₃, o, a.val]) :
    (V.keysOf t).getD (V.idxTest t.word.length p₁ p₂ p₃ o a) 0 = V.testCode t p₁ p₂ p₃ o a := by
  unfold keysOf idxTest
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [testKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]

/-- The key at the index of a tail is its tail code. -/
theorem keysOf_getD_tl (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (V.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) :
    (V.keysOf t).getD (V.idxTL t.word.length S o a m) 0 = V.tlCode t S o a m := by
  unfold keysOf idxTL
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [tlKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-- The key at the index of a removal is its removal code. -/
theorem keysOf_getD_rm (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ)
    (hin : InBox (V.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    (V.keysOf t).getD (V.idxRM t.word.length g b S w a mi mo) 0 = V.rmCode t g (b == 1) S w a mi mo := by
  unfold keysOf idxRM
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).1,
    getD_boxList_boxIdx _ _ _ _ hin]
  simp only [rmKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-! ## The schemes of a join -/

variable (R) in
/-- **The terms of a split over a range**: `(i₁ m, s, s', i₂ m s s')` for `m < M` and `s, s' < |R|`. -/
def rangeTerms (M : ℕ) (i₁ : ℕ → ℕ) (i₂ : ℕ → ℕ → ℕ → ℕ) : List Term :=
  (List.range M).flatMap fun m => (List.range (Fintype.card R.Reg)).flatMap fun s =>
    (List.range (Fintype.card R.Reg)).map fun s' => (i₁ m, s, s', i₂ m s s')

variable (R) in
/-- The scheme of the Gram key: `1 ⋆ 1`, the `R`-line matrix units on the right. -/
def gramTerms : List Term := rangeTerms R 1 (fun _ => 0) (fun _ s s' => idxLine R s s')

variable (R) in
/-- The scheme of an `R`-line matrix unit `E_{s s'}`: `E_{s s'} ⋆ 1`. -/
def lineTermsD (xs : List ℕ) : List Term :=
  rangeTerms R 1 (fun _ => idxLine R (xs.getD 0 0) (xs.getD 1 0)) (fun _ s s' => idxLine R s s')

variable (V) in
/-- The scheme of a three-cycle test `p₁, p₂, p₃, o, a` at a join of halves of `nl` and `nr` positions: over the cuts
`t` and the window codes `m`, numbered `t Wn + m`. -/
def testTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < nl + nr then
    rangeTerms R (Fintype.card R.Reg * V.winBound)
      (fun i => V.idxTL nl ((Sel3.mk 3 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0)).splitL nl) (xs.getD 3 0)
        (xs.getD 4 0) (i % V.winBound))
      (fun i s s' => V.idxRM nr (1 + s * Fintype.card R.Reg + s') 0
        ((Sel3.mk 3 (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0)).splitR nl) 0 (xs.getD 4 0) (i % V.winBound)
        (i / V.winBound * Fintype.card R.Reg + i / V.winBound))
  else []

variable (V) in
/-- The scheme of a carried three-cycle state `p₁, p₂, p₃, k, o, a, m`. -/
def tlTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if (selD xs 3).Canon (nl + nr) then
    rangeTerms R V.winBound (fun m' => V.idxTL nl ((selD xs 3).splitL nl) (xs.getD 4 0) (xs.getD 5 0) m')
      (fun m' s s' => V.idxRM nr (1 + s * Fintype.card R.Reg + s') 1 ((selD xs 3).splitR nl) (3 - (selD xs 3).k)
        (xs.getD 5 0) m' (xs.getD 6 0))
  else []

variable (V) in
/-- The scheme of a routing `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
def rmTermsD (nl nr : ℕ) (xs : List ℕ) : List Term :=
  if (selD xs 5).Canon (nl + nr) ∧ (selD xs 5).k + xs.getD 6 0 ≤ 3 ∧ (xs.getD 4 0 = 0 → xs.getD 6 0 = 0) then
    rangeTerms R V.winBound
      (fun m' => V.idxRM nl (xs.getD 3 0) 1 ((selD xs 5).splitL nl) (((selD xs 5).splitR nl).k + xs.getD 6 0)
        (xs.getD 7 0) (xs.getD 8 0) m')
      (fun m' s s' => V.idxRM nr (1 + s * Fintype.card R.Reg + s') (xs.getD 4 0) ((selD xs 5).splitR nl)
        (xs.getD 6 0) (xs.getD 7 0) m' (xs.getD 9 0))
  else []

variable (V) in
/-- **The schemes of a join** of halves of `nl` and `nr` positions, in the code order of the keys of the node. -/
def schOf (nl nr : ℕ) : List (List Term) :=
  [gramTerms R] ++ boxList (lineR R) (lineTermsD R) ++ boxList (V.testR (nl + nr)) (V.testTermsD nl nr) ++
    boxList (V.tlR (nl + nr)) (V.tlTermsD nl nr) ++ boxList (V.rmR (nl + nr)) (V.rmTermsD nl nr)

/-- **The entries of two lists of five blocks** over the same boxes satisfy a relation when the corresponding entries
do. -/
theorem rel_getD_blocks {M T : Type} [Zero M] (P : M → List T → Prop) (Ra Rb Rc Rd : List ℕ) (g₀ : M)
    (h₀ : List T) (F₁ F₂ F₃ F₄ : List ℕ → M) (G₁ G₂ G₃ G₄ : List ℕ → List T) (hg : P g₀ h₀)
    (h₁ : ∀ xs, InBox Ra xs → P (F₁ xs) (G₁ xs)) (h₂ : ∀ xs, InBox Rb xs → P (F₂ xs) (G₂ xs))
    (h₃ : ∀ xs, InBox Rc xs → P (F₃ xs) (G₃ xs)) (h₄ : ∀ xs, InBox Rd xs → P (F₄ xs) (G₄ xs)) (hd : P 0 [])
    (o : ℕ) :
    P (([g₀] ++ boxList Ra F₁ ++ boxList Rb F₂ ++ boxList Rc F₃ ++ boxList Rd F₄).getD o 0)
      (([h₀] ++ boxList Ra G₁ ++ boxList Rb G₂ ++ boxList Rc G₃ ++ boxList Rd G₄).getD o []) := by
  have bl := fun {α : Type} (one d : α) (A B C D : List ℕ → α) (j : ℕ) =>
    getD_blocks (boxList Ra A) (boxList Rb B) (boxList Rc C) (boxList Rd D) one d Ra.prod Rb.prod Rc.prod j
      (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)
  rcases Nat.eq_zero_or_pos o with rfl | ho
  · exact hg
  obtain ⟨j, rfl⟩ : ∃ j, o = 1 + j := ⟨o - 1, by omega⟩
  by_cases ha : j < Ra.prod
  · rw [(bl g₀ 0 F₁ F₂ F₃ F₄ j).2.2.2 ha, (bl h₀ [] G₁ G₂ G₃ G₄ j).2.2.2 ha, getD_boxList _ _ _ _ ha,
      getD_boxList _ _ _ _ ha]
    exact h₁ _ (inBox_boxDigits _ _ ha)
  obtain ⟨j, rfl⟩ : ∃ j', j = Ra.prod + j' := ⟨j - Ra.prod, by omega⟩
  rw [← Nat.add_assoc]
  by_cases hb : j < Rb.prod
  · rw [(bl g₀ 0 F₁ F₂ F₃ F₄ j).2.2.1 hb, (bl h₀ [] G₁ G₂ G₃ G₄ j).2.2.1 hb, getD_boxList _ _ _ _ hb,
      getD_boxList _ _ _ _ hb]
    exact h₂ _ (inBox_boxDigits _ _ hb)
  obtain ⟨j, rfl⟩ : ∃ j', j = Rb.prod + j' := ⟨j - Rb.prod, by omega⟩
  rw [← Nat.add_assoc]
  by_cases hc : j < Rc.prod
  · rw [(bl g₀ 0 F₁ F₂ F₃ F₄ j).2.1 hc, (bl h₀ [] G₁ G₂ G₃ G₄ j).2.1 hc, getD_boxList _ _ _ _ hc,
      getD_boxList _ _ _ _ hc]
    exact h₃ _ (inBox_boxDigits _ _ hc)
  obtain ⟨j, rfl⟩ : ∃ j', j = Rc.prod + j' := ⟨j - Rc.prod, by omega⟩
  rw [← Nat.add_assoc, (bl g₀ 0 F₁ F₂ F₃ F₄ j).1, (bl h₀ [] G₁ G₂ G₃ G₄ j).1]
  by_cases hd' : j < Rd.prod
  · rw [getD_boxList _ _ _ _ hd', getD_boxList _ _ _ _ hd']
    exact h₄ _ (inBox_boxDigits _ _ hd')
  · rw [List.getD_eq_default _ _ (by rw [length_boxList]; omega), List.getD_eq_default _ _ (by rw [length_boxList]; omega)]
    exact hd

/-! ## The schemes split the keys -/

/-- The line pairing through the zero key is zero. -/
theorem linePair_zero_key {m : Type} [Fintype m] (X Z : Matrix m (R.Reg × Unit) L.K) (t t' : ℕ) :
    linePair R X 0 Z t t' = 0 := by
  unfold linePair
  split_ifs <;> simp

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The split of the identity is the identity. -/
theorem splitKey_one (A B : List (Fin V.pieces)) :
    splitKey A B (1 : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) L.K) = 1 :=
  Matrix.submatrix_one_equiv _

/-- The split of an inserted line is the inserted line on the split word. -/
theorem splitKey_lineInsert (A B : List (Fin V.pieces)) (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    splitKey A B (R.lineInsert (W := WordIdx R.letterDim ((A ++ B).map V.base)) G) =
      R.lineInsert (W := WordIdx R.letterDim (A.map V.base ++ B.map V.base)) G := by
  have e : ∀ p : R.Reg × WordIdx R.letterDim (A.map V.base ++ B.map V.base), (splitEquiv A B).symm p =
      (p.1, cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B).symm) p.2) := fun p => rfl
  ext p q
  simp only [splitKey, Matrix.submatrix_apply, RecordDatum.lineInsert, Matrix.of_apply, e]
  congr 1
  by_cases h : p.2 = q.2
  · rw [h]
    simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((cast_inj _).mp h'))]

end VerShared

namespace VerificationData
open VerShared (length_word_node schemeClause_of_rangeSplit splitKey_lineInsert splitKey_one)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The entries of a canonical selection of a word of length `n` are at most `n`, and its depth is below `4`. -/
theorem canon_inBox {S : Sel3} {n : ℕ} (h : S.Canon n) :
    S.p₁ < n + 1 ∧ S.p₂ < n + 1 ∧ S.p₃ < n + 1 ∧ S.k < 4 := by
  unfold Sel3.Canon at h
  omega

/-- The clause of `SchemeSplits` at one key, with the schemes and the keys of the children of `node l r`. -/
def KeyClause (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ)
    (K : Matrix (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base))
      (R.Reg × WordIdx R.letterDim ((l.word ++ r.word).map V.base)) L.K) (terms : List Term) : Prop :=
  linePair R (chainOn l.word r.word X₁' X₂') K (chainOn l.word r.word X₁ X₂) t t' =
    (terms.map fun e : Term => linePair R X₁' ((V.keysOf l).getD e.1 0) X₁ e.2.1 e.2.2.1 *
      linePair R X₂' ((V.keysOf r).getD e.2.2.2 0) X₂ t t').sum

/-- The key clause at the zero key holds with the empty scheme. -/
theorem keyClause_zero (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' 0 [] := by
  simp only [KeyClause, linePair_zero_key, List.map_nil, List.sum_nil]

/-- For right linear vectors, the key clause at the identity key holds with the Gram terms. -/
theorem keyClause_gram (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' 1 (gramTerms R) :=
  schemeClause_of_rangeSplit l.word r.word 1 1 (fun _ => 1) (fun _ => 1)
    (fun X₁ X₂ _ _ => by
      refine Eq.trans (b := R.chainComp X₁ X₂) ?_ ?_
      · rw [splitKey_one]
        exact Matrix.one_mul _
      · rw [Finset.sum_range_one]
        exact congrArg₂ R.chainComp (Matrix.one_mul X₁).symm (Matrix.one_mul X₂).symm)
    (V.keysOf l) (V.keysOf r) (fun _ => 0) (fun _ s s' => idxLine R s s') (fun _ _ => keysOf_getD_gram l)
    (fun _ _ s s' => by rw [keysOf_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

/-- For right linear vectors, the key clause at a line key holds with its line terms. -/
theorem keyClause_line (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) (xs : List ℕ)
    (hxs : InBox (lineR R) xs) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' (lineIns R (xs.getD 0 0) (xs.getD 1 0)) (lineTermsD R xs) := by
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
      (V.keysOf l) (V.keysOf r) (fun _ => idxLine R s s') (fun _ t t' => idxLine R t t')
      (fun _ _ => keysOf_getD_line l ⟨s, hs⟩ ⟨s', hs'⟩)
      (fun _ _ u u' => by rw [keysOf_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

/-- The window bound is positive when some index lies below a multiple of it. -/
theorem winBound_pos_of_lt {i A : ℕ} (h : i < A * V.winBound) : 0 < V.winBound :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h

/-- For right linear vectors, the key clause at a test key of a node holds with its test terms. -/
theorem keyClause_test (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) (xs : List ℕ)
    (hxs : InBox (V.testR (l.word.length + r.word.length)) xs) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' (V.testKeyD (.node l r) xs)
      (V.testTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
    simp only [testKeyD, testTermsD, List.getD_cons_zero, List.getD_cons_succ]
    rw [dite_eq_left ha]
    by_cases hv : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < l.word.length + r.word.length
    · rw [ite_eq_left hv]
      have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hS := canon_sel3_three hp
      have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (l.word.length + r.word.length) := canon_sel3_three hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS')
      exact schemeClause_of_rangeSplit l.word r.word _ (Fintype.card R.Reg * V.winBound)
        (fun i => V.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i % V.winBound))
        (fun i => V.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩ (i % V.winBound)
          (i / V.winBound * Fintype.card R.Reg + i / V.winBound))
        (fun X₁ X₂ _ _ => testCode_split l r p₁ p₂ p₃ o ⟨a, ha⟩ V.winBound
          (fun _ hk => winSize_le_winBound _ hk) hp X₁ X₂)
        (V.keysOf l) (V.keysOf r) _ _
        (fun i hi => keysOf_getD_tl l _ o ⟨a, ha⟩ _ (by
          exact ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i (winBound_pos_of_lt hi), trivial⟩))
        (fun i hi u u' => by
          have hW := winBound_pos_of_lt hi
          have hq : i / V.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hW).mpr hi
          have h0 := winSize_le_winBound (V := V) ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i / V.winBound * Fintype.card R.Reg + i / V.winBound < V.winSize 0 ⟨a, ha⟩ := by
            simp only [winSize, pow_zero, mul_one]
            nlinarith
          rw [keysOf_getD_rm r _ 0 _ 0 ⟨a, ha⟩ _ _ (by
            have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
              have := u.isLt
              have := u'.isLt
              nlinarith
            exact ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i hW,
              lt_of_lt_of_le hc h0, trivial⟩)]
          exact (lineInsert_rmCode r u u' false _ 0 ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : V.testCode (.node l r) p₁ p₂ p₃ o ⟨a, ha⟩ = 0 := by
        unfold testCode
        rw [dite_eq_right_iff]
        exact fun h => absurd (by rw [length_word_node] at h; exact h.1) hv
      rw [h0]
      exact keyClause_zero l r X₁ X₁' X₂ X₂' t t'

/-- For right linear vectors, the key clause at a tail key of a node holds with its tail terms. -/
theorem keyClause_tl (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) (xs : List ℕ)
    (hxs : InBox (V.tlR (l.word.length + r.word.length)) xs) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' (V.tlKeyD (.node l r) xs) (V.tlTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, k, o, a, m] 3 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [tlKeyD, tlTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
      have hk3 := Sel3.canon_k_le hv
      exact schemeClause_of_rangeSplit l.word r.word _ V.winBound
        (fun m' => V.tlCode l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
        (fun m' => V.rmCode r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) (3 - k) ⟨a, ha⟩ m' m)
        (fun X₁ X₂ _ _ => tlCode_split l r _ o ⟨a, ha⟩ m V.winBound (fun _ hk => winSize_le_winBound _ hk) hS
          X₁ X₂)
        (V.keysOf l) (V.keysOf r) _ _
        (fun m' hm' => keysOf_getD_tl l _ o ⟨a, ha⟩ _ ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysOf_getD_rm r _ 1 _ (3 - k) ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, hm', hm, trivial⟩]
          exact (lineInsert_rmCode r u u' true _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv, tlCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
      exact keyClause_zero l r X₁ X₁' X₂ X₂' t t'

/-- For right linear vectors, the key clause at a removal key of a node holds with its removal terms. -/
theorem keyClause_rm (l r : ITree V.pieces)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) (xs : List ℕ)
    (hxs : InBox (V.rmR (l.word.length + r.word.length)) xs) :
    KeyClause l r X₁ X₁' X₂ X₂' t t' (V.rmKeyD (.node l r) xs) (V.rmTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, g, b, k, w, a, mi, mo] 5 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [rmKeyD, rmTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length) ∧ k + w ≤ 3 ∧ (b = 0 → w = 0)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv.1
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv.1)
      have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
      have hk' : (Sel3.mk k p₁ p₂ p₃).k = k := rfl
      exact schemeClause_of_rangeSplit l.word r.word _ V.winBound
        (fun m' => V.rmCode l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
          (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
        (fun m' => V.rmCode r 0 (b == 1) ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
        (fun X₁ X₂ _ _ => rmCode_split l r g (b == 1) _ w ⟨a, ha⟩ mi mo V.winBound
          (fun _ hk => winSize_le_winBound _ hk) hS X₁ X₂)
        (V.keysOf l) (V.keysOf r) _ _
        (fun m' hm' => keysOf_getD_rm l g 1 _ _ ⟨a, ha⟩ _ _
          ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysOf_getD_rm r _ b _ w ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩]
          exact (lineInsert_rmCode r u u' (b == 1) _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : V.rmCode (.node l r) g (b == 1) ⟨k, p₁, p₂, p₃⟩ w ⟨a, ha⟩ mi mo = 0 := by
        refine rmCode_of_not fun h => hv ⟨by rw [length_word_node] at h; exact h.1, h.2.2.1, fun hb0 => ?_⟩
        exact h.2.2.2.1 (by rw [hb0]; rfl)
      rw [h0]
      exact keyClause_zero l r X₁ X₁' X₂ X₂' t t'

/-- **The schemes split the keys of every join** (Section 15): at `node l r`, the schemes `schOf` of
the lengths of the two halves split the keys of the node into the keys of its children. -/
theorem keysOf_schemeSplits (l r : ITree V.pieces) :
    V.SchemeSplits l.word r.word (V.keysOf (.node l r)) (V.keysOf l) (V.keysOf r)
      (V.schOf l.word.length r.word.length) := by
  refine ⟨?_, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  · have hlen : (V.keysOf (.node l r)).length = (V.schOf l.word.length r.word.length).length := by
      rw [length_keysOf, length_word_node]
      simp only [schOf, List.length_append, List.length_singleton, length_boxList]
    exact hlen.symm
  · have hk : V.keysOf (.node l r) = [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
        boxList (V.testR (l.word.length + r.word.length)) (V.testKeyD (.node l r)) ++
        boxList (V.tlR (l.word.length + r.word.length)) (V.tlKeyD (.node l r)) ++
        boxList (V.rmR (l.word.length + r.word.length)) (V.rmKeyD (.node l r)) := by
      unfold keysOf
      rw [length_word_node]
    rw [hk]
    exact rel_getD_blocks (KeyClause l r X₁ X₁' X₂ X₂' t t') _ _ _ _ 1 (gramTerms R) _ _ _ _ _ _ _ _
      (keyClause_gram l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClause_line l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClause_test l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClause_tl l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClause_rm l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClause_zero l r X₁ X₁' X₂ X₂' t t') o

end VerificationData

end SymPlGH.Evaluation.Odd.Record
