module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeysAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticKeysAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The keys of a node on the neutral words at a member, in code order, and the schemes of a join

Lemma 15.24 (on a neutral list `C_I = D_I H_I D_I` is used with the full restricted tracial metric; at a join
the two child matrices are tensored and the common indices contracted).

The keys of a node on its neutral word at a member are numbered as the physical keys, in five blocks of box
enumerations: the Gram key, the `R`-line matrix units, the three-cycle tests, the carried three-cycle states and the
routings (`NeutralWire.keysAt`), with the same schemes `A.schOf` of the lengths of the two halves. On the chain
composites of the neutral words (`NeutralWire.nchainOn`), **the schemes split the keys of every join into the keys of
its two children** (`NeutralWire.keysAt_schemeSplits`, `NeutralWire.NSchemeSplits`), at one member: no member is reached
and nothing is transported.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

namespace NeutralWire

open VerificationData (Sel3 selD lineR lineIns idxLine canon_inBox lineTermsD gramTerms canon_sel3_three
  linePair_zero_key list_sum_flatMap)
open VerShared (idxTest length_word_node)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-! ## Chain composites on the neutral words -/

variable (A) in
/-- **The chain composite of two columns of neutral words**, read on the neutral word of the concatenation. -/
abbrev nchainOn (U W : List (Fin V.pieces)) (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.nw U)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw (U ++ W))) (R.Reg × Unit) L.K :=
  (R.chainComp X₁ X₂).submatrix (nsplitEquiv A U W) id

/-- The split of the identity key is the identity. -/
theorem nsplitKey_one (K₁ K₂ : List (Fin V.pieces)) :
    nsplitKey A K₁ K₂ (1 : Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)))
      (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K) = 1 :=
  Matrix.submatrix_one_equiv _

/-- The split of a line insertion is the line insertion on the split word. -/
theorem nsplitKey_lineInsert (K₁ K₂ : List (Fin V.pieces)) (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) :
    nsplitKey A K₁ K₂ (R.lineInsert (W := WordIdx R.letterDim (A.nw (K₁ ++ K₂))) G) =
      R.lineInsert (W := WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂)) G := by
  have e : ∀ p : R.Reg × WordIdx R.letterDim (A.nw K₁ ++ A.nw K₂), (nsplitEquiv A K₁ K₂).symm p =
      (p.1, cast (congrArg (WordIdx R.letterDim) (A.nw_append K₁ K₂).symm) p.2) := fun p => rfl
  ext p q
  simp only [nsplitKey, Matrix.submatrix_apply, RecordDatum.lineInsert, Matrix.of_apply, e]
  congr 1
  by_cases h : p.2 = q.2
  · rw [h]
    simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((cast_inj _).mp h'))]

/-- **The pairing of neutral chain composites under a key is that under the key in split coordinates.** -/
theorem nlinePair_chainOn (K₁ K₂ : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    linePair R (nchainOn A K₁ K₂ X₁' X₂') K (nchainOn A K₁ K₂ X₁ X₂) t t' =
      linePair R (R.chainComp X₁' X₂') (nsplitKey A K₁ K₂ K) (R.chainComp X₁ X₂) t t' := by
  have h : R.adj (nchainOn A K₁ K₂ X₁' X₂') * K * nchainOn A K₁ K₂ X₁ X₂ =
      R.adj (R.chainComp X₁' X₂') * nsplitKey A K₁ K₂ K * R.chainComp X₁ X₂ := by
    ext p q
    simp only [nchainOn, nsplitKey, Matrix.mul_apply, Matrix.submatrix_apply, RecordDatum.adj,
      Matrix.transpose_apply, Matrix.map_apply, id]
    rw [← (nsplitEquiv A K₁ K₂).symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, ← (nsplitEquiv A K₁ K₂).symm.sum_comp]
    simp
  simp only [linePair, h]

/-- **A key that splits on chain composites through a range of window codes gives the clause of its scheme** on the
neutral words. -/
theorem nschemeClause_of_rangeSplit (K₁ K₂ : List (Fin V.pieces))
    (K : Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K)
    (M : ℕ) (Af : ℕ → Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × WordIdx R.letterDim (A.nw K₁)) L.K)
    (Bf : ℕ → Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₂)) L.K)
    (hsplit : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      nsplitKey A K₁ K₂ K * R.chainComp X₁ X₂ = ∑ m ∈ Finset.range M, R.chainComp (Af m * X₁) (Bf m * X₂))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × WordIdx R.letterDim (A.nw K₁)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₂)) L.K))
    (i₁ : ℕ → ℕ) (i₂ : ℕ → ℕ → ℕ → ℕ)
    (h₁ : ∀ m < M, ops₁.getD (i₁ m) 0 = Af m)
    (h₂ : ∀ m < M, ∀ s s' : Fin (Fintype.card R.Reg),
      ops₂.getD (i₂ m s s') 0 = R.lineInsert (lineUnit R s s') * Bf m)
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × Unit) L.K)
    (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ) :
    linePair R (nchainOn A K₁ K₂ X₁' X₂') K (nchainOn A K₁ K₂ X₁ X₂) t t' =
      (((List.range M).flatMap fun m => (List.range (Fintype.card R.Reg)).flatMap fun s =>
          (List.range (Fintype.card R.Reg)).map fun s' => (i₁ m, s, s', i₂ m s s')).map
        fun e : Term => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum := by
  have hs : nsplitKey A K₁ K₂ K * R.chainComp X₁ X₂ = ∑ n : Fin M, R.chainComp (Af n * X₁) (Bf n * X₂) :=
    (hsplit X₁ X₂ hX₁ hX₂).trans (Finset.sum_range fun m => R.chainComp (Af m * X₁) (Bf m * X₂))
  rw [nlinePair_chainOn, linePair_of_chainSplit _ (fun n : Fin M => Af n) (fun n : Fin M => Bf n) X₁ X₁' X₂ X₂' hs]
  simp only [List.map_flatMap, list_sum_flatMap, List.map_map, Function.comp_def, list_sum_map_range]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [h₁ m m.isLt, h₂ m m.isLt s s']

variable (A) in
/-- **A scheme splitting the keys of a join on the neutral words** (as `VerShared.SchemeSplits`, with the
neutral chain composites). -/
def NSchemeSplits (K₁ K₂ : List (Fin V.pieces))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)))
      L.K))
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × WordIdx R.letterDim (A.nw K₁)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₂)) L.K))
    (sch : List (List Term)) : Prop :=
  sch.length = ops.length ∧
  ∀ (o : ℕ) (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × Unit) L.K),
    R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
      linePair R (nchainOn A K₁ K₂ X₁' X₂') (ops.getD o 0) (nchainOn A K₁ K₂ X₁ X₂) t t' =
        ((sch.getD o []).map fun e => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
          linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum

/-! ## The keys of a node in code order -/

variable (N : C.NeutralWire)

/-- The three-cycle test of a digit list `p₁, p₂, p₃, o, a`. -/
def testKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if h : xs.getD 4 0 < V.pieces then
    N.testCode t (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) ⟨xs.getD 4 0, h⟩
  else 0

/-- The carried three-cycle state of a digit list `p₁, p₂, p₃, k, o, a, m`. -/
def tlKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if h : xs.getD 5 0 < V.pieces then N.tlCode t (selD xs 3) (xs.getD 4 0) ⟨xs.getD 5 0, h⟩ (xs.getD 6 0)
  else 0

/-- The routing of a digit list `p₁, p₂, p₃, g, b, k, w, a, mi, mo`. -/
def rmKeyD (t : ITree V.pieces) (xs : List ℕ) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K :=
  if h : xs.getD 7 0 < V.pieces then
    N.rmCode t (xs.getD 3 0) (xs.getD 4 0 == 1) (selD xs 5) (xs.getD 6 0) ⟨xs.getD 7 0, h⟩ (xs.getD 8 0)
      (xs.getD 9 0)
  else 0

/-- **The keys of a node on its neutral word in code order** (Section 15): the Gram key, the `R`-line
matrix units, the three-cycle tests, the carried three-cycle states, the routings. -/
def keysAt (t : ITree V.pieces) :
    List (Matrix (R.Reg × WordIdx R.letterDim (A.nw t.word)) (R.Reg × WordIdx R.letterDim (A.nw t.word)) L.K) :=
  [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
    boxList (V.testR t.word.length) (N.testKeyD t) ++ boxList (A.tlR t.word.length) (N.tlKeyD t) ++
    boxList (A.rmR t.word.length) (N.rmKeyD t)

variable {N}

/-- The key list of a node has the code count of its word length. -/
theorem length_keysAt (t : ITree V.pieces) : (N.keysAt t).length = A.codeCount t.word.length := by
  simp only [keysAt, List.length_append, List.length_singleton, length_boxList]
  rfl

/-- The first key of a node is the identity (the Gram key). -/
theorem keysAt_getD_gram (t : ITree V.pieces) : (N.keysAt t).getD 0 0 = 1 := rfl

/-- The key at the index of the line `(s, s')` is the line insertion of that matrix unit. -/
theorem keysAt_getD_line (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    (N.keysAt t).getD (idxLine R s s') 0 = R.lineInsert (lineUnit R s s') := by
  have hin : InBox (lineR R) [s.val, s'.val] := ⟨s.isLt, s'.isLt, trivial⟩
  unfold keysAt idxLine
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.2
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [lineIns, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left ⟨s.isLt, s'.isLt⟩]

/-- The key at the index of a test in its box is the test code. -/
theorem keysAt_getD_test (t : ITree V.pieces) (p₁ p₂ p₃ o : ℕ) (a : Fin V.pieces)
    (hin : InBox (V.testR t.word.length) [p₁, p₂, p₃, o, a.val]) :
    (N.keysAt t).getD (V.idxTest t.word.length p₁ p₂ p₃ o a) 0 = N.testCode t p₁ p₂ p₃ o a := by
  unfold keysAt idxTest
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [testKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]

/-- The key at the index of a three-letter table code in its box is that code. -/
theorem keysAt_getD_tl (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (A.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) :
    (N.keysAt t).getD (A.idxTL t.word.length S o a m) 0 = N.tlCode t S o a m := by
  unfold keysAt PhaseAction.idxTL
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).2.1
    (boxIdx_lt _ _ hin), getD_boxList_boxIdx _ _ _ _ hin]
  simp only [tlKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-- The key at the index of a remainder code in its box is that code. -/
theorem keysAt_getD_rm (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ)
    (hin : InBox (A.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    (N.keysAt t).getD (A.idxRM t.word.length g b S w a mi mo) 0 = N.rmCode t g (b == 1) S w a mi mo := by
  unfold keysAt PhaseAction.idxRM
  rw [(getD_blocks _ _ _ _ _ _ _ _ _ _ (length_boxList _ _) (length_boxList _ _) (length_boxList _ _)).1,
    getD_boxList_boxIdx _ _ _ _ hin]
  simp only [rmKeyD, List.getD_cons_zero, List.getD_cons_succ]
  rw [dite_eq_left a.isLt]
  rfl

/-! ## The schemes split the keys -/

/-- The clause of `NSchemeSplits` at one key, with the schemes and the keys `ops₁`, `ops₂` of the children of
`node l r`. -/
def KeyClause (l r : ITree V.pieces)
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × WordIdx R.letterDim (A.nw l.word)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × WordIdx R.letterDim (A.nw r.word)) L.K))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) (t t' : ℕ)
    (K : Matrix (R.Reg × WordIdx R.letterDim (A.nw (l.word ++ r.word)))
      (R.Reg × WordIdx R.letterDim (A.nw (l.word ++ r.word))) L.K) (terms : List Term) : Prop :=
  linePair R (nchainOn A l.word r.word X₁' X₂') K (nchainOn A l.word r.word X₁ X₂) t t' =
    (terms.map fun e : Term => linePair R X₁' (ops₁.getD e.1 0) X₁ e.2.1 e.2.2.1 *
      linePair R X₂' (ops₂.getD e.2.2.2 0) X₂ t t').sum

/-- The join clause holds for the zero key with no terms. -/
theorem keyClause_zero (l r : ITree V.pieces)
    (ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × WordIdx R.letterDim (A.nw l.word)) L.K))
    (ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × WordIdx R.letterDim (A.nw r.word)) L.K))
    (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
    (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K) (t t' : ℕ) :
    KeyClause l r ops₁ ops₂ X₁ X₁' X₂ X₂' t t' 0 [] := by
  simp only [KeyClause, linePair_zero_key, List.map_nil, List.sum_nil]

section Clauses

variable (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces)
  (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw l.word)) (R.Reg × Unit) L.K)
  (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw r.word)) (R.Reg × Unit) L.K)
  (hX₁ : R.RightLinVec laws X₁) (hX₂ : R.RightLinVec laws X₂) (t t' : ℕ)

include hX₁ hX₂ in
/-- The join clause holds for the Gram key with the Gram terms. -/
theorem keyClause_gram : KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t' 1 (gramTerms R) :=
  nschemeClause_of_rangeSplit l.word r.word 1 1 (fun _ => 1) (fun _ => 1)
    (fun X₁ X₂ _ _ => by
      refine Eq.trans (b := R.chainComp X₁ X₂) ?_ ?_
      · rw [nsplitKey_one]
        exact Matrix.one_mul _
      · rw [Finset.sum_range_one]
        exact congrArg₂ R.chainComp (Matrix.one_mul X₁).symm (Matrix.one_mul X₂).symm)
    (N.keysAt l) (N.keysAt r) (fun _ => 0) (fun _ s s' => idxLine R s s')
    (fun _ _ => keysAt_getD_gram l)
    (fun _ _ s s' => by rw [keysAt_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

include hX₁ hX₂ in
/-- The join clause holds for a line key in its box with the line terms. -/
theorem keyClause_line (xs : List ℕ) (hxs : InBox (lineR R) xs) :
    KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t' (lineIns R (xs.getD 0 0) (xs.getD 1 0))
      (lineTermsD R xs) := by
  match xs, hxs with
  | [s, s'], ⟨hs, hs', _⟩ =>
    have hK : lineIns R (W := WordIdx R.letterDim (A.nw (l.word ++ r.word))) s s' =
        R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) := by
      unfold lineIns
      rw [dite_eq_left ⟨hs, hs'⟩]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hK]
    exact nschemeClause_of_rangeSplit l.word r.word _ 1 (fun _ => R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩))
      (fun _ => 1)
      (fun X₁ X₂ _ _ => by
        refine Eq.trans (b := R.chainComp (R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) * X₁) X₂) ?_ ?_
        · rw [nsplitKey_lineInsert]
          exact RecordDatum.lineInsert_mul_chainComp _ _ _
        · rw [Finset.sum_range_one]
          exact congrArg (R.chainComp _) (Matrix.one_mul X₂).symm)
      (N.keysAt l) (N.keysAt r) (fun _ => idxLine R s s') (fun _ t t' => idxLine R t t')
      (fun _ _ => keysAt_getD_line l ⟨s, hs⟩ ⟨s', hs'⟩)
      (fun _ _ u u' => by rw [keysAt_getD_line, Matrix.mul_one]) X₁ X₁' X₂ X₂' hX₁ hX₂ t t'

include hA hN hX₁ hX₂ in
/-- The join clause holds for a test key in its box with the test terms. -/
theorem keyClause_test (xs : List ℕ) (hxs : InBox (V.testR (l.word.length + r.word.length)) xs) :
    KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t' (N.testKeyD (.node l r) xs)
      (A.testTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
    simp only [testKeyD, PhaseAction.testTermsD, List.getD_cons_zero, List.getD_cons_succ]
    rw [dite_eq_left ha]
    by_cases hv : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < l.word.length + r.word.length
    · rw [ite_eq_left hv]
      have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hS := canon_sel3_three hp
      have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (l.word.length + r.word.length) := canon_sel3_three hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS')
      exact nschemeClause_of_rangeSplit l.word r.word _ (Fintype.card R.Reg * A.winBound)
        (fun i' => N.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i' % A.winBound))
        (fun i' => N.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩
          (i' % A.winBound) (i' / A.winBound * Fintype.card R.Reg + i' / A.winBound))
        (fun X₁ X₂ _ _ => testCode_split hA hN l r p₁ p₂ p₃ o ⟨a, ha⟩ A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hp X₁ X₂)
        (N.keysAt l) (N.keysAt r) _ _
        (fun i' hi => keysAt_getD_tl l _ o ⟨a, ha⟩ _ (by
          exact ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i' (A.winBound_pos_of_lt hi), trivial⟩))
        (fun i' hi u u' => by
          have hWb := A.winBound_pos_of_lt hi
          have hq : i' / A.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hWb).mpr hi
          have h0 := A.winSize_le_winBound ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i' / A.winBound * Fintype.card R.Reg + i' / A.winBound < A.winSize 0 ⟨a, ha⟩ := by
            simp only [PhaseAction.winSize, pow_zero, mul_one]
            nlinarith
          rw [keysAt_getD_rm r _ 0 _ 0 ⟨a, ha⟩ _ _ (by
            have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
              have := u.isLt
              have := u'.isLt
              nlinarith
            exact ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i' hWb,
              lt_of_lt_of_le hc h0, trivial⟩)]
          exact (lineInsert_rmCode r u u' false _ 0 ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : N.testCode (.node l r) p₁ p₂ p₃ o ⟨a, ha⟩ = 0 :=
        testCode_of_not fun h => absurd (by rw [length_word_node] at h; exact h.1) hv
      rw [h0]
      exact keyClause_zero l r _ _ X₁ X₁' X₂ X₂' t t'

include hA hN hX₁ hX₂ in
/-- The join clause holds for a three-letter table key in its box with its terms. -/
theorem keyClause_tl (xs : List ℕ) (hxs : InBox (A.tlR (l.word.length + r.word.length)) xs) :
    KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t' (N.tlKeyD (.node l r) xs)
      (A.tlTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, k, o, a, m] 3 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [tlKeyD, PhaseAction.tlTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
      have hk3 := Sel3.canon_k_le hv
      exact nschemeClause_of_rangeSplit l.word r.word _ A.winBound
        (fun m' => N.tlCode l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
        (fun m' => N.rmCode r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) (3 - k) ⟨a, ha⟩ m' m)
        (fun X₁ X₂ _ _ => tlCode_split hA hN l r _ o ⟨a, ha⟩ m A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
        (N.keysAt l) (N.keysAt r) _ _
        (fun m' hm' => keysAt_getD_tl l _ o ⟨a, ha⟩ _
          ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysAt_getD_rm r _ 1 _ (3 - k) ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, by omega, hbR.2.2.2, by omega, ha, hm', hm, trivial⟩]
          exact (lineInsert_rmCode r u u' true _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv, tlCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
      exact keyClause_zero l r _ _ X₁ X₁' X₂ X₂' t t'

include hA hN hX₁ hX₂ in
/-- The join clause holds for a remainder key in its box with its terms. -/
theorem keyClause_rm (xs : List ℕ) (hxs : InBox (A.rmR (l.word.length + r.word.length)) xs) :
    KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t' (N.rmKeyD (.node l r) xs)
      (A.rmTermsD l.word.length r.word.length xs) := by
  match xs, hxs with
  | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
    have hsel : selD [p₁, p₂, p₃, g, b, k, w, a, mi, mo] 5 = ⟨k, p₁, p₂, p₃⟩ := rfl
    simp only [rmKeyD, PhaseAction.rmTermsD, List.getD_cons_zero, List.getD_cons_succ, hsel]
    rw [dite_eq_left ha]
    by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length) ∧ k + w ≤ 3 ∧ (b = 0 → w = 0)
    · rw [ite_eq_left hv]
      have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by rw [length_word_node]; exact hv.1
      have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
      have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv.1)
      have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
      have hk' : (Sel3.mk k p₁ p₂ p₃).k = k := rfl
      exact nschemeClause_of_rangeSplit l.word r.word _ A.winBound
        (fun m' => N.rmCode l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
          (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
        (fun m' => N.rmCode r 0 (b == 1) ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
        (fun X₁ X₂ _ _ => rmCode_split hA hN l r g (b == 1) _ w ⟨a, ha⟩ mi mo A.winBound
          (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
        (N.keysAt l) (N.keysAt r) _ _
        (fun m' hm' => keysAt_getD_rm l g 1 _ _ ⟨a, ha⟩ _ _
          ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩)
        (fun m' hm' u u' => by
          have hu : 1 + u.val * Fintype.card R.Reg + u'.val < 1 + Fintype.card R.Reg * Fintype.card R.Reg := by
            have := u.isLt
            have := u'.isLt
            nlinarith
          rw [keysAt_getD_rm r _ b _ w ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, hu, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩]
          exact (lineInsert_rmCode r u u' (b == 1) _ _ ⟨a, ha⟩ _ _).symm)
        X₁ X₁' X₂ X₂' hX₁ hX₂ t t'
    · rw [ite_eq_right hv]
      have h0 : N.rmCode (.node l r) g (b == 1) ⟨k, p₁, p₂, p₃⟩ w ⟨a, ha⟩ mi mo = 0 := by
        refine rmCode_of_not fun h => hv ⟨by rw [length_word_node] at h; exact h.1, h.2.2.1, fun hb0 => ?_⟩
        exact h.2.2.2.1 (by rw [hb0]; rfl)
      rw [h0]
      exact keyClause_zero l r _ _ X₁ X₁' X₂ X₂' t t'

end Clauses

/-- **The schemes split the keys of every join on the neutral words** (Section 15): at `node l r` the
schemes `schOf` of the lengths of the two halves split the keys of the join into the keys of its two children, at the
one member. -/
theorem keysAt_schemeSplits (hA : A.Laws) (hN : N.CutLaw) (l r : ITree V.pieces) :
    NSchemeSplits A l.word r.word (N.keysAt (.node l r)) (N.keysAt l) (N.keysAt r)
      (A.schOf l.word.length r.word.length) := by
  refine ⟨?_, fun o X₁ X₁' X₂ X₂' hX₁ hX₂ t t' => ?_⟩
  · have hlen : (N.keysAt (.node l r)).length = (A.schOf l.word.length r.word.length).length := by
      unfold keysAt
      rw [length_word_node]
      simp only [PhaseAction.schOf, List.length_append, List.length_singleton, length_boxList]
    exact hlen.symm
  · have hk : N.keysAt (.node l r) = [1] ++ boxList (lineR R) (fun xs => lineIns R (xs.getD 0 0) (xs.getD 1 0)) ++
        boxList (V.testR (l.word.length + r.word.length)) (N.testKeyD (.node l r)) ++
        boxList (A.tlR (l.word.length + r.word.length)) (N.tlKeyD (.node l r)) ++
        boxList (A.rmR (l.word.length + r.word.length)) (N.rmKeyD (.node l r)) := by
      unfold keysAt
      rw [length_word_node]
    rw [hk]
    exact VerificationData.rel_getD_blocks (KeyClause l r (N.keysAt l) (N.keysAt r) X₁ X₁' X₂ X₂' t t') _ _ _ _ 1
      (gramTerms R) _ _ _ _ _ _ _ _
      (keyClause_gram l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClause_line l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClause_test hA hN l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClause_tl hA hN l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t')
      (keyClause_rm hA hN l r X₁ X₁' X₂ X₂' hX₁ hX₂ t t') (keyClause_zero l r _ _ X₁ X₁' X₂ X₂' t t') o

end NeutralWire

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
