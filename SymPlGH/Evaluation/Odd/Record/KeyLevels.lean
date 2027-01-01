module

public import SymPlGH.Evaluation.Odd.Record.KeyMembers
public import SymPlGH.Evaluation.Odd.Record.HeightTables
public import SymPlGH.Evaluation.Odd.Record.TrackSum

/-!
# The coordinate bounds of the keys of a tree of intervals, leaf by leaf

See Section 15.

A key of `u₁ u₂` that acts on chain composites as `∑_n (A_n X₁) ⋆ (B_n X₂)` has the entries
`∑_n A_n((r, a), (r₁, a')) B_n((t₀, b), (t₀, b'))` (`chainSplit_entries`, at chain composites of unit columns), so
it is a key of the sum of the levels of the parts (`keyBounded_of_chainSplit`, with `keyBounded_of_entries_level`,
the levels any positive numbers). Every key of a join of a tree of intervals splits so into keys of its children
(`tlCode_split`, `rmCode_split`, `testCode_split`, and the Gram and line keys), so with one bound for the keys of the
leaves, every key of a tree whose leaves have at most one piece is a key of the level of its number of leaves
(`keysOf_bounded`). The bound of the keys of the leaves exists for the finitely many members of a family
(`exists_leafKeys_bound`), so the keys of all members are bounded (`allKeysOf_bounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace Height

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The product of matrices with the instance of `Matrix`. -/
abbrev mmul {m k n : Type} [Fintype k] (M : Matrix m k L.K) (N : Matrix k n L.K) : Matrix m n L.K :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid M N

/-- The entries of `mmul M N` are those of the matrix product. -/
theorem mmul_apply {m k n : Type} [Fintype k] (M : Matrix m k L.K) (N : Matrix k n L.K) (i : m) (j : n) :
    mmul M N i j = ∑ l, M i l * N l j :=
  Matrix.mul_apply

/-- **A split through a window of size at most `T` gives a key of the sum of the levels** (levels any positive
numbers). -/
theorem keyBounded_of_entries_level {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀) {u₁ u₂ : List (Fin R.letters)} {σ₁ σ₂ : ℕ}
    (h₁ : 1 ≤ σ₁) (h₂ : 1 ≤ σ₂) {N : Type} [Fintype N] (hN : Fintype.card N ≤ T)
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K)
    (A : N → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (β : N → Matrix (WordIdx R.letterDim u₂) (WordIdx R.letterDim u₂) L.K)
    (hK : ∀ r a b r₁ a' b', K (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b))
      (r₁, (appendEquiv R.letterDim u₁ u₂).symm (a', b')) = ∑ n, A n (r, a) (r₁, a') * β n b b')
    (hA : ∀ n, KeyBounded D₀ B₀ T σ₁ (A n)) (hβ : ∀ n, KeyBounded D₀ B₀ T σ₂ (β n)) :
    KeyBounded D₀ B₀ T (σ₁ + σ₂) K := by
  have hpos : 0 < keyDen L D₀ σ₁ * keyDen L D₀ σ₂ * sDen (recPres L) :=
    Nat.mul_pos (Nat.mul_pos (keyDen_pos hD₀ _) (keyDen_pos hD₀ _)) (sDen_pos _)
  refine ⟨keyDen_pos hD₀ _, fun p q => ?_⟩
  obtain ⟨r, w⟩ := p
  obtain ⟨r₁, w'⟩ := q
  obtain ⟨⟨a, b⟩, rfl⟩ := (appendEquiv R.letterDim u₁ u₂).symm.surjective w
  obtain ⟨⟨a', b'⟩, rfl⟩ := (appendEquiv R.letterDim u₁ u₂).symm.surjective w'
  rw [hK]
  have hs := Presentation.CoordinateBound.finset_sum (recPres L) (Finset.univ : Finset N)
    (fun n => A n (r, a) (r₁, a') * β n b b') _ _ hpos
    (fun n _ => ((hA n).2 (r, a) (r₁, a')).mul (recPres L) ((hβ n).2 b b'))
  rw [keyDen_add h₁ h₂] at hs
  exact hs.mono_numerator (recPres L) (keyNum_add h₁ h₂ (by simpa using hN))

/-- **The entries of a key that splits on chain composites**, read at chain composites of unit columns. -/
theorem chainSplit_entries {u₁ u₂ : List (Fin R.letters)} (t₀ : R.Reg)
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K) (Wn : ℕ)
    (A : ℕ → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (B : ℕ → Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
    (h : ∀ X₁ X₂, mmul K (R.chainComp X₁ X₂) = ∑ n ∈ Finset.range Wn, R.chainComp (mmul (A n) X₁) (mmul (B n) X₂))
    (r : R.Reg) (a : WordIdx R.letterDim u₁) (b : WordIdx R.letterDim u₂) (r₁ : R.Reg)
    (a' : WordIdx R.letterDim u₁) (b' : WordIdx R.letterDim u₂) :
    K (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b)) (r₁, (appendEquiv R.letterDim u₁ u₂).symm (a', b')) =
      ∑ n ∈ Finset.range Wn, A n (r, a) (r₁, a') * B n (t₀, b) (t₀, b') := by
  classical
  let X₁ : Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × Unit) L.K :=
    Matrix.of fun p q => if p = (r₁, a') ∧ q = (t₀, ()) then 1 else 0
  let X₂ : Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × Unit) L.K :=
    Matrix.of fun p q => if p = (t₀, b') ∧ q = (t₀, ()) then 1 else 0
  have hc : R.chainComp X₁ X₂ = Matrix.of fun p q =>
      if p = (r₁, (appendEquiv R.letterDim u₁ u₂).symm (a', b')) ∧ q = (t₀, ()) then 1 else 0 := by
    ext ⟨p₁, w⟩ ⟨q₁, ⟨⟩⟩
    obtain ⟨⟨c, d⟩, rfl⟩ := (appendEquiv R.letterDim u₁ u₂).symm.surjective w
    simp only [RecordDatum.chainComp, Matrix.of_apply, Equiv.apply_symm_apply, X₁, X₂, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq, and_true]
    rw [Finset.sum_eq_single t₀ (fun t _ ht => by simp [ht]) (by simp)]
    by_cases hp : p₁ = r₁ <;> by_cases hc : c = a' <;> by_cases hd : d = b' <;> by_cases hq : q₁ = t₀ <;>
      simp [hp, hc, hd, hq]
  have e := congrFun (congrFun (h X₁ X₂) (r, (appendEquiv R.letterDim u₁ u₂).symm (a, b))) (t₀, ())
  rw [hc, mmul_apply, Finset.sum_eq_single (r₁, (appendEquiv R.letterDim u₁ u₂).symm (a', b'))
    (fun p _ hp => by simp [hp]) (by simp)] at e
  simp only [Matrix.of_apply, and_self, ite_true, mul_one] at e
  rw [e, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [RecordDatum.chainComp, Matrix.of_apply, Equiv.apply_symm_apply, mmul_apply, X₁, X₂]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => ?_) (by simp)]
  · rw [Finset.sum_eq_single (r₁, a') (fun p _ hp => by simp [hp]) (by simp),
      Finset.sum_eq_single (t₀, b') (fun p _ hp => by simp [hp]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun p _ => by simp [ht]), zero_mul]

/-- The zero matrix satisfies every key bound with a positive denominator. -/
theorem keyBounded_zero {D₀ B₀ T σ : ℕ} (hD₀ : 0 < D₀) {m n : Type} :
    KeyBounded D₀ B₀ T σ (0 : Matrix m n L.K) :=
  ⟨keyDen_pos hD₀ _, fun _ _ => (recPres L).coordinateBound_zero _ _ (keyDen_pos hD₀ _)⟩

/-- **A key that splits on chain composites through a window of size at most `T`** into keys of levels `σ₁`, `σ₂`
is a key of level `σ₁ + σ₂`. -/
theorem keyBounded_of_chainSplit {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀) {u₁ u₂ : List (Fin R.letters)} {σ₁ σ₂ : ℕ}
    (h₁ : 1 ≤ σ₁) (h₂ : 1 ≤ σ₂)
    (K : Matrix (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) (R.Reg × WordIdx R.letterDim (u₁ ++ u₂)) L.K) (Wn : ℕ)
    (hWn : Wn ≤ T) (A : ℕ → Matrix (R.Reg × WordIdx R.letterDim u₁) (R.Reg × WordIdx R.letterDim u₁) L.K)
    (B : ℕ → Matrix (R.Reg × WordIdx R.letterDim u₂) (R.Reg × WordIdx R.letterDim u₂) L.K)
    (h : ∀ X₁ X₂, mmul K (R.chainComp X₁ X₂) = ∑ n ∈ Finset.range Wn, R.chainComp (mmul (A n) X₁) (mmul (B n) X₂))
    (hA : ∀ n < Wn, KeyBounded D₀ B₀ T σ₁ (A n)) (hB : ∀ n < Wn, KeyBounded D₀ B₀ T σ₂ (B n)) :
    KeyBounded D₀ B₀ T (σ₁ + σ₂) K := by
  rcases isEmpty_or_nonempty R.Reg with hR | hne
  · exact ⟨keyDen_pos hD₀ _, fun p => isEmptyElim p.1⟩
  · obtain ⟨t₀⟩ := hne
    refine keyBounded_of_entries_level hD₀ h₁ h₂ (N := Fin Wn) (by simpa using hWn) K (fun n => A n)
      (fun n => Matrix.of fun b b' => B n (t₀, b) (t₀, b')) ?_ (fun n => hA n n.isLt)
      (fun n => ⟨keyDen_pos hD₀ _, fun b b' => (hB n n.isLt).2 (t₀, b) (t₀, b')⟩)
    intro r a b r₁ a' b'
    rw [chainSplit_entries t₀ K Wn A B h, Finset.sum_range]
    rfl

end Height

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- Every tree of intervals has at least one leaf. -/
theorem leaves_length_pos {p : ℕ} : ∀ t : ITree p, 1 ≤ t.leaves.length
  | .leaf _ => by simp [ITree.leaves]
  | .node l r => by
    have := leaves_length_pos l
    simp only [ITree.leaves, List.length_append]
    omega

end VerificationData

namespace VerShared

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- A key whose split along `A ++ B` satisfies a key bound satisfies the same bound. -/
theorem keyBounded_of_splitKey {D₀ B₀ T σ : ℕ} (A B : List (Fin V.pieces))
    {K : Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base))
      L.K} (h : KeyBounded D₀ B₀ T σ (splitKey A B K)) : KeyBounded D₀ B₀ T σ K := by
  have h' := MatBound.submatrix h (splitEquiv A B) (splitEquiv A B)
  simp only [splitKey, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at h'
  exact h'

end VerShared

namespace VerificationData
open VerShared (keyBounded_of_splitKey length_word_node splitKey splitKey_lineInsert splitKey_one)

open SymPlGH.Evaluation.Odd.Record.Height
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- A tail code with indices in their box is a key of the tree. -/
theorem tlCode_mem_keysOf (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (V.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) : V.tlCode t S o a m ∈ V.keysOf t := by
  rw [← keysOf_getD_tl t S o a m hin, List.getD_eq_getElem _ _ (by rw [length_keysOf_codeCount]; exact idxTL_lt hin)]
  exact List.getElem_mem _

/-- A removal code with indices in their box is a key of the tree. -/
theorem rmCode_mem_keysOf (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ)
    (hin : InBox (V.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    V.rmCode t g (b == 1) S w a mi mo ∈ V.keysOf t := by
  rw [← keysOf_getD_rm t g b S w a mi mo hin,
    List.getD_eq_getElem _ _ (by rw [length_keysOf_codeCount]; exact idxRM_lt hin)]
  exact List.getElem_mem _

/-- The identity is a key of every tree. -/
theorem one_mem_keysOf (t : ITree V.pieces) : (1 : Matrix _ _ L.K) ∈ V.keysOf t := by
  simp [keysOf]

/-- Every inserted line unit is a key of every tree. -/
theorem lineInsert_mem_keysOf (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    R.lineInsert (lineUnit R s s') ∈ V.keysOf t := by
  rw [← keysOf_getD_line t s s', List.getD_eq_getElem _ _ (by
    rw [length_keysOf_codeCount]; exact idxLine_lt s.isLt s'.isLt _)]
  exact List.getElem_mem _

/-- **Every key of a tree of intervals with leaves of at most one piece is a key of the level of its number of
leaves** (Theorem 15.20), when the keys of its leaves are of level `1` and the windows have at most `T` codes. -/
theorem keysOf_bounded {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀) (hT : Fintype.card R.Reg * V.winBound ≤ T)
    (hT1 : V.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ V.keysOf (.leaf U), KeyBounded D₀ B₀ T 1 K) :
    ∀ t : ITree V.pieces, ITree.SmallLeaves t → ∀ K ∈ V.keysOf t, KeyBounded D₀ B₀ T t.leaves.length K
  | .leaf U, hU, K, hK => hleaf U hU K hK
  | .node l r, ⟨hl, hr⟩, K, hK => by
    have IHl := keysOf_bounded hD₀ hT hT1 hT2 hleaf l hl
    have IHr := keysOf_bounded hD₀ hT hT1 hT2 hleaf r hr
    have hσl : 1 ≤ l.leaves.length := leaves_length_pos l
    have hσr : 1 ≤ r.leaves.length := leaves_length_pos r
    have hlev : (ITree.node l r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [ITree.leaves]
    rw [hlev]
    refine keyBounded_of_splitKey l.word r.word ?_
    simp only [keysOf, List.mem_append, List.mem_singleton, mem_boxList] at hK
    rcases hK with (((rfl | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩
    · -- the Gram key
      refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => 1) (fun _ => 1) (fun X₁ X₂ => ?_)
        (fun _ _ => IHl _ (one_mem_keysOf l)) (fun _ _ => IHr _ (one_mem_keysOf r))
      simp only [mmul, Finset.sum_range_one, Matrix.one_mul]
      exact (congrArg (fun Y => mmul Y (R.chainComp X₁ X₂)) (splitKey_one (V := V.toShared) l.word r.word)).trans
        (Matrix.one_mul _)
    · -- a line key
      match xs, hxs with
      | [s, s'], ⟨hs, hs', _⟩ =>
        have hK : lineIns R (W := WordIdx R.letterDim ((l.word ++ r.word).map V.base)) s s' =
            R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) := by
          unfold lineIns
          rw [dite_eq_left ⟨hs, hs'⟩]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        change KeyBounded D₀ B₀ T _ (splitKey l.word r.word (lineIns R (W := WordIdx R.letterDim
          ((l.word ++ r.word).map V.base)) s s'))
        rw [hK]
        refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩))
          (fun _ => 1) (fun X₁ X₂ => ?_) (fun _ _ => IHl _ (lineInsert_mem_keysOf l _ _))
          (fun _ _ => IHr _ (one_mem_keysOf r))
        simp only [mmul, splitKey_lineInsert, Finset.sum_range_one, Matrix.one_mul]
        exact RecordDatum.lineInsert_mul_chainComp _ _ _
    · -- a three-cycle test key
      match xs, hxs with
      | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
        simp only [testKeyD, List.getD_cons_zero, List.getD_cons_succ]
        rw [dite_eq_left ha]
        by_cases hv : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < l.word.length + r.word.length
        · have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length := by rw [length_word_node]; exact hv
          have hS := canon_sel3_three hp
          have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (l.word.length + r.word.length) := canon_sel3_three hv
          have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
          have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS')
          refine keyBounded_of_chainSplit hD₀ hσl hσr _ (Fintype.card R.Reg * V.winBound) hT
            (fun i => V.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i % V.winBound))
            (fun i => V.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩ (i % V.winBound)
              (i / V.winBound * Fintype.card R.Reg + i / V.winBound))
            (fun X₁ X₂ => testCode_split l r p₁ p₂ p₃ o ⟨a, ha⟩ V.winBound
              (fun _ hk => winSize_le_winBound _ hk) hp X₁ X₂) (fun i hi => IHl _ (tlCode_mem_keysOf l _ o ⟨a, ha⟩ _
                ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i (winBound_pos_of_lt hi), trivial⟩))
            (fun i hi => ?_)
          have hW := winBound_pos_of_lt hi
          have hq : i / V.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hW).mpr hi
          have h0 := winSize_le_winBound (V := V) ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i / V.winBound * Fintype.card R.Reg + i / V.winBound < V.winSize 0 ⟨a, ha⟩ := by
            simp only [winSize, pow_zero, mul_one]
            nlinarith
          exact IHr _ (rmCode_mem_keysOf r 0 0 _ 0 ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i hW,
              lt_of_lt_of_le hc h0, trivial⟩)
        · have h0 : V.testCode (.node l r) p₁ p₂ p₃ o ⟨a, ha⟩ = 0 := by
            unfold testCode
            rw [dite_eq_right_iff]
            exact fun h => absurd (by rw [length_word_node] at h; exact h.1) hv
          rw [h0]
          exact keyBounded_zero hD₀
    · -- a carried three-cycle state key
      match xs, hxs with
      | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
        have hsel : selD [p₁, p₂, p₃, k, o, a, m] 3 = ⟨k, p₁, p₂, p₃⟩ := rfl
        simp only [tlKeyD, List.getD_cons_zero, List.getD_cons_succ, hsel]
        rw [dite_eq_left ha]
        by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
        · have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by
            rw [length_word_node]; exact hv
          have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
          have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
          have hk3 := Sel3.canon_k_le hv
          exact keyBounded_of_chainSplit hD₀ hσl hσr _ V.winBound hT1
            (fun m' => V.tlCode l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
            (fun m' => V.rmCode r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) (3 - k) ⟨a, ha⟩ m' m)
            (fun X₁ X₂ => tlCode_split l r _ o ⟨a, ha⟩ m V.winBound (fun _ hk => winSize_le_winBound _ hk) hS X₁ X₂)
            (fun m' hm' => IHl _ (tlCode_mem_keysOf l _ o ⟨a, ha⟩ _
              ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩))
            (fun m' hm' => IHr _ (rmCode_mem_keysOf r 0 1 _ (3 - k) ⟨a, ha⟩ _ _
              ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, by omega, hbR.2.2.2, by omega, ha, hm', hm, trivial⟩))
        · rw [tlCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
          exact keyBounded_zero hD₀
    · -- a routing key
      match xs, hxs with
      | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
        have hsel : selD [p₁, p₂, p₃, g, b, k, w, a, mi, mo] 5 = ⟨k, p₁, p₂, p₃⟩ := rfl
        simp only [rmKeyD, List.getD_cons_zero, List.getD_cons_succ, hsel]
        rw [dite_eq_left ha]
        by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
        · have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by
            rw [length_word_node]; exact hv
          have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
          have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
          have hk3 := Sel3.canon_k_le hv
          have hkk := Sel3.kL_add_kR (nl := l.word.length) hS
          have hkS : (Sel3.mk k p₁ p₂ p₃).k = k := rfl
          by_cases hwk : k + w ≤ 3
          · exact keyBounded_of_chainSplit hD₀ hσl hσr _ V.winBound hT1
              (fun m' => V.rmCode l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
                (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
              (fun m' => V.rmCode r 0 (b == 1) ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
              (fun X₁ X₂ => rmCode_split l r g (b == 1) _ w ⟨a, ha⟩ mi mo V.winBound
                (fun _ hk => winSize_le_winBound _ hk) hS X₁ X₂)
              (fun m' hm' => IHl _ (rmCode_mem_keysOf l g 1 _ _ ⟨a, ha⟩ _ _
                ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩))
              (fun m' hm' => IHr _ (rmCode_mem_keysOf r 0 b _ w ⟨a, ha⟩ _ _
                ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩))
          · rw [rmCode_of_not (fun h => hwk (by simpa using h.2.2.1))]
            exact keyBounded_zero hD₀
        · rw [rmCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
          exact keyBounded_zero hD₀

section Members

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)

include eι in
/-- **One coordinate bound for the keys of all leaves of at most one piece at all members** (the leaf words are the
empty word and the words of one piece, the members finitely many). -/
theorem exists_leafKeys_bound : ∃ D₀ B₀ : ℕ, 0 < D₀ ∧ ∀ (i : Fam.ι) (U : List (Fin V.pieces)), U.length ≤ 1 →
    ∀ K ∈ (V.memberOf Fam i).keysOf (.leaf U), MatBound (recPres L) D₀ B₀ K := by
  classical
  have : Fintype Fam.ι := Fintype.ofEquiv (Fin M) eι.symm
  let Idx := Σ io : Fam.ι × Option (Fin V.pieces),
    Fin ((V.memberOf Fam io.1).keysOf (.leaf io.2.toList)).length ×
      (R.Reg × WordIdx R.letterDim (io.2.toList.map V.base)) × (R.Reg × WordIdx R.letterDim (io.2.toList.map V.base))
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L) fun x : Idx =>
    ((V.memberOf Fam x.1.1).keysOf (.leaf x.1.2.toList)).get x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun i U hU K hK => ⟨hD, fun p q => ?_⟩⟩
  obtain ⟨o, rfl⟩ : ∃ o : Option (Fin V.pieces), U = o.toList := by
    match U, hU with
    | [], _ => exact ⟨none, rfl⟩
    | [a], _ => exact ⟨some a, rfl⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hK
  exact h ⟨(i, o), k, p, q⟩

/-- **Every key of all members at a tree of intervals with leaves of at most one piece is a key of the level of its
number of leaves.** -/
theorem allKeysOf_bounded {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀) (hT : Fintype.card R.Reg * V.winBound ≤ T)
    (hT1 : V.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ (i : Fam.ι) (U : List (Fin V.pieces)), U.length ≤ 1 →
      ∀ K ∈ (V.memberOf Fam i).keysOf (.leaf U), MatBound (recPres L) D₀ B₀ K)
    (t : ITree V.pieces) (ht : ITree.SmallLeaves t) :
    ∀ X ∈ V.allKeysOf Fam eι t, KeyBounded D₀ B₀ T t.leaves.length X := by
  intro X hX
  simp only [allKeysOf, List.mem_flatMap, List.mem_range] at hX
  obtain ⟨m, hm, hX⟩ := hX
  rw [dite_eq_left hm] at hX
  exact (V.memberOf Fam (eι.symm ⟨m, hm⟩)).keysOf_bounded hD₀ hT hT1 hT2
    (fun U hU K hK => keyBounded_leaf (hleaf _ U hU K hK)) t ht X hX

end Members

end VerificationData

end SymPlGH.Evaluation.Odd.Record
