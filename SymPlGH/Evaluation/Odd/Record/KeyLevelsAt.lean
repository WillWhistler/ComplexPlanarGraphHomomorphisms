module

public import SymPlGH.Evaluation.Odd.Record.CombStaticKeysAt
public import SymPlGH.Evaluation.Odd.Record.KeyLevels
public import SymPlGH.Evaluation.Odd.Record.FamilyCodesAt

/-!
# The coordinate bounds of the keys of a tree of intervals at the members of a family

See Section 15.

At a join read at the member `i` whose left word reaches `j`, every key of the join splits on chain composites into
keys of the left child at `i` and of the right child at `j` (`tlCodeAt_split`, `rmCodeAt_split`, `testCodeAt_split`,
and the Gram and line keys), so with one bound for the keys of the leaves at all members, every key at a member of a
tree whose leaves have at most one piece, along which the transport from the member is defined, is a key of the level
of its number of leaves (`keysAt_bounded`). The bound of the keys of the leaves exists for the finitely many members of
a family (`exists_leafKeysAt_bound`, `keysAt_bounded_of_leaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum JoinProg
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerificationData (Sel3 selD lineR lineIns idxLine canon_inBox canon_sel3_three leaves_length_pos)
open VerShared (splitKey_one splitKey_lineInsert length_word_node keyBounded_of_splitKey)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (KeyBounded MatBound keyBounded_leaf keyBounded_zero
  keyBounded_of_chainSplit exists_coordinateBound_fintype)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A}

/-! ## The keys of a node by their codes -/

/-- A tail code at the member `i` with indices in their box is a key of the tree at `i`. -/
theorem tlCodeAt_mem_keysAt (i : F.ι) (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (A.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) :
    Wa.tlCodeAt F i t S o a m ∈ Wa.keysAt F i t := by
  have hlt : A.idxTL t.word.length S o a m < (Wa.keysAt F i t).length := by
    rw [length_keysAt_codeCount]
    exact PhaseAction.idxTL_lt hin
  rw [← keysAt_getD_tl (Wa := Wa) (F := F) i t S o a m hin, List.getD_eq_getElem (Wa.keysAt F i t) 0 hlt]
  exact List.getElem_mem hlt

/-- A removal code at the member `i` with indices in their box is a key of the tree at `i`. -/
theorem rmCodeAt_mem_keysAt (i : F.ι) (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces)
    (mi mo : ℕ) (hin : InBox (A.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    Wa.rmCodeAt F i t g (b == 1) S w a mi mo ∈ Wa.keysAt F i t := by
  have hlt : A.idxRM t.word.length g b S w a mi mo < (Wa.keysAt F i t).length := by
    rw [length_keysAt_codeCount]
    exact PhaseAction.idxRM_lt hin
  rw [← keysAt_getD_rm (Wa := Wa) (F := F) i t g b S w a mi mo hin, List.getD_eq_getElem (Wa.keysAt F i t) 0 hlt]
  exact List.getElem_mem hlt

/-- The identity is a key of every tree at every member. -/
theorem one_mem_keysAt (i : F.ι) (t : ITree V.pieces) : (1 : Matrix _ _ L.K) ∈ Wa.keysAt F i t := by
  simp [keysAt]

/-- Every inserted line unit is a key of every tree at every member. -/
theorem lineInsert_mem_keysAt (i : F.ι) (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    R.lineInsert (lineUnit R s s') ∈ Wa.keysAt F i t := by
  have hlt : idxLine R s.val s'.val < (Wa.keysAt F i t).length := by
    rw [length_keysAt_codeCount]
    exact PhaseAction.idxLine_lt (A := A) s.isLt s'.isLt _
  rw [← keysAt_getD_line (Wa := Wa) (F := F) i t s s', List.getD_eq_getElem (Wa.keysAt F i t) 0 hlt]
  exact List.getElem_mem hlt

/-! ## The bounds of the keys -/

/-- **Every key at a member of a tree of intervals with leaves of at most one piece is a key of the level of its
number of leaves** (Theorem 15.20 and Lemma 15.17), when the transport from the member is defined
along the word of the tree,
the keys of the leaves at all members are of level `1` and the windows have at most `T` codes. -/
theorem keysAt_bounded (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀)
    (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 → ∀ K ∈ Wa.keysAt F i (.leaf U),
      KeyBounded D₀ B₀ T 1 K) :
    ∀ (t : ITree V.pieces) (i : F.ι), ITree.SmallLeaves t → (F.trm i t.word).isSome →
      ∀ K ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ T t.leaves.length K
  | .leaf U, i, hU, _, K, hK => hleaf i U hU K hK
  | .node l r, i, ⟨hl, hr⟩, hsome, K, hK => by
    have hsome' : (F.trm i (l.word ++ r.word)).isSome := hsome
    have htr := PhaseFamily.trm_left_of_isSome hF i l.word r.word hsome'
    have hrs := PhaseFamily.trm_right_of_isSome hF i l.word r.word hsome'
    have IHl := keysAt_bounded hA hF hW hC hD₀ hT hT1 hT2 hleaf l i hl (by rw [htr]; rfl)
    have IHr := keysAt_bounded hA hF hW hC hD₀ hT hT1 hT2 hleaf r (F.nextMember i l.word) hr hrs
    have hσl : 1 ≤ l.leaves.length := leaves_length_pos l
    have hσr : 1 ≤ r.leaves.length := leaves_length_pos r
    have hlev : (ITree.node l r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [ITree.leaves]
    rw [hlev]
    refine keyBounded_of_splitKey l.word r.word ?_
    simp only [keysAt, List.mem_append, List.mem_singleton, mem_boxList] at hK
    rcases hK with (((rfl | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩
    · -- the Gram key
      refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => 1) (fun _ => 1) (fun X₁ X₂ => ?_)
        (fun _ _ => IHl _ (one_mem_keysAt i l)) (fun _ _ => IHr _ (one_mem_keysAt _ r))
      simp only [Height.mmul, Finset.sum_range_one, Matrix.one_mul]
      exact (congrArg (fun Y => Height.mmul Y (R.chainComp X₁ X₂)) (splitKey_one (V := V) l.word r.word)).trans
        (Matrix.one_mul _)
    · -- a line key
      match xs, hxs with
      | [s, s'], ⟨hs, hs', _⟩ =>
        have hK : lineIns R (W := WordIdx R.letterDim ((l.word ++ r.word).map V.base)) s s' =
            R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) := by
          unfold lineIns
          rw [dite_eq_left ⟨hs, hs'⟩]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        change KeyBounded D₀ B₀ T _ (VerShared.splitKey l.word r.word (lineIns R (W := WordIdx R.letterDim
          ((l.word ++ r.word).map V.base)) s s'))
        rw [hK]
        refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩))
          (fun _ => 1) (fun X₁ X₂ => ?_) (fun _ _ => IHl _ (lineInsert_mem_keysAt i l _ _))
          (fun _ _ => IHr _ (one_mem_keysAt _ r))
        simp only [Height.mmul, splitKey_lineInsert, Finset.sum_range_one, Matrix.one_mul]
        exact RecordDatum.lineInsert_mul_chainComp _ _ _
    · -- a three-cycle test key
      match xs, hxs with
      | [p₁, p₂, p₃, o, a], ⟨_, _, _, ho, ha, _⟩ =>
        simp only [testKeyDAt, List.getD_cons_zero, List.getD_cons_succ]
        rw [dite_eq_left ha]
        by_cases hv : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < l.word.length + r.word.length
        · have hp : p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < (ITree.node l r).word.length := by rw [length_word_node]; exact hv
          have hS := canon_sel3_three hp
          have hS' : (Sel3.mk 3 p₁ p₂ p₃).Canon (l.word.length + r.word.length) := canon_sel3_three hv
          have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
          have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hS')
          refine keyBounded_of_chainSplit hD₀ hσl hσr _ (Fintype.card R.Reg * A.winBound) hT
            (fun i' => Wa.tlCodeAt F i l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i' % A.winBound))
            (fun i' => Wa.rmCodeAt F (F.nextMember i l.word) r 0 false
              ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩ (i' % A.winBound)
              (i' / A.winBound * Fintype.card R.Reg + i' / A.winBound))
            (fun X₁ X₂ => testCodeAt_split hA hF hW hC l r htr p₁ p₂ p₃ o ⟨a, ha⟩ A.winBound
              (fun _ hk => A.winSize_le_winBound _ hk) hp X₁ X₂)
            (fun i' hi => IHl _ (tlCodeAt_mem_keysAt i l _ o ⟨a, ha⟩ _
              ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i' (A.winBound_pos_of_lt hi), trivial⟩))
            (fun i' hi => ?_)
          have hWb := A.winBound_pos_of_lt hi
          have hq : i' / A.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hWb).mpr hi
          have h0 := A.winSize_le_winBound ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i' / A.winBound * Fintype.card R.Reg + i' / A.winBound < A.winSize 0 ⟨a, ha⟩ := by
            simp only [PhaseAction.winSize, pow_zero, mul_one]
            nlinarith
          exact IHr _ (rmCodeAt_mem_keysAt _ r 0 0 _ 0 ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i' hWb,
              lt_of_lt_of_le hc h0, trivial⟩)
        · have h0 : testCodeAt F i (.node l r) p₁ p₂ p₃ o ⟨a, ha⟩ = 0 := by
            unfold testCodeAt
            exact ite_eq_right (fun h => hv (by rw [length_word_node] at h; exact h.1))
          rw [h0]
          exact keyBounded_zero hD₀
    · -- a carried three-cycle state key
      match xs, hxs with
      | [p₁, p₂, p₃, k, o, a, m], ⟨_, _, _, _, ho, ha, hm, _⟩ =>
        have hsel : selD [p₁, p₂, p₃, k, o, a, m] 3 = ⟨k, p₁, p₂, p₃⟩ := rfl
        simp only [tlKeyDAt, List.getD_cons_zero, List.getD_cons_succ, hsel]
        rw [dite_eq_left ha]
        by_cases hv : (Sel3.mk k p₁ p₂ p₃).Canon (l.word.length + r.word.length)
        · have hS : (Sel3.mk k p₁ p₂ p₃).Canon (ITree.node l r).word.length := by
            rw [length_word_node]; exact hv
          have hbL := canon_inBox (Sel3.canon_splitL (nl := l.word.length) hS)
          have hbR := canon_inBox (Sel3.canon_splitR (nl := l.word.length) (nr := r.word.length) hv)
          have hk3 := Sel3.canon_k_le hv
          exact keyBounded_of_chainSplit hD₀ hσl hσr _ A.winBound hT1
            (fun m' => Wa.tlCodeAt F i l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
            (fun m' => Wa.rmCodeAt F (F.nextMember i l.word) r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length)
              (3 - k) ⟨a, ha⟩ m' m)
            (fun X₁ X₂ => tlCodeAt_split hA hF hW hC l r htr _ o ⟨a, ha⟩ m A.winBound
              (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
            (fun m' hm' => IHl _ (tlCodeAt_mem_keysAt i l _ o ⟨a, ha⟩ _
              ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩))
            (fun m' hm' => IHr _ (rmCodeAt_mem_keysAt _ r 0 1 _ (3 - k) ⟨a, ha⟩ _ _
              ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, by omega, hbR.2.2.2, by omega, ha, hm', hm, trivial⟩))
        · rw [tlCodeAt_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
          exact keyBounded_zero hD₀
    · -- a routing key
      match xs, hxs with
      | [p₁, p₂, p₃, g, b, k, w, a, mi, mo], ⟨_, _, _, hg, hb, _, hw, ha, hmi, hmo, _⟩ =>
        have hsel : selD [p₁, p₂, p₃, g, b, k, w, a, mi, mo] 5 = ⟨k, p₁, p₂, p₃⟩ := rfl
        simp only [rmKeyDAt, List.getD_cons_zero, List.getD_cons_succ, hsel]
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
          · exact keyBounded_of_chainSplit hD₀ hσl hσr _ A.winBound hT1
              (fun m' => Wa.rmCodeAt F i l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
                (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
              (fun m' => Wa.rmCodeAt F (F.nextMember i l.word) r 0 (b == 1)
                ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
              (fun X₁ X₂ => rmCodeAt_split hA hF hW hC l r htr g (b == 1) _ w ⟨a, ha⟩ mi mo A.winBound
                (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
              (fun m' hm' => IHl _ (rmCodeAt_mem_keysAt i l g 1 _ _ ⟨a, ha⟩ _ _
                ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩))
              (fun m' hm' => IHr _ (rmCodeAt_mem_keysAt _ r 0 b _ w ⟨a, ha⟩ _ _
                ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩))
          · rw [rmCodeAt_of_not (fun h => hwk (by simpa using h.2.2.1))]
            exact keyBounded_zero hD₀
        · rw [rmCodeAt_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
          exact keyBounded_zero hD₀

/-! ## The keys of the leaves at the finitely many members -/

section Members

variable (Wa F) {M : ℕ} (eι : F.ι ≃ Fin M)

include eι in
/-- **One coordinate bound for the keys of all leaves of at most one piece at all members** (the leaf words are the
empty word and the words of one piece, the members finitely many). -/
theorem exists_leafKeysAt_bound : ∃ D₀ B₀ : ℕ, 0 < D₀ ∧ ∀ (i : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 →
    ∀ K ∈ Wa.keysAt F i (.leaf U), MatBound (recPres L) D₀ B₀ K := by
  classical
  have : Fintype F.ι := Fintype.ofEquiv (Fin M) eι.symm
  let Idx := Σ io : F.ι × Option (Fin V.pieces),
    Fin (Wa.keysAt F io.1 (.leaf io.2.toList)).length ×
      (R.Reg × WordIdx R.letterDim (io.2.toList.map V.base)) × (R.Reg × WordIdx R.letterDim (io.2.toList.map V.base))
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L) fun x : Idx =>
    (Wa.keysAt F x.1.1 (.leaf x.1.2.toList)).get x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun i U hU K hK => ⟨hD, fun p q => ?_⟩⟩
  obtain ⟨o, rfl⟩ : ∃ o : Option (Fin V.pieces), U = o.toList := by
    match U, hU with
    | [], _ => exact ⟨none, rfl⟩
    | [a], _ => exact ⟨some a, rfl⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hK
  exact h ⟨(i, o), k, p, q⟩

variable {Wa F}

/-- **Every key at a member of a tree of intervals with leaves of at most one piece is a key of the level of its
number of leaves**, from one coordinate bound of the keys of the leaves at all members. -/
theorem keysAt_bounded_of_leaf (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {D₀ B₀ T : ℕ}
    (hD₀ : 0 < D₀) (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ (i : F.ι) (U : List (Fin V.pieces)), U.length ≤ 1 → ∀ K ∈ Wa.keysAt F i (.leaf U),
      MatBound (recPres L) D₀ B₀ K)
    (t : ITree V.pieces) (i : F.ι) (ht : ITree.SmallLeaves t) (hsome : (F.trm i t.word).isSome) :
    ∀ K ∈ Wa.keysAt F i t, KeyBounded D₀ B₀ T t.leaves.length K :=
  keysAt_bounded hA hF hW hC hD₀ hT hT1 hT2 (fun i U hU K hK => keyBounded_leaf (hleaf i U hU K hK)) t i ht hsome

end Members

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
