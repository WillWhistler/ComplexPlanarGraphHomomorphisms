module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeyListsAt
public import SymPlGH.Evaluation.Odd.Record.KeyLevels

/-!
# The coordinate bounds of the keys of a tree of intervals on the neutral words at a member

See Section 15.

At a join every key of the join on its neutral word splits on chain composites into keys of its two children
(`tlCode_split`, `rmCode_split`, `testCode_split`, and the Gram and line keys), so with one bound for the keys of the
leaves, every key of a tree whose leaves have at most one piece is a key of the level of its number of leaves
(`NeutralWire.keysAt_bounded`). The bound of the keys of the leaves exists for the finitely many leaves of at most one
piece (`NeutralWire.exists_leafKeysAt_bound`, `NeutralWire.keysAt_bounded_of_leaf`).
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

namespace PhaseComp

namespace NeutralWire

open VerificationData (Sel3 selD lineR lineIns idxLine canon_inBox canon_sel3_three leaves_length_pos)
open VerShared (length_word_node)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (KeyBounded MatBound keyBounded_leaf keyBounded_zero
  keyBounded_of_chainSplit exists_coordinateBound_fintype)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {N : C.NeutralWire}

/-- **A key of the neutral word of `K₁ ++ K₂` bounded in split coordinates is bounded.** -/
theorem keyBounded_of_nsplitKey {D₀ B₀ T σ : ℕ} (K₁ K₂ : List (Fin V.pieces))
    {K : Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K}
    (h : KeyBounded D₀ B₀ T σ (nsplitKey A K₁ K₂ K)) : KeyBounded D₀ B₀ T σ K := by
  have h' := MatBound.submatrix h (nsplitEquiv A K₁ K₂) (nsplitEquiv A K₁ K₂)
  simp only [nsplitKey, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at h'
  exact h'

/-! ## The keys of a node by their codes -/

/-- Every three-letter table code in its index box is a key of the node. -/
theorem tlCode_mem_keysAt (t : ITree V.pieces) (S : Sel3) (o : ℕ) (a : Fin V.pieces) (m : ℕ)
    (hin : InBox (A.tlR t.word.length) [S.p₁, S.p₂, S.p₃, S.k, o, a.val, m]) :
    N.tlCode t S o a m ∈ N.keysAt t := by
  have hlt : A.idxTL t.word.length S o a m < (N.keysAt t).length := by
    rw [length_keysAt]
    exact PhaseAction.idxTL_lt hin
  rw [← keysAt_getD_tl (N := N) t S o a m hin, List.getD_eq_getElem (N.keysAt t) 0 hlt]
  exact List.getElem_mem hlt

/-- Every remainder code in its index box is a key of the node. -/
theorem rmCode_mem_keysAt (t : ITree V.pieces) (g b : ℕ) (S : Sel3) (w : ℕ) (a : Fin V.pieces) (mi mo : ℕ)
    (hin : InBox (A.rmR t.word.length) [S.p₁, S.p₂, S.p₃, g, b, S.k, w, a.val, mi, mo]) :
    N.rmCode t g (b == 1) S w a mi mo ∈ N.keysAt t := by
  have hlt : A.idxRM t.word.length g b S w a mi mo < (N.keysAt t).length := by
    rw [length_keysAt]
    exact PhaseAction.idxRM_lt hin
  rw [← keysAt_getD_rm (N := N) t g b S w a mi mo hin, List.getD_eq_getElem (N.keysAt t) 0 hlt]
  exact List.getElem_mem hlt

/-- The identity is a key of every node. -/
theorem one_mem_keysAt (t : ITree V.pieces) : (1 : Matrix _ _ L.K) ∈ N.keysAt t := by
  simp [keysAt]

/-- Every line insertion of a matrix unit of the register is a key of every node. -/
theorem lineInsert_mem_keysAt (t : ITree V.pieces) (s s' : Fin (Fintype.card R.Reg)) :
    R.lineInsert (lineUnit R s s') ∈ N.keysAt t := by
  have hlt : idxLine R s.val s'.val < (N.keysAt t).length := by
    rw [length_keysAt]
    exact PhaseAction.idxLine_lt (A := A) s.isLt s'.isLt _
  rw [← keysAt_getD_line (N := N) t s s', List.getD_eq_getElem (N.keysAt t) 0 hlt]
  exact List.getElem_mem hlt

/-! ## The bounds of the keys -/

/-- **Every key of a tree of intervals with leaves of at most one piece on its neutral word is a key of the level of
its number of leaves** (Theorem 15.20), when the keys of the leaves are of level `1` and the windows have at most `T`
codes. -/
theorem keysAt_bounded (hA : A.Laws) (hN : N.CutLaw) {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀)
    (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ N.keysAt (.leaf U), KeyBounded D₀ B₀ T 1 K) :
    ∀ t : ITree V.pieces, ITree.SmallLeaves t → ∀ K ∈ N.keysAt t, KeyBounded D₀ B₀ T t.leaves.length K
  | .leaf U, hU, K, hK => hleaf U hU K hK
  | .node l r, ⟨hl, hr⟩, K, hK => by
    have IHl := keysAt_bounded hA hN hD₀ hT hT1 hT2 hleaf l hl
    have IHr := keysAt_bounded hA hN hD₀ hT hT1 hT2 hleaf r hr
    have hσl : 1 ≤ l.leaves.length := leaves_length_pos l
    have hσr : 1 ≤ r.leaves.length := leaves_length_pos r
    have hlev : (ITree.node l r).leaves.length = l.leaves.length + r.leaves.length := by
      simp [ITree.leaves]
    rw [hlev]
    refine keyBounded_of_nsplitKey l.word r.word ?_
    simp only [keysAt, List.mem_append, List.mem_singleton, mem_boxList] at hK
    rcases hK with (((rfl | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩) | ⟨xs, hxs, rfl⟩
    · -- the Gram key
      refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => 1) (fun _ => 1) (fun X₁ X₂ => ?_)
        (fun _ _ => IHl _ (one_mem_keysAt l)) (fun _ _ => IHr _ (one_mem_keysAt r))
      simp only [Height.mmul, Finset.sum_range_one, Matrix.one_mul]
      exact (congrArg (fun Y => Height.mmul Y (R.chainComp X₁ X₂)) (nsplitKey_one (A := A) l.word r.word)).trans
        (Matrix.one_mul _)
    · -- a line key
      match xs, hxs with
      | [s, s'], ⟨hs, hs', _⟩ =>
        have hK : lineIns R (W := WordIdx R.letterDim (A.nw (l.word ++ r.word))) s s' =
            R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩) := by
          unfold lineIns
          rw [dite_eq_left ⟨hs, hs'⟩]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        change KeyBounded D₀ B₀ T _ (nsplitKey A l.word r.word (lineIns R (W := WordIdx R.letterDim
          (A.nw (l.word ++ r.word))) s s'))
        rw [hK]
        refine keyBounded_of_chainSplit hD₀ hσl hσr _ 1 hT2 (fun _ => R.lineInsert (lineUnit R ⟨s, hs⟩ ⟨s', hs'⟩))
          (fun _ => 1) (fun X₁ X₂ => ?_) (fun _ _ => IHl _ (lineInsert_mem_keysAt l _ _))
          (fun _ _ => IHr _ (one_mem_keysAt r))
        simp only [Height.mmul, nsplitKey_lineInsert, Finset.sum_range_one, Matrix.one_mul]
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
          refine keyBounded_of_chainSplit hD₀ hσl hσr _ (Fintype.card R.Reg * A.winBound) hT
            (fun i' => N.tlCode l ((Sel3.mk 3 p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ (i' % A.winBound))
            (fun i' => N.rmCode r 0 false ((Sel3.mk 3 p₁ p₂ p₃).splitR l.word.length) 0 ⟨a, ha⟩ (i' % A.winBound)
              (i' / A.winBound * Fintype.card R.Reg + i' / A.winBound))
            (fun X₁ X₂ => testCode_split hA hN l r p₁ p₂ p₃ o ⟨a, ha⟩ A.winBound
              (fun _ hk => A.winSize_le_winBound _ hk) hp X₁ X₂)
            (fun i' hi => IHl _ (tlCode_mem_keysAt l _ o ⟨a, ha⟩ _
              ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, Nat.mod_lt i' (A.winBound_pos_of_lt hi), trivial⟩))
            (fun i' hi => ?_)
          have hWb := A.winBound_pos_of_lt hi
          have hq : i' / A.winBound < Fintype.card R.Reg := (Nat.div_lt_iff_lt_mul hWb).mpr hi
          have h0 := A.winSize_le_winBound ⟨a, ha⟩ (k := 0) (by omega)
          have hc : i' / A.winBound * Fintype.card R.Reg + i' / A.winBound < A.winSize 0 ⟨a, ha⟩ := by
            simp only [PhaseAction.winSize, pow_zero, mul_one]
            nlinarith
          exact IHr _ (rmCode_mem_keysAt r 0 0 _ 0 ⟨a, ha⟩ _ _
            ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, by omega, hbR.2.2.2, by omega, ha, Nat.mod_lt i' hWb,
              lt_of_lt_of_le hc h0, trivial⟩)
        · rw [testCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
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
          exact keyBounded_of_chainSplit hD₀ hσl hσr _ A.winBound hT1
            (fun m' => N.tlCode l ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length) o ⟨a, ha⟩ m')
            (fun m' => N.rmCode r 0 true ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) (3 - k) ⟨a, ha⟩ m' m)
            (fun X₁ X₂ => tlCode_split hA hN l r _ o ⟨a, ha⟩ m A.winBound
              (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
            (fun m' hm' => IHl _ (tlCode_mem_keysAt l _ o ⟨a, ha⟩ _
              ⟨hbL.1, hbL.2.1, hbL.2.2.1, hbL.2.2.2, ho, ha, hm', trivial⟩))
            (fun m' hm' => IHr _ (rmCode_mem_keysAt r 0 1 _ (3 - k) ⟨a, ha⟩ _ _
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
          · exact keyBounded_of_chainSplit hD₀ hσl hσr _ A.winBound hT1
              (fun m' => N.rmCode l g true ((Sel3.mk k p₁ p₂ p₃).splitL l.word.length)
                (((Sel3.mk k p₁ p₂ p₃).splitR l.word.length).k + w) ⟨a, ha⟩ mi m')
              (fun m' => N.rmCode r 0 (b == 1) ((Sel3.mk k p₁ p₂ p₃).splitR l.word.length) w ⟨a, ha⟩ m' mo)
              (fun X₁ X₂ => rmCode_split hA hN l r g (b == 1) _ w ⟨a, ha⟩ mi mo A.winBound
                (fun _ hk => A.winSize_le_winBound _ hk) hS X₁ X₂)
              (fun m' hm' => IHl _ (rmCode_mem_keysAt l g 1 _ _ ⟨a, ha⟩ _ _
                ⟨hbL.1, hbL.2.1, hbL.2.2.1, hg, by omega, hbL.2.2.2, by omega, ha, hmi, hm', trivial⟩))
              (fun m' hm' => IHr _ (rmCode_mem_keysAt r 0 b _ w ⟨a, ha⟩ _ _
                ⟨hbR.1, hbR.2.1, hbR.2.2.1, by omega, hb, hbR.2.2.2, hw, ha, hm', hmo, trivial⟩))
          · rw [rmCode_of_not (fun h => hwk (by simpa using h.2.2.1))]
            exact keyBounded_zero hD₀
        · rw [rmCode_of_not (fun h => hv (by rw [length_word_node] at h; exact h.1))]
          exact keyBounded_zero hD₀

/-! ## The keys of the leaves -/

variable (N) in
/-- **One coordinate bound for the keys of all leaves of at most one piece** on their neutral words (the leaf words
are the empty word and the words of one piece). -/
theorem exists_leafKeysAt_bound : ∃ D₀ B₀ : ℕ, 0 < D₀ ∧ ∀ U : List (Fin V.pieces), U.length ≤ 1 →
    ∀ K ∈ N.keysAt (.leaf U), MatBound (recPres L) D₀ B₀ K := by
  classical
  let Idx := Σ o : Option (Fin V.pieces),
    Fin (N.keysAt (.leaf o.toList)).length ×
      (R.Reg × WordIdx R.letterDim (A.nw o.toList)) × (R.Reg × WordIdx R.letterDim (A.nw o.toList))
  obtain ⟨D, B, hD, h⟩ := exists_coordinateBound_fintype (P := recPres L) fun x : Idx =>
    (N.keysAt (.leaf x.1.toList)).get x.2.1 x.2.2.1 x.2.2.2
  refine ⟨D, B, hD, fun U hU K hK => ⟨hD, fun p q => ?_⟩⟩
  obtain ⟨o, rfl⟩ : ∃ o : Option (Fin V.pieces), U = o.toList := by
    match U, hU with
    | [], _ => exact ⟨none, rfl⟩
    | [a], _ => exact ⟨some a, rfl⟩
  obtain ⟨k, rfl⟩ := List.get_of_mem hK
  exact h ⟨o, k, p, q⟩

/-- **Every key of a tree of intervals with leaves of at most one piece on its neutral word is a key of the level of
its number of leaves**, from one coordinate bound of the keys of the leaves. -/
theorem keysAt_bounded_of_leaf (hA : A.Laws) (hN : N.CutLaw) {D₀ B₀ T : ℕ} (hD₀ : 0 < D₀)
    (hT : Fintype.card R.Reg * A.winBound ≤ T) (hT1 : A.winBound ≤ T) (hT2 : 1 ≤ T)
    (hleaf : ∀ U : List (Fin V.pieces), U.length ≤ 1 → ∀ K ∈ N.keysAt (.leaf U), MatBound (recPres L) D₀ B₀ K)
    (t : ITree V.pieces) (ht : ITree.SmallLeaves t) : ∀ K ∈ N.keysAt t, KeyBounded D₀ B₀ T t.leaves.length K :=
  keysAt_bounded hA hN hD₀ hT hT1 hT2 (fun U hU K hK => keyBounded_leaf (hleaf U hU K hK)) t ht

end NeutralWire

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
