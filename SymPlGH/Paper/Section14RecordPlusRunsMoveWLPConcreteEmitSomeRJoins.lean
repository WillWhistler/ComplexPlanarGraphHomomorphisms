module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOuterL

/-!
# The joins of the emitted vector on the right side of the hub (Lemma 14.11, (B2), (B5); Lemma 14.40)

The emitted vector with another wire, the cup of the dual of the exposed wire on the left of the gathering map of
the other wire (the hub on the right side), is the expression `G ; ((cup ⊗ H) ; (I ⊗ J))`: the base vector `G` of
the other wire, the cup of the dual of the exposed wire, the gathering map `H` of the other wire alone, the identity
`I` of the dual of the exposed wire and the aligned map `J`. Its joins (`emitR_joins`) are the joins of `G`, of `H`
and of `J`, each output of `G` with the input of `H` at its place, the first half of the cup with the letters of `I`,
the second half of the cup, reversed, with the first source letters of `J`, and each output of `H` with the source
letter of `J` at its place after those.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- The emitted vector on the right side of the hub. -/
abbrev emitRE (G H J : CExpr P.R.signature) (pc pd : ℕ × Bool) : CExpr P.R.signature :=
  .comp G (.comp (.tensor (.cup pc) H) (.tensor (.identity pd) J))

theorem getElem?_map_shiftLB_inv {l : List ((ℕ × ℕ) × Bool)} {o k : ℕ} {y : ℕ × ℕ} {b : Bool}
    (h : (l.map (shiftLB o))[k]? = some (y, b)) : ∃ y', l[k]? = some (y', b) ∧ y = shiftL o y' := by
  rw [List.getElem?_map] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; cases h
  | some vb =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨vb.1, rfl, rfl⟩

theorem length_lettersAt' (o m : ℕ) (b : Bool) : (lettersAt o m b).length = m := by simp [lettersAt]

section Shapes

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool} {m : ℕ}

theorem emitR_tgtQ (hc : (portWordAt W pc).length = m) :
    runTgt W (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H) 0 =
      (lettersAt 0 m false ++ (lettersAt 0 m true).reverse) ++ (runTgt W H 0).map (shiftLB 1) := by
  show runTgt W (CExpr.cup pc) 0 ++ runTgt W H (0 + leafCount (CExpr.cup (S := P.R.signature) pc)) = _
  rw [show leafCount (CExpr.cup (S := P.R.signature) pc) = 1 from rfl, runTgt_zero_add]
  simp only [runTgt, hc]

theorem emitR_srcT (hd : (portWordAt W pd).length = m) :
    runSrc W (CExpr.tensor (CExpr.identity (S := P.R.signature) pd) J) 0 =
      lettersAt 0 m false ++ (runSrc W J 0).map (shiftLB 1) := by
  show runSrc W (CExpr.identity pd) 0 ++ runSrc W J (0 + leafCount (CExpr.identity (S := P.R.signature) pd)) = _
  rw [show leafCount (CExpr.identity (S := P.R.signature) pd) = 1 from rfl, runSrc_zero_add]
  simp only [runSrc, hd]

theorem emitR_srcQT : runSrc W (CExpr.comp (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H)
    (CExpr.tensor (CExpr.identity pd) J)) 0 = (runSrc W H 0).map (shiftLB 1) := by
  show runSrc W (CExpr.cup pc) 0 ++ runSrc W H (0 + leafCount (CExpr.cup (S := P.R.signature) pc)) = _
  rw [show leafCount (CExpr.cup (S := P.R.signature) pc) = 1 from rfl, runSrc_zero_add]
  rfl

end Shapes

section Joins

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool} {ma m : ℕ} {oG cG oH cH : ℕ → ℕ}
  (hG : GatherShape W G 0 ma oG cG) (hH : GatherShape W H ma ma oH cH)
  (hc : (portWordAt W pc).length = m) (hd : (portWordAt W pd).length = m)
  (hJ : (runSrc W J 0).length = m + ma)

include hH hc hd hJ in
/-- **The joins of the emitted vector on the right side** (see the head of the file). -/
theorem emitR_joins {x y : ℕ × ℕ} (h : JoinsAt W (emitRE G H J pc pd) 0 x y) :
    (x.1 < leafCount G ∧ y.1 < leafCount G ∧ JoinsAt W G 0 x y) ∨
    (leafCount G + 1 ≤ x.1 ∧ x.1 < leafCount G + 1 + leafCount H ∧ leafCount G + 1 ≤ y.1 ∧
      y.1 < leafCount G + 1 + leafCount H ∧
      JoinsAt W H 0 (unshiftL (leafCount G + 1) x) (unshiftL (leafCount G + 1) y)) ∨
    (∃ j < ma, x = tgtLetter W G j ∧ y = (leafCount G + 1 + j, 0)) ∨
    (leafCount G + leafCount H + 2 ≤ x.1 ∧ leafCount G + leafCount H + 2 ≤ y.1 ∧
      JoinsAt W J 0 (unshiftL (leafCount G + leafCount H + 2) x) (unshiftL (leafCount G + leafCount H + 2) y)) ∨
    (∃ k < ma, x = shiftL (leafCount G + 1) (tgtLetter W H k) ∧
      y = shiftL (leafCount G + leafCount H + 2) (srcLetter W J (m + k))) ∨
    (∃ i < m, x = (leafCount G, m - 1 - i) ∧ y = shiftL (leafCount G + leafCount H + 2) (srcLetter W J i)) ∨
    (∃ t < m, x = (leafCount G, t) ∧ y = (leafCount G + leafCount H + 1, t)) := by
  have lQ : leafCount (CExpr.tensor (CExpr.cup (S := P.R.signature) pc) H) = 1 + leafCount H := rfl
  rcases joinsAt_comp0 G _ h with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hk, hy₀, rfl⟩
  · exact .inl ⟨hx, hy, hj⟩
  · rcases joinsAt_comp0 _ _ hj with ⟨hx', hy', hj'⟩ | ⟨hx', hy', hj'⟩ | ⟨k, a, b, y₀, hk, hy₀, hyy⟩
    · rcases joinsAt_tensor0 _ _ hj' with ⟨-, -, hj''⟩ | ⟨hx'', hy'', hj''⟩
      · exact absurd hj'' joinsAt_cup_false
      · simp only [unshiftL, leafCount] at hx' hy' hx'' hy''
        have ex : unshiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (unshiftL (leafCount G) x) =
            unshiftL (leafCount G + 1) x := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        have ey : unshiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) (unshiftL (leafCount G) y) =
            unshiftL (leafCount G + 1) y := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        rw [ex, ey] at hj''
        exact .inr (.inl ⟨by omega, by omega, by omega, by omega, hj''⟩)
    · rw [lQ] at hx' hy' hj'
      rcases joinsAt_tensor0 _ _ hj' with ⟨-, -, hj''⟩ | ⟨hx'', hy'', hj''⟩
      · exact absurd hj'' joinsAt_identity_false
      · simp only [unshiftL, leafCount] at hx' hy' hx'' hy''
        have ex : unshiftL (leafCount (CExpr.identity (S := P.R.signature) pd))
            (unshiftL (1 + leafCount H) (unshiftL (leafCount G) x)) =
            unshiftL (leafCount G + leafCount H + 2) x := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        have ey : unshiftL (leafCount (CExpr.identity (S := P.R.signature) pd))
            (unshiftL (1 + leafCount H) (unshiftL (leafCount G) y)) =
            unshiftL (leafCount G + leafCount H + 2) y := Prod.ext (by simp only [unshiftL, leafCount]; omega) rfl
        rw [ex, ey] at hj''
        exact .inr (.inr (.inr (.inl ⟨by omega, by omega, hj''⟩)))
    · -- the pairs of the inner composite
      rw [emitR_tgtQ hc] at hk
      rw [emitR_srcT hd] at hy₀
      have hHl : (runTgt W H 0).length = ma := hH.tgtLen
      have hxx : x = shiftL (leafCount G) (unshiftL (leafCount G) x) := (shiftL_unshiftL hx).symm
      have hyy' : y = shiftL (leafCount G) (shiftL (1 + leafCount H) y₀) := by
        rw [← lQ, ← hyy]; exact (shiftL_unshiftL hy).symm
      have hL2 : (lettersAt 0 m false ++ (lettersAt 0 m true).reverse).length = m + m := by
        simp [lettersAt]
      by_cases k1 : k < m
      · rw [List.getElem?_append_left (by rw [hL2]; omega),
          List.getElem?_append_left (by rw [length_lettersAt']; omega)] at hk
        rw [List.getElem?_append_left (by rw [length_lettersAt']; omega)] at hy₀
        obtain ⟨hx1, -⟩ := lettersAt_get hk
        obtain ⟨hy1, -⟩ := lettersAt_get hy₀
        refine .inr (.inr (.inr (.inr (.inr (.inr ⟨k, k1, ?_, ?_⟩)))))
        · rw [hxx, hx1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
        · rw [hyy', hy1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
      · by_cases k2 : k < m + m
        · rw [List.getElem?_append_left (by rw [hL2]; omega),
            List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt',
            List.getElem?_reverse (by rw [length_lettersAt']; omega)] at hk
          simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map,
            List.getElem?_range (show m - 1 - (k - m) < m by omega), Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hk
          rw [List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt'] at hy₀
          obtain ⟨y', hy', rfl⟩ := getElem?_map_shiftLB_inv hy₀
          obtain ⟨-, rfl, -⟩ := src_of_getElem? hy'
          refine .inr (.inr (.inr (.inr (.inr (.inl ⟨k - m, by omega, ?_, ?_⟩)))))
          · rw [hxx, ← hk.1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
          · rw [hyy']; exact Prod.ext (by simp only [shiftL]; omega) rfl
        · rw [List.getElem?_append_right (by rw [hL2]; omega), hL2] at hk
          rw [List.getElem?_append_right (by rw [length_lettersAt']; omega), length_lettersAt'] at hy₀
          obtain ⟨x', hx', hx1⟩ := getElem?_map_shiftLB_inv hk
          obtain ⟨hkl, rfl⟩ := tgt_of_getElem? hx'
          rw [hHl] at hkl
          obtain ⟨y', hy', rfl⟩ := getElem?_map_shiftLB_inv hy₀
          obtain ⟨-, rfl, -⟩ := src_of_getElem? hy'
          refine .inr (.inr (.inr (.inr (.inl ⟨k - (m + m), hkl, ?_, ?_⟩))))
          · rw [hxx, hx1]; exact Prod.ext (by simp only [shiftL]; omega) rfl
          · rw [hyy', show k - m = m + (k - (m + m)) by omega]
            exact Prod.ext (by simp only [shiftL]; omega) rfl
  · -- the pairs of the outer composite
    rw [emitR_srcQT] at hy₀
    obtain ⟨y', hy', rfl⟩ := getElem?_map_shiftLB_inv hy₀
    obtain ⟨hk1, -, -⟩ := src_of_getElem? hy'
    rw [hH.srcLen] at hk1
    have := hH.src k hk1
    rw [hy'] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨-, hx'⟩ := tgt_of_getElem? hk
    refine .inr (.inr (.inl ⟨k, hk1, hx', ?_⟩))
    rw [this.1]; exact Prod.ext (by simp only [shiftL]; omega) rfl

end Joins

/-! ## The letters, the markers, the target and the runs of the pieces -/

section Pieces

variable {W : WordProgram} {G H J : CExpr P.R.signature} {pc pd : ℕ × Bool}

theorem emitR_markers {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (emitRE G H J pc pd)) :
    e ∈ markers G ∨ (∃ e' ∈ markers H, e = (e'.1 + (leafCount G + 1), e'.2)) ∨
      (∃ e' ∈ markers J, e = (e'.1 + (leafCount G + leafCount H + 2), e'.2)) := by
  rcases mem_markers_comp.mp he with he | ⟨e₁, he₁, rfl⟩
  · exact .inl he
  rcases mem_markers_comp.mp he₁ with he₂ | ⟨e₂, he₂, rfl⟩
  · rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · simp [markers, leavesFrom] at he₃
    · obtain ⟨e₄, he₄, rfl⟩ := List.mem_map.mp he₃
      refine .inr (.inl ⟨e₄, he₄, ?_⟩)
      simp only [leafCount, Prod.mk.injEq, and_true]; omega
  · rw [markers_tensor] at he₂
    rcases List.mem_append.mp he₂ with he₃ | he₃
    · simp [markers, leavesFrom] at he₃
    · obtain ⟨e₄, he₄, rfl⟩ := List.mem_map.mp he₃
      refine .inr (.inr ⟨e₄, he₄, ?_⟩)
      simp only [leafCount, Prod.mk.injEq, and_true]; omega

theorem emitR_marker_G {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers G) : e ∈ markers (emitRE G H J pc pd) :=
  mem_markers_comp.mpr (.inl he)

theorem emitR_marker_H {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers H) :
    (e.1 + (leafCount G + 1), e.2) ∈ markers (emitRE G H J pc pd) := by
  refine mem_markers_comp.mpr (.inr ⟨(e.1 + 1, e.2), mem_markers_comp.mpr (.inl ?_), ?_⟩)
  · rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · simp only [Prod.mk.injEq, and_true]; omega

theorem emitR_tgt : runTgt W (emitRE G H J pc pd) 0 =
    lettersAt (leafCount G + leafCount H + 1) (portWordAt W pd).length false ++
      (runTgt W J 0).map (shiftLB (leafCount G + leafCount H + 2)) := by
  rw [show runTgt W (emitRE G H J pc pd) 0 = runTgt W (CExpr.identity pd) (0 + leafCount G + (1 + leafCount H)) ++
      runTgt W J (0 + leafCount G + (1 + leafCount H) + 1) from rfl,
    show 0 + leafCount G + (1 + leafCount H) = leafCount G + leafCount H + 1 by omega,
    show leafCount G + leafCount H + 1 + 1 = leafCount G + leafCount H + 2 by omega,
    runTgt_offset W J (leafCount G + leafCount H + 2)]
  rfl

theorem emitR_letter {y : ℕ × ℕ} (h : RunLetter W (emitRE G H J pc pd) y) :
    (y.1 < leafCount G ∧ LetterAt W G 0 y) ∨
    (y.1 = leafCount G ∧ y.2 < (portWordAt W pc).length) ∨
    (leafCount G + 1 ≤ y.1 ∧ y.1 < leafCount G + 1 + leafCount H ∧ LetterAt W H 0 (unshiftL (leafCount G + 1) y)) ∨
    (y.1 = leafCount G + leafCount H + 1 ∧ y.2 < (portWordAt W pd).length) ∨
    (leafCount G + leafCount H + 2 ≤ y.1 ∧ y.1 < leafCount G + leafCount H + 2 + leafCount J) := by
  rw [runLetter_eq] at h
  rcases letterAt_comp.mp h with h | h
  · exact .inl ⟨by have := (letterAt_range h).2; omega, h⟩
  rcases letterAt_comp.mp h with h | h
  · rcases letterAt_tensor.mp h with h' | h'
    · obtain ⟨e, he, h1, h2⟩ := h'
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only at h1
      rcases h2 with h2 | h2
      · simp [runSrc] at h2
      · simp only [runTgt, List.map_append, List.mem_append, lettersAt, List.map_map, List.map_reverse,
          List.mem_map, List.mem_range, List.mem_reverse, Function.comp] at h2
        refine .inr (.inl ⟨by omega, ?_⟩)
        rcases h2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
    · have r := letterAt_range h'
      simp only [leafCount] at r
      refine .inr (.inr (.inl ⟨by omega, by omega, ?_⟩))
      rw [← letterAt_offset W H (leafCount G + 1), shiftL_unshiftL (by omega)]
      simpa [leafCount] using h'
  · rcases letterAt_tensor.mp h with h' | h'
    · obtain ⟨e, he, h1, h2⟩ := h'
      simp only [leavesFrom, List.mem_singleton] at he
      subst he
      simp only at h1
      refine .inr (.inr (.inr (.inl ⟨by simp only [leafCount] at h1; omega, ?_⟩)))
      rcases h2 with h2 | h2 <;>
        · simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range] at h2
          obtain ⟨i, hi, rfl⟩ := h2
          exact hi
    · have r := letterAt_range h'
      simp only [leafCount] at r
      exact .inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))

theorem emitR_linked_G {u v : ℕ × ℕ} (h : LinkedAt W G 0 u v) : LinkedAt W (emitRE G H J pc pd) 0 u v :=
  LinkedAt.comp_left h

theorem emitR_linked_H {u v : ℕ × ℕ} (h : LinkedAt W H 0 u v) :
    LinkedAt W (emitRE G H J pc pd) 0 (shiftL (leafCount G + 1) u) (shiftL (leafCount G + 1) v) := by
  have := linkedAt_comp_right0 (f := G) (LinkedAt.comp_left (g := CExpr.tensor (CExpr.identity pd) J)
    (linkedAt_tensor_right0 (f := CExpr.cup (S := P.R.signature) pc) h))
  have e : ∀ z : ℕ × ℕ, shiftL (leafCount G) (shiftL (leafCount (CExpr.cup (S := P.R.signature) pc)) z) =
      shiftL (leafCount G + 1) z := fun z => Prod.ext (by simp only [shiftL, leafCount]; omega) rfl
  rw [e, e] at this
  exact this

end Pieces

end SymPlGH.Paper.Section14Record
