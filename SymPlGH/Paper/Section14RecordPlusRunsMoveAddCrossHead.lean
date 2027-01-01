module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossArcs

/-!
# The head of a composite before a map and a one-letter identity (Lemma 14.39(d): an addition)

A vector `A` (no source) whose target is the list `T` followed by the two letters of a cup `c₀`, with labels on its
letters (`AddHead`): a letter labelled `inl k` (`k < T.length`) lies on the run of the `k`-th letter of `T`, which
ends at the marker `oA k`; the cup letter is labelled `inl T.length` and its run in `A` is the cup letter alone; a
letter labelled `inr j` lies on a run of its own with the two markers `iA₁ j` and `iA₂ j`.

In the composite `X = A ; (J ⊗ I)` (`I` an identity of one letter, `J` with `T.length + 1` letters at its source), the
letters of `A` and `I` are joined to the place `k` of the source of `J` exactly along the label `inl k`
(`addHeadX_*`): the place `k < T.length` through the `k`-th letter of `T`, the last place through the cup letter,
which continues to the letter of `I`, the last letter of the target of `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData}

/-- **The head of the composite** (see the head of the file). -/
structure AddHead (W : WordProgram) (A : CExpr P.R.signature) (T : List ((ℕ × ℕ) × Bool)) (c₀ : ℕ × ℕ)
    (lab : ℕ × ℕ → ℕ ⊕ ℕ) (oA iA₁ iA₂ : ℕ → ℕ) : Prop where
  src : runSrc W A 0 = []
  tgt : runTgt W A 0 = T ++ [(c₀, false), (c₀, true)]
  joinLab : ∀ x y φ, RunJoins W A 0 x y φ → lab x = lab y
  tgtLab : ∀ k x b, T[k]? = some (x, b) → lab x = .inl k
  c₀Lab : lab c₀ = .inl T.length
  c₀Alone : ∀ x, LinkedAt W A 0 c₀ x → x = c₀
  labLe : ∀ x k, LetterAt W A 0 x → lab x = .inl k → k ≤ T.length
  linkT : ∀ x k, LetterAt W A 0 x → lab x = .inl k → k < T.length → ∃ y b, T[k]? = some (y, b) ∧ LinkedAt W A 0 x y
  markO : ∀ k < T.length, ∃ y b, T[k]? = some (y, b) ∧ (∃ e ∈ markers A, e.1 = oA k) ∧ LinkedAt W A 0 y (oA k, 0)
  linkC : ∀ x, LetterAt W A 0 x → lab x = .inl T.length → x = c₀
  inner : ∀ x j, LetterAt W A 0 x → lab x = .inr j → iA₁ j ≠ iA₂ j ∧ (∃ e ∈ markers A, e.1 = iA₁ j) ∧
    (∃ e ∈ markers A, e.1 = iA₂ j) ∧ LinkedAt W A 0 x (iA₁ j, 0) ∧ LinkedAt W A 0 x (iA₂ j, 0)
  marks : ∀ e ∈ markers A, (∃ k < T.length, lab (e.1, 0) = .inl k ∧ e.1 = oA k) ∨
    (∃ j, lab (e.1, 0) = .inr j ∧ (e.1 = iA₁ j ∨ e.1 = iA₂ j))

namespace AddHead

variable {W : WordProgram} {A : CExpr P.R.signature} {T : List ((ℕ × ℕ) × Bool)} {c₀ : ℕ × ℕ} {lab : ℕ × ℕ → ℕ ⊕ ℕ}
  {oA iA₁ iA₂ : ℕ → ℕ} (h : AddHead W A T c₀ lab oA iA₁ iA₂)
include h

theorem linkedLab {x y : ℕ × ℕ} (hl : LinkedAt W A 0 x y) : lab x = lab y := by
  induction hl with
  | rel a b hj => obtain ⟨φ, hj⟩ := hj; exact h.joinLab a b φ hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem tgt_lt {k : ℕ} {x : ℕ × ℕ} {b : Bool} (hk : T[k]? = some (x, b)) : x.1 < leafCount A := by
  have hm : (x, b) ∈ runTgt W A 0 := by rw [h.tgt]; exact List.mem_append_left _ (List.mem_of_getElem? hk)
  have := letterAt_range (runTgt_letter (ws := W) A 0 _ hm); simpa using this.2

theorem c₀_lt : c₀.1 < leafCount A := by
  have hm : (c₀, false) ∈ runTgt W A 0 := by rw [h.tgt]; simp
  have := letterAt_range (runTgt_letter (ws := W) A 0 _ hm); simpa using this.2

theorem c₀_letter : LetterAt W A 0 c₀ := by
  have hm : (c₀, false) ∈ runTgt W A 0 := by rw [h.tgt]; simp
  exact runTgt_letter (ws := W) A 0 _ hm

theorem tgtT_letter {k : ℕ} {x : ℕ × ℕ} {b : Bool} (hk : T[k]? = some (x, b)) : LetterAt W A 0 x := by
  have hm : (x, b) ∈ runTgt W A 0 := by rw [h.tgt]; exact List.mem_append_left _ (List.mem_of_getElem? hk)
  exact runTgt_letter (ws := W) A 0 _ hm

end AddHead

/-! ## The composite -/

/-- The label of a letter of `X = A ; (J ⊗ I)` outside `J`: the label in `A`, or the label of the cup letter at the
letter of `I`. -/
def addHeadLab (A : CExpr P.R.signature) (T : List ((ℕ × ℕ) × Bool)) (lab : ℕ × ℕ → ℕ ⊕ ℕ) (x : ℕ × ℕ) : ℕ ⊕ ℕ :=
  if x.1 < leafCount A then lab x else .inl T.length

section Comp

variable {W : WordProgram} {A J : CExpr P.R.signature} {T : List ((ℕ × ℕ) × Bool)} {c₀ : ℕ × ℕ} {lab : ℕ × ℕ → ℕ ⊕ ℕ}
  {oA iA₁ iA₂ : ℕ → ℕ} {w : ℕ × Bool}
  (h : AddHead W A T c₀ lab oA iA₁ iA₂) (hw : (portWordAt W w).length = 1)
  (hJ : (runSrc W J 0).length = T.length + 1)

/-- The letter of the identity in the composite. -/
def addI (A J : CExpr P.R.signature) : ℕ × ℕ := (leafCount A + leafCount J, 0)

include hw in
theorem runSrc_identity_one (o : ℕ) : runSrc W (CExpr.identity (S := P.R.signature) w) o = [((o, 0), false)] := by
  simp [runSrc, lettersAt, hw]

include hw in
theorem runTgt_identity_one (o : ℕ) : runTgt W (CExpr.identity (S := P.R.signature) w) o = [((o, 0), false)] := by
  simp [runTgt, lettersAt, hw]

include hw in
theorem runTgt_addX :
    runTgt W (.comp A (.tensor J (.identity w))) 0 = (runTgt W J 0).map (shiftLB (leafCount A)) ++ [(addI A J, false)] := by
  show runTgt W J (0 + leafCount A) ++ runTgt W (CExpr.identity (S := P.R.signature) w) (0 + leafCount A + leafCount J) = _
  rw [Nat.zero_add, runTgt_offset W J (leafCount A), runTgt_identity_one hw]; rfl

include hw in
theorem runSrc_tensorI (o : ℕ) :
    runSrc W (.tensor J (.identity w)) o = (runSrc W J 0).map (shiftLB o) ++ [((o + leafCount J, 0), false)] := by
  show runSrc W J o ++ runSrc W (CExpr.identity (S := P.R.signature) w) (o + leafCount J) = _
  rw [runSrc_offset W J o, runSrc_identity_one hw]

theorem letterAt_identity_iff (o : ℕ) {x : ℕ × ℕ} (hw : (portWordAt W w).length = 1) :
    LetterAt W (CExpr.identity (S := P.R.signature) w) o x ↔ x = (o, 0) := by
  simp only [LetterAt, leavesFrom, List.mem_singleton]
  constructor
  · rintro ⟨e, rfl, -, hx | hx⟩ <;> simpa [runSrc, runTgt, lettersAt, hw] using hx
  · rintro rfl; exact ⟨_, rfl, rfl, .inl (by simp [runSrc, lettersAt, hw])⟩

/-- The letters of `X = A ; (J ⊗ I)` and their places. -/
theorem letterAt_addX {x : ℕ × ℕ} (hw : (portWordAt W w).length = 1)
    (hx : LetterAt W (.comp A (.tensor J (.identity w))) 0 x) :
    (x.1 < leafCount A ∧ LetterAt W A 0 x) ∨ EmbIn (leafCount A) (leafCount J) x ∨ x = addI A J := by
  rcases letterAt_comp.mp hx with hA | hR
  · exact .inl ⟨by have := letterAt_range hA; omega, hA⟩
  · rcases letterAt_tensor.mp hR with hJ' | hI
    · have := letterAt_range hJ'; exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [letterAt_identity_iff _ hw] at hI
      exact .inr (.inr (by rw [hI]; simp [addI]))

include h hw hJ in
/-- **The joins of the composite**: inside `A`, inside `J`, or at the composite (a letter of `T` with a place of the
source of `J`, the cup letter with the last place of the source of `J` and with the letter of `I`). -/
theorem joins_addX {x y : ℕ × ℕ} (hj : JoinsAt W (.comp A (.tensor J (.identity w))) 0 x y) :
    (x.1 < leafCount A ∧ y.1 < leafCount A ∧ JoinsAt W A 0 x y) ∨
    (EmbIn (leafCount A) (leafCount J) x ∧ EmbIn (leafCount A) (leafCount J) y ∧
      JoinsAt W J 0 (unshiftL (leafCount A) x) (unshiftL (leafCount A) y)) ∨
    (∃ k < T.length, ∃ b, T[k]? = some (x, b) ∧ y = shiftL (leafCount A) (addSrcAt W J k)) ∨
    (x = c₀ ∧ y = shiftL (leafCount A) (addSrcAt W J T.length)) ∨
    (x = c₀ ∧ y = addI A J) := by
  rcases joinsAt_comp0 A _ hj with ⟨hx, hy, hjA⟩ | ⟨hx, hy, hjR⟩ | ⟨k, a, b, y₀, hx, hy, rfl⟩
  · exact .inl ⟨hx, hy, hjA⟩
  · rcases joinsAt_tensor0 J _ hjR with ⟨hx', hy', hjJ⟩ | ⟨hx', hy', hjI⟩
    · refine .inr (.inl ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, ?_⟩)
      · simp only [unshiftL] at hx'; omega
      · simp only [unshiftL] at hy'; omega
      · simpa [unshift_add_emb] using hjJ
    · obtain ⟨φ, hφ⟩ := hjI
      cases hφ
  · rw [h.tgt] at hx
    rw [runSrc_tensorI hw 0] at hy
    simp only [Nat.zero_add] at hy
    by_cases hk : k < T.length
    · rw [List.getElem?_append_left hk] at hx
      have hkJ : k < (runSrc W J 0).length := by omega
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_map] at hy
      obtain ⟨b', hb'⟩ := addSrcAt_getElem? hkJ
      rw [hb'] at hy
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at hy
      exact .inr (.inr (.inl ⟨k, hk, a, hx, by rw [← hy.1]; simp [shiftL]⟩))
    · rw [List.getElem?_append_right (by omega)] at hx
      have hk2 : k - T.length < 2 := by
        have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
      by_cases h0 : k = T.length
      · subst h0
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        have hkJ : T.length < (runSrc W J 0).length := by omega
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map] at hy
        obtain ⟨b', hb'⟩ := addSrcAt_getElem? hkJ
        rw [hb'] at hy
        simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at hy
        exact .inr (.inr (.inr (.inl ⟨rfl, by rw [← hy.1]; simp [shiftL]⟩)))
      · have h1 : k = T.length + 1 := by omega
        subst h1
        simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hx
        obtain ⟨rfl, -⟩ := hx
        rw [List.getElem?_append_right (by simp; omega)] at hy
        simp only [List.length_map, hJ, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hy
        exact .inr (.inr (.inr (.inr ⟨rfl, by rw [← hy.1]; simp [shiftL, addI, Nat.add_comm]⟩)))

theorem addI_not_emb : ¬ EmbIn (leafCount A) (leafCount J) (addI A J) := by
  simp [EmbIn, addI]

theorem addHeadLab_A {x : ℕ × ℕ} (hx : x.1 < leafCount A) : addHeadLab A T lab x = lab x := by
  simp [addHeadLab, hx]

theorem addHeadLab_I : addHeadLab A T lab (addI A J) = .inl T.length := by
  simp [addHeadLab, addI]

theorem addSrcAt_shift_emb {k : ℕ} (hk : k < (runSrc W J 0).length) :
    EmbIn (leafCount A) (leafCount J) (shiftL (leafCount A) (addSrcAt W J k)) := by
  obtain ⟨b, hb⟩ := addSrcAt_mem (W := W) (J := J) hk
  have := letterAt_range (runSrc_letter (ws := W) J 0 _ hb)
  simp only at this
  simp only [EmbIn, shiftL]; omega

include h hw hJ in
/-- A letter of `T` is joined to its place of the source of `J`. -/
theorem join_tgt_src {k : ℕ} (hk : k < T.length) {y : ℕ × ℕ} {b : Bool} (hy : T[k]? = some (y, b)) :
    JoinsAt W (.comp A (.tensor J (.identity w))) 0 y (shiftL (leafCount A) (addSrcAt W J k)) := by
  have hkJ : k < (runSrc W J 0).length := by omega
  obtain ⟨b', hb'⟩ := addSrcAt_getElem? hkJ
  refine ⟨b != b', .inr (.inr ⟨k, b, b', ?_, ?_, rfl⟩)⟩
  · rw [h.tgt, List.getElem?_append_left hk]; exact hy
  · rw [Nat.zero_add, runSrc_tensorI hw (leafCount A), List.getElem?_append_left (by simp; omega),
      List.getElem?_map, hb']; rfl

include h hw hJ in
theorem join_c₀_src :
    JoinsAt W (.comp A (.tensor J (.identity w))) 0 c₀ (shiftL (leafCount A) (addSrcAt W J T.length)) := by
  have hkJ : T.length < (runSrc W J 0).length := by omega
  obtain ⟨b', hb'⟩ := addSrcAt_getElem? hkJ
  refine ⟨false != b', .inr (.inr ⟨T.length, false, b', ?_, ?_, rfl⟩)⟩
  · rw [h.tgt, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · rw [Nat.zero_add, runSrc_tensorI hw (leafCount A), List.getElem?_append_left (by simp; omega),
      List.getElem?_map, hb']; rfl

include h hw hJ in
theorem join_c₀_I : JoinsAt W (.comp A (.tensor J (.identity w))) 0 c₀ (addI A J) := by
  refine ⟨true != false, .inr (.inr ⟨T.length + 1, true, false, ?_, ?_, rfl⟩)⟩
  · rw [h.tgt, List.getElem?_append_right (by omega)]; simp
  · rw [Nat.zero_add, runSrc_tensorI hw (leafCount A), List.getElem?_append_right (by simp; omega)]
    simp [hJ, addI]

include h hw hJ in
/-- **A join of two letters outside `J` keeps the label.** -/
theorem addX_join_out {x y : ℕ × ℕ} (hj : JoinsAt W (.comp A (.tensor J (.identity w))) 0 x y)
    (hx : ¬ EmbIn (leafCount A) (leafCount J) x) (hy : ¬ EmbIn (leafCount A) (leafCount J) y) :
    addHeadLab A T lab x = addHeadLab A T lab y := by
  rcases joins_addX h hw hJ hj with ⟨hxA, hyA, φ, hjA⟩ | ⟨hx', -, -⟩ | ⟨k, hk, b, -, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · rw [addHeadLab_A hxA, addHeadLab_A hyA]; exact h.joinLab x y φ hjA
  · exact absurd hx' hx
  · exact absurd (addSrcAt_shift_emb (by omega)) hy
  · exact absurd (addSrcAt_shift_emb (by omega)) hy
  · rw [addHeadLab_A h.c₀_lt, addHeadLab_I, h.c₀Lab]

include h hw hJ in
/-- **A letter outside `J` joined to a letter of `J`** stands at a place of its source, with that label. -/
theorem addX_joinJ {x y : ℕ × ℕ} (hx : ¬ EmbIn (leafCount A) (leafCount J) x)
    (hy : EmbIn (leafCount A) (leafCount J) y)
    (hj : JoinsAt W (.comp A (.tensor J (.identity w))) 0 x y ∨ JoinsAt W (.comp A (.tensor J (.identity w))) 0 y x) :
    ∃ k < (runSrc W J 0).length, unshiftL (leafCount A) y = addSrcAt W J k ∧ addHeadLab A T lab x = .inl k := by
  have hyA : ¬ y.1 < leafCount A := fun h' => by have := hy.1; omega
  rcases hj with hj | hj
  · rcases joins_addX h hw hJ hj with ⟨-, hyA', -⟩ | ⟨hx', -, -⟩ | ⟨k, hk, b, hxk, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨-, rfl⟩
    · exact absurd hyA' hyA
    · exact absurd hx' hx
    · exact ⟨k, by omega, unshift_shift_emb _ _, by rw [addHeadLab_A (h.tgt_lt hxk), h.tgtLab k x b hxk]⟩
    · exact ⟨T.length, by omega, unshift_shift_emb _ _, by rw [addHeadLab_A h.c₀_lt, h.c₀Lab]⟩
    · exact absurd hy addI_not_emb
  · rcases joins_addX h hw hJ hj with ⟨hyA', -, -⟩ | ⟨-, hx', -⟩ | ⟨k, hk, b, hyk, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd hyA' hyA
    · exact absurd hx' hx
    · exact absurd (h.tgt_lt hyk) hyA
    · exact absurd h.c₀_lt hyA
    · exact absurd h.c₀_lt hyA

include h hw hJ in
/-- **A letter outside `J` labelled `inl k` lies on the run of the place `k` of the source of `J`.** -/
theorem addX_attached {x : ℕ × ℕ} (hxl : LetterAt W (.comp A (.tensor J (.identity w))) 0 x)
    (hx : ¬ EmbIn (leafCount A) (leafCount J) x) {k : ℕ} (hk : addHeadLab A T lab x = .inl k) :
    k < (runSrc W J 0).length ∧
      LinkedAt W (.comp A (.tensor J (.identity w))) 0 x (shiftL (leafCount A) (addSrcAt W J k)) := by
  have hc₀ : LinkedAt W (.comp A (.tensor J (.identity w))) 0 c₀ (shiftL (leafCount A) (addSrcAt W J T.length)) :=
    Relation.EqvGen.rel _ _ (join_c₀_src h hw hJ)
  rcases letterAt_addX hw hxl with ⟨hxA, hA⟩ | hin | rfl
  · rw [addHeadLab_A hxA] at hk
    have hle := h.labLe x k hA hk
    rcases Nat.lt_or_ge k T.length with hlt | hge
    · obtain ⟨y, b, hy, hl⟩ := h.linkT x k hA hk hlt
      exact ⟨by omega, Relation.EqvGen.trans _ _ _ hl.comp_left (Relation.EqvGen.rel _ _ (join_tgt_src h hw hJ hlt hy))⟩
    · have hk' : k = T.length := by omega
      subst hk'
      rw [h.linkC x hA hk]
      exact ⟨by omega, hc₀⟩
  · exact absurd hin hx
  · rw [addHeadLab_I] at hk
    cases hk
    exact ⟨by omega, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (join_c₀_I h hw hJ)))
      hc₀⟩

include h hw hJ in
/-- **A letter outside `J` labelled `inr j`** lies on the run of `A` with the two markers of its label. -/
theorem addX_inner {x : ℕ × ℕ} (hxl : LetterAt W (.comp A (.tensor J (.identity w))) 0 x)
    (hx : ¬ EmbIn (leafCount A) (leafCount J) x) {j : ℕ} (hk : addHeadLab A T lab x = .inr j) :
    iA₁ j ≠ iA₂ j ∧ (∃ e ∈ markers (.comp A (.tensor J (.identity w))), e.1 = iA₁ j) ∧
      (∃ e ∈ markers (.comp A (.tensor J (.identity w))), e.1 = iA₂ j) ∧
      LinkedAt W (.comp A (.tensor J (.identity w))) 0 x (iA₁ j, 0) ∧
      LinkedAt W (.comp A (.tensor J (.identity w))) 0 x (iA₂ j, 0) := by
  rcases letterAt_addX hw hxl with ⟨hxA, hA⟩ | hin | rfl
  · rw [addHeadLab_A hxA] at hk
    obtain ⟨hne, ⟨e₁, he₁, h₁⟩, ⟨e₂, he₂, h₂⟩, hl₁, hl₂⟩ := h.inner x j hA hk
    exact ⟨hne, ⟨e₁, mem_markers_comp.mpr (.inl he₁), h₁⟩, ⟨e₂, mem_markers_comp.mpr (.inl he₂), h₂⟩,
      hl₁.comp_left, hl₂.comp_left⟩
  · exact absurd hin hx
  · rw [addHeadLab_I] at hk; cases hk

/-- **The markers of the composite outside `J`** are the markers of `A`. -/
theorem addX_marker_out {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (.comp A (.tensor J (.identity w))))
    (hx : ¬ EmbIn (leafCount A) (leafCount J) (e.1, 0)) : e ∈ markers A := by
  rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
  · exact he
  · exfalso
    rw [markers_tensor] at he'
    rcases List.mem_append.mp he' with he' | he'
    · have := markers_lt he'
      exact hx ⟨by simp, by simp; omega⟩
    · obtain ⟨e'', he'', rfl⟩ := List.mem_map.mp he'
      simp [markers, leavesFrom] at he''

include h hw hJ in
/-- **`J` placed in the composite.** -/
theorem addX_embed : ExprEmbed W (.comp A (.tensor J (.identity w))) J (leafCount A) := by
  have := ((exprEmbed_self (W := W) (J := J)).tensorL (.identity w)).compR A
  simpa using this

end Comp

end SymPlGH.Paper.Section14Record
