module

public import SymPlGH.Paper.Section14RecordPlusRunsSimTop
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTargets
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-!
# The ends and the starts of the runs of new letters

`RunsShape W E N st`: every run of the new letters `N` of the expression `E` has exactly two end points (`RunEndPt`: a
marker, or a place of the source) and exactly one start letter, a marker whose code `st` marks, or a source letter read
forwards on whose run no marker starts (`SrcStart`). These are the clauses `newRuns` and `newStart` of the runs of a stored form (`Record.FormRunsE`). They pass to
a juxtaposition, the end points of the second factor moved past the first (`RunsShape.tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData} {W : WordProgram}

/-- **The runs of the new letters with two end points and one start** (see the head of the file). -/
structure RunsShape (W : WordProgram) (E : CExpr P.R.signature) (N : ℕ × ℕ → Prop) (st : ℕ → Bool) : Prop where
  ends : ∀ x, LetterAt W E 0 x → N x → ∃ a b : RunEndPt, a ≠ b ∧ a.Valid W E ∧ b.Valid W E ∧
    LinkedAt W E 0 x (a.letter W E) ∧ LinkedAt W E 0 x (b.letter W E) ∧
    ∀ c : RunEndPt, c.Valid W E → LinkedAt W E 0 x (c.letter W E) → c = a ∨ c = b
  start : ∀ x, LetterAt W E 0 x → N x → ∃! a, ((∃ e ∈ markers E, a = (e.1, 0) ∧ st e.2.1 = true) ∨
    SrcStart W E st a) ∧ LinkedAt W E 0 x a

/-! ## Runs of a juxtaposition -/

section Tensor

variable {f g : CExpr P.R.signature}

theorem linkedAt_tensor_left_iff {x y : ℕ × ℕ} (hx : x.1 < leafCount f) :
    LinkedAt W (.tensor f g) 0 x y ↔ y.1 < leafCount f ∧ LinkedAt W f 0 x y := by
  refine ⟨fun h => ?_, fun h => h.2.tensor_left⟩
  have key := eqvGen_closed (fun z => z.1 < leafCount f ∧ LinkedAt W f 0 x z) (R := JoinsAt W (.tensor f g) 0)
    ?_ ?_ h
  · exact key.mp ⟨hx, Relation.EqvGen.refl _⟩
  · rintro a b hab ⟨ha, hxa⟩
    rcases joinsAt_tensor0 f g hab with ⟨-, hb, hj⟩ | ⟨ha', -, -⟩
    · exact ⟨hb, hxa.trans _ _ _ (Relation.EqvGen.rel _ _ hj)⟩
    · omega
  · rintro a b hab ⟨hb, hxb⟩
    rcases joinsAt_tensor0 f g hab with ⟨ha, -, hj⟩ | ⟨-, hb', -⟩
    · exact ⟨ha, hxb.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
    · omega

theorem linkedAt_tensor_right_iff {x y : ℕ × ℕ} (hx : leafCount f ≤ x.1) :
    LinkedAt W (.tensor f g) 0 x y ↔
      leafCount f ≤ y.1 ∧ LinkedAt W g 0 (unshiftL (leafCount f) x) (unshiftL (leafCount f) y) := by
  constructor
  · intro h
    have key := eqvGen_closed (fun z => leafCount f ≤ z.1 ∧
        LinkedAt W g 0 (unshiftL (leafCount f) x) (unshiftL (leafCount f) z)) (R := JoinsAt W (.tensor f g) 0) ?_ ?_ h
    · exact key.mp ⟨hx, Relation.EqvGen.refl _⟩
    · rintro a b hab ⟨ha, hxa⟩
      rcases joinsAt_tensor0 f g hab with ⟨ha', -, -⟩ | ⟨-, hb, hj⟩
      · omega
      · exact ⟨hb, hxa.trans _ _ _ (Relation.EqvGen.rel _ _ hj)⟩
    · rintro a b hab ⟨hb, hxb⟩
      rcases joinsAt_tensor0 f g hab with ⟨-, hb', -⟩ | ⟨ha, -, hj⟩
      · omega
      · exact ⟨ha, hxb.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hj))⟩
  · rintro ⟨hy, h⟩
    have := linkedAt_tensor_right0 (f := f) h
    rwa [shiftL_unshiftL hx, shiftL_unshiftL hy] at this

theorem runSrc_tensor0 (f g : CExpr P.R.signature) :
    runSrc W (.tensor f g) 0 = runSrc W f 0 ++ (runSrc W g 0).map (shiftLB (leafCount f)) := by
  show runSrc W f 0 ++ runSrc W g (0 + leafCount f) = _
  rw [runSrc_zero_add]

/-- The end point of the second factor, moved past the first. -/
def RunEndPt.liftR (L S : ℕ) : RunEndPt → RunEndPt
  | .marker o => .marker (o + L)
  | .src k => .src (k + S)

theorem RunEndPt.liftR_inj {L S : ℕ} {p q : RunEndPt} (h : p.liftR L S = q.liftR L S) : p = q := by
  rcases p with o | k <;> rcases q with o' | k' <;> simp [RunEndPt.liftR] at h ⊢ <;> omega

theorem RunEndPt.letter_lt {E : CExpr P.R.signature} {p : RunEndPt} (hp : p.Valid W E) :
    (p.letter W E).1 < leafCount E := by
  rcases p with o | k
  · obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨l, s, t, hl⟩ := mem_markers_leaf he
    have := leavesFrom_bound E 0 _ hl; simp only [RunEndPt.letter]; omega
  · have hk : k < (runSrc W E 0).length := hp
    simp only [RunEndPt.letter, List.getD_eq_getElem _ _ hk]
    have := letterAt_range (runSrc_letter (ws := W) E 0 _ (List.getElem_mem hk)); simpa using this.2

theorem RunEndPt.valid_left {p : RunEndPt} (hp : p.Valid W f) : p.Valid W (.tensor f g) := by
  rcases p with o | k
  · obtain ⟨e, he, rfl⟩ := hp
    exact ⟨e, by rw [markers_tensor]; exact List.mem_append_left _ he, rfl⟩
  · show k < (runSrc W (.tensor f g) 0).length
    rw [runSrc_tensor0, List.length_append]; have : k < (runSrc W f 0).length := hp; omega

theorem RunEndPt.letter_left {p : RunEndPt} (hp : p.Valid W f) :
    p.letter W (.tensor f g) = p.letter W f := by
  rcases p with o | k
  · rfl
  · have hk : k < (runSrc W f 0).length := hp
    simp only [RunEndPt.letter, runSrc_tensor0, List.getD_append _ _ _ _ hk]

theorem RunEndPt.valid_right {p : RunEndPt} (hp : p.Valid W g) :
    (p.liftR (leafCount f) (runSrc W f 0).length).Valid W (.tensor f g) := by
  rcases p with o | k
  · obtain ⟨e, he, rfl⟩ := hp
    exact ⟨(e.1 + leafCount f, e.2), by rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he), rfl⟩
  · show k + (runSrc W f 0).length < (runSrc W (.tensor f g) 0).length
    rw [runSrc_tensor0, List.length_append, List.length_map]; have : k < (runSrc W g 0).length := hp; omega

theorem RunEndPt.letter_right {p : RunEndPt} (hp : p.Valid W g) :
    (p.liftR (leafCount f) (runSrc W f 0).length).letter W (.tensor f g) = shiftL (leafCount f) (p.letter W g) := by
  rcases p with o | k
  · rfl
  · have hk : k < (runSrc W g 0).length := hp
    simp only [RunEndPt.liftR, RunEndPt.letter, runSrc_tensor0]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, List.getD_eq_getElem _ _ hk]
    rfl

/-- **The end points of a juxtaposition** are those of the first factor and those of the second, moved. -/
theorem RunEndPt.tensor_cases {p : RunEndPt} (hp : p.Valid W (.tensor f g)) :
    (p.Valid W f ∧ p.letter W (.tensor f g) = p.letter W f) ∨
    (∃ p₂ : RunEndPt, p₂.Valid W g ∧ p = p₂.liftR (leafCount f) (runSrc W f 0).length) := by
  rcases p with o | k
  · obtain ⟨e, he, rfl⟩ := hp
    rw [markers_tensor] at he
    rcases List.mem_append.mp he with he | he
    · exact .inl ⟨⟨e, he, rfl⟩, rfl⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact .inr ⟨RunEndPt.marker e'.1, ⟨e', he', rfl⟩, rfl⟩
  · have hk : k < (runSrc W (.tensor f g) 0).length := hp
    rw [runSrc_tensor0, List.length_append, List.length_map] at hk
    by_cases h : k < (runSrc W f 0).length
    · exact .inl ⟨h, RunEndPt.letter_left (g := g) (p := .src k) h⟩
    · refine .inr ⟨RunEndPt.src (k - (runSrc W f 0).length), (by show _ < _; omega), ?_⟩
      simp only [RunEndPt.liftR]; congr 1; omega

variable {N₁ N₂ : ℕ × ℕ → Prop} {st : ℕ → Bool}

theorem markers_tensor_mem {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers (CExpr.tensor f g)) :
    (e ∈ markers f ∧ e.1 < leafCount f) ∨ ∃ e' ∈ markers g, e = (e'.1 + leafCount f, e'.2) := by
  rw [markers_tensor] at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨l, s, t, hl⟩ := mem_markers_leaf he
    exact .inl ⟨he, by have := leavesFrom_bound f 0 _ hl; omega⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact .inr ⟨e', he', rfl⟩

/-- **A juxtaposition keeps the ends and the starts of the runs of new letters.** -/
theorem RunsShape.tensor (h₁ : RunsShape W f N₁ st) (h₂ : RunsShape W g N₂ st) :
    RunsShape W (.tensor f g) (newC (leafCount f) N₁ N₂) st := by
  refine ⟨fun x hx hn => ?_, fun x hx hn => ?_⟩
  · rcases (runLetter_tensor0 f g x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rw [newC_lt hl] at hn
      obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h₁.ends x hx hn
      refine ⟨a, b, hab, (RunEndPt.valid_left (g := g) ha), (RunEndPt.valid_left (g := g) hb), ?_, ?_, fun c hc hlc => ?_⟩
      · rw [RunEndPt.letter_left ha]; exact hla.tensor_left
      · rw [RunEndPt.letter_left hb]; exact hlb.tensor_left
      · rcases RunEndPt.tensor_cases hc with ⟨hc₁, he⟩ | ⟨p₂, hp₂, rfl⟩
        · rw [he] at hlc
          exact hu c hc₁ ((linkedAt_tensor_left_iff hl).mp hlc).2
        · rw [RunEndPt.letter_right hp₂] at hlc
          have := ((linkedAt_tensor_left_iff hl).mp hlc).1
          simp [shiftL] at this
    · rw [← shiftL_unshiftL hl, newC_shift] at hn
      obtain ⟨a, b, hab, ha, hb, hla, hlb, hu⟩ := h₂.ends _ hx hn
      refine ⟨a.liftR (leafCount f) (runSrc W f 0).length, b.liftR (leafCount f) (runSrc W f 0).length, fun h => hab (RunEndPt.liftR_inj h), (RunEndPt.valid_right (f := f) ha), (RunEndPt.valid_right (f := f) hb),
        ?_, ?_, fun c hc hlc => ?_⟩
      · rw [RunEndPt.letter_right ha, linkedAt_tensor_right_iff hl]
        exact ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact hla⟩
      · rw [RunEndPt.letter_right hb, linkedAt_tensor_right_iff hl]
        exact ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact hlb⟩
      · rcases RunEndPt.tensor_cases hc with ⟨hc₁, he⟩ | ⟨p₂, hp₂, rfl⟩
        · rw [he] at hlc
          have := ((linkedAt_tensor_right_iff hl).mp hlc).1
          have := RunEndPt.letter_lt hc₁; omega
        · rw [RunEndPt.letter_right hp₂, linkedAt_tensor_right_iff hl, unshiftL_shiftL] at hlc
          rcases hu p₂ hp₂ hlc.2 with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
  · -- the starts
    have hsrc : ∀ a, (a, false) ∈ runSrc W (.tensor f g) 0 ↔ (a, false) ∈ runSrc W f 0 ∨
        (leafCount f ≤ a.1 ∧ (unshiftL (leafCount f) a, false) ∈ runSrc W g 0) := by
      intro a
      rw [runSrc_tensor0, List.mem_append, List.mem_map]
      constructor
      · rintro (h | ⟨vb, hvb, he⟩)
        · exact .inl h
        · right
          simp only [shiftLB, Prod.mk.injEq] at he
          obtain ⟨rfl, hv⟩ := he
          refine ⟨by simp [shiftL], ?_⟩
          rw [unshiftL_shiftL, ← hv]; exact hvb
      · rintro (h | ⟨hl, h⟩)
        · exact .inl h
        · exact .inr ⟨_, h, by simp [shiftLB, shiftL_unshiftL hl]⟩
    have hsrcf : ∀ {a : ℕ × ℕ}, (a, false) ∈ runSrc W f 0 → a.1 < (leafCount f) := fun h => by
      have := letterAt_range (runSrc_letter (ws := W) f 0 _ h); simpa using this.2
    have hmk : ∀ a, (∃ e ∈ markers (CExpr.tensor f g), a = (e.1, 0) ∧ st e.2.1 = true) ↔
        (∃ e ∈ markers f, a = (e.1, 0) ∧ st e.2.1 = true) ∨
        ((leafCount f) ≤ a.1 ∧ ∃ e ∈ markers g, unshiftL (leafCount f) a = (e.1, 0) ∧ st e.2.1 = true) := by
      intro a
      constructor
      · rintro ⟨e, he, rfl, hs⟩
        rcases markers_tensor_mem he with ⟨he, -⟩ | ⟨e', he', rfl⟩
        · exact .inl ⟨e, he, rfl, hs⟩
        · exact .inr ⟨by simp, e', he', by simp [unshiftL], hs⟩
      · rintro (⟨e, he, rfl, hs⟩ | ⟨hl, e, he, ha, hs⟩)
        · exact ⟨e, by rw [markers_tensor]; exact List.mem_append_left _ he, rfl, hs⟩
        · refine ⟨(e.1 + (leafCount f), e.2), by rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he), ?_, hs⟩
          rw [← shiftL_unshiftL hl, ha]; rfl
    have hmkf : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers f → e.1 < (leafCount f) := fun he => by
      obtain ⟨l, s, t, hl⟩ := mem_markers_leaf he
      have := leavesFrom_bound f 0 _ hl; omega
    have hmkg : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers (CExpr.tensor f g) → e.1 < leafCount f ∨
        ∃ e' ∈ markers g, e = (e'.1 + leafCount f, e'.2) := fun he => by
      rcases markers_tensor_mem he with ⟨-, hl⟩ | ⟨e', he', rfl⟩
      · exact .inl hl
      · exact .inr ⟨e', he', rfl⟩
    rcases (runLetter_tensor0 f g x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rw [newC_lt hl] at hn
      obtain ⟨a, ⟨ha, hla⟩, hu⟩ := h₁.start x hx hn
      have hal : a.1 < leafCount f := by
        have := ((linkedAt_tensor_left_iff hl).mp (hla.tensor_left (g := g))).1; exact this
      refine ⟨a, ⟨?_, hla.tensor_left⟩, fun a' ⟨ha', hla'⟩ => ?_⟩
      · rcases ha with ha | ⟨hs, hno⟩
        · exact .inl ((hmk a).mpr (.inl ha))
        · refine .inr ⟨(hsrc a).mpr (.inl hs), fun e he hst hle => ?_⟩
          have hle' := (linkedAt_tensor_left_iff hal).mp hle
          rcases hmkg he with h | ⟨e', he', rfl⟩
          · exact hno e (by rcases markers_tensor_mem he with ⟨h', -⟩ | ⟨e'', -, rfl⟩
                            · exact h'
                            · simp at h) hst hle'.2
          · have := hle'.1; simp at this
      · obtain ⟨hlt, hla'₁⟩ := (linkedAt_tensor_left_iff hl).mp hla'
        refine hu a' ⟨?_, hla'₁⟩
        rcases ha' with ha' | ⟨hs, hno⟩
        · rcases (hmk a').mp ha' with h | ⟨hge, -⟩
          · exact .inl h
          · omega
        · rcases (hsrc a').mp hs with h | ⟨hge, -⟩
          · exact .inr ⟨h, fun e he hst hle => hno e (by rw [markers_tensor]; exact List.mem_append_left _ he) hst
              (LinkedAt.tensor_left (show LinkedAt W f 0 _ _ from hle))⟩
          · omega
    · rw [← shiftL_unshiftL hl, newC_shift] at hn
      obtain ⟨a, ⟨ha, hla⟩, hu⟩ := h₂.start _ hx hn
      refine ⟨shiftL (leafCount f) a, ⟨?_, ?_⟩, fun a' ⟨ha', hla'⟩ => ?_⟩
      · rcases ha with ⟨e, he, rfl, hs⟩ | ⟨hs, hno⟩
        · exact .inl ((hmk _).mpr (.inr ⟨by simp [shiftL], e, he, by rw [unshiftL_shiftL], hs⟩))
        · refine .inr ⟨(hsrc _).mpr (.inr ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact hs⟩), fun e he hst hle => ?_⟩
          have hle' := (linkedAt_tensor_right_iff (show leafCount f ≤ (shiftL (leafCount f) a).1 by simp [shiftL])).mp hle
          rcases hmkg he with h | ⟨e', he', rfl⟩
          · have := hle'.1; simp at this; omega
          · rw [unshiftL_shiftL] at hle'
            exact hno e' he' hst (show LinkedAt W g 0 a (e'.1, 0) by simpa [unshiftL] using hle'.2)
      · rw [linkedAt_tensor_right_iff hl]; exact ⟨by simp [shiftL], by rw [unshiftL_shiftL]; exact hla⟩
      · obtain ⟨hge, hla'₂⟩ := (linkedAt_tensor_right_iff hl).mp hla'
        rw [← shiftL_unshiftL hge]
        congr 1
        refine hu _ ⟨?_, hla'₂⟩
        rcases ha' with ha' | ⟨hs, hno⟩
        · rcases (hmk a').mp ha' with ⟨e, he, rfl, -⟩ | ⟨-, h⟩
          · have := hmkf he; simp at hge; omega
          · exact .inl h
        · rcases (hsrc a').mp hs with h | ⟨-, h⟩
          · have := hsrcf h; omega
          · refine .inr ⟨h, fun e he hst hle => hno (e.1 + leafCount f, e.2)
              (by rw [markers_tensor]; exact List.mem_append_right _ (List.mem_map_of_mem he)) hst ?_⟩
            have := linkedAt_tensor_right0 (f := f) hle
            rwa [shiftL_unshiftL hge] at this

end Tensor

end SymPlGH.Paper.Section14Record
