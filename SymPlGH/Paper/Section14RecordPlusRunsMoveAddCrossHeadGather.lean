module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveAddCrossHead
public import SymPlGH.Paper.Section14RecordPlusRunsFormRunEnds
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFormRotateShape

/-!
# The head of the emitted vector of the disk (Lemma 14.39(d): an addition)

The emitted vector of the disk is `β ; ((h ⊗ C) ; (J ⊗ I))`, with `β` the base vector of the right wire (a box with
one output leg), `h` its gathering map alone (a box with one input and one output leg, a marker on each leg) and `C`
a cup of one letter; without the right wire it is `1 ; (C ; (J ⊗ I))`, `1` a box without legs. The head `β ; (h ⊗ C)`,
resp. `1 ; C`, is an `AddHead` (`addHead_gather`, `addHead_unit`): the output of `h` is the letter of `T`, with its
marker; the output of `β` and the input of `h` lie on a run of their own between the two markers; the cup letter is
alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {P : PlusData}

section Cup

variable {W : WordProgram} {w : ℕ × Bool}

theorem runTgt_cup_one (hw : (portWordAt W w).length = 1) (o : ℕ) :
    runTgt W (CExpr.cup (S := P.R.signature) w) o = [((o, 0), false), ((o, 0), true)] := by
  simp [runTgt, lettersAt, hw]

theorem letterAt_cup_iff (hw : (portWordAt W w).length = 1) (o : ℕ) {x : ℕ × ℕ} :
    LetterAt W (CExpr.cup (S := P.R.signature) w) o x ↔ x = (o, 0) := by
  simp only [LetterAt, leavesFrom, List.mem_singleton]
  constructor
  · rintro ⟨e, rfl, -, hx | hx⟩ <;> simp [runSrc, runTgt, lettersAt, hw] at hx <;> simpa using hx
  · rintro rfl; exact ⟨_, rfl, rfl, .inr (by simp [runTgt, lettersAt, hw])⟩

theorem not_joinsAt_cup (o : ℕ) (x y : ℕ × ℕ) : ¬ JoinsAt W (CExpr.cup (S := P.R.signature) w) o x y := by
  rintro ⟨φ, h⟩; exact h

end Cup

/-! ## With the right wire -/

section Gather

variable {W : WordProgram} {xB xH : CExpr P.R.signature} {oB cB oH cH : ℕ → ℕ} {w : ℕ × Bool}
  (hB : GatherShape W xB 0 1 oB cB) (hH : GatherShape W xH 1 1 oH cH) (hw : (portWordAt W w).length = 1)

/-- The labels of the head with the right wire. -/
def gatherLab (W : WordProgram) (xB xH : CExpr P.R.signature) (x : ℕ × ℕ) : ℕ ⊕ ℕ :=
  if x.1 < leafCount xB then .inr 0
  else if x.1 < leafCount xB + leafCount xH then
    (if LinkedAt W xH 0 (unshiftL (leafCount xB) x) (0, 0) then .inr 0 else .inl 0)
  else .inl 1

include hB hH hw in
/-- **The head of the emitted vector with the right wire.** -/
theorem addHead_gather :
    AddHead W (.comp xB (.tensor xH (.cup w))) ((runTgt W xH 0).map (shiftLB (leafCount xB)))
      (leafCount xB + leafCount xH, 0) (gatherLab W xB xH) (fun _ => leafCount xB + oH 0) (fun _ => oB 0)
      (fun _ => leafCount xB) := by
  set lB := leafCount xB with hlB
  set lH := leafCount xH with hlH
  set A : CExpr P.R.signature := .comp xB (.tensor xH (.cup w)) with hA
  set T := (runTgt W xH 0).map (shiftLB lB) with hT
  have hTl : T.length = 1 := by rw [hT, List.length_map, hH.tgtLen]
  have hlH0 : 0 < lH := hH.src_lt (by omega)
  have hsrcH : runSrc W xH 0 = [((0, 0), false)] := by
    have h2 := hH.src 0 (by omega)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hH.srcLen
    rw [ha] at h2 ⊢; simp at h2; rw [h2]
  have htgtB : runTgt W xB 0 = [(tgtLetter W xB 0, ((runTgt W xB 0).getD 0 ((0, 0), false)).2)] := by
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hB.tgtLen
    simp [tgtLetter, ha]
  have hsrcB : runSrc W xB 0 = [] := List.eq_nil_of_length_eq_zero hB.srcLen
  have hT0 : ∃ b, T[0]? = some (shiftL lB (tgtLetter W xH 0), b) := by
    refine ⟨((runTgt W xH 0).getD 0 ((0, 0), false)).2, ?_⟩
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hH.tgtLen
    simp [hT, tgtLetter, ha, shiftLB]
  have hTk : ∀ k x b, T[k]? = some (x, b) → k = 0 ∧ x = shiftL lB (tgtLetter W xH 0) := by
    intro k x b hk
    have hk0 : k = 0 := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
    subst hk0
    obtain ⟨b', hb'⟩ := hT0
    rw [hb'] at hk; simp only [Option.some.injEq, Prod.mk.injEq] at hk
    exact ⟨rfl, hk.1.symm⟩
  have htgtA : runTgt W A 0 = T ++ [((lB + lH, 0), false), ((lB + lH, 0), true)] := by
    show runTgt W xH (0 + lB) ++ runTgt W (CExpr.cup (S := P.R.signature) w) (0 + lB + lH) = _
    rw [Nat.zero_add, runTgt_offset W xH lB, runTgt_cup_one hw]
  have hsepIO : ¬ LinkedAt W xH 0 (tgtLetter W xH 0) (0, 0) := fun h =>
    hH.sepIO 0 (by omega) 0 (by omega) (Relation.EqvGen.symm _ _ h)
  -- lifting runs of the parts into `A`
  have liftH : ∀ u v, LinkedAt W xH 0 u v → LinkedAt W A 0 (shiftL lB u) (shiftL lB v) := by
    intro u v h
    have h1 := (linkedAt_offset W xH lB u v).mpr h
    have h2 : LinkedAt W (.tensor xH (.cup w)) lB (shiftL lB u) (shiftL lB v) := LinkedAt.tensor_left h1
    exact LinkedAt.comp_right (f := xB) (o := 0) (by rw [Nat.zero_add]; exact h2)
  have liftB : ∀ u v, LinkedAt W xB 0 u v → LinkedAt W A 0 u v := fun u v h => h.comp_left
  -- the join of the output of `β` with the input of `h`
  have jBH : LinkedAt W A 0 (tgtLetter W xB 0) (lB, 0) := by
    refine Relation.EqvGen.rel _ _ ⟨_, .inr (.inr ⟨0, ((runTgt W xB 0).getD 0 ((0, 0), false)).2, false, ?_, ?_, rfl⟩)⟩
    · rw [htgtB]; rfl
    · show (runSrc W xH (0 + lB) ++ runSrc W (CExpr.cup (S := P.R.signature) w) (0 + lB + lH))[0]? = _
      rw [Nat.zero_add, runSrc_offset W xH lB, hsrcH]; simp [shiftLB, shiftL]
  have hBo : LinkedAt W A 0 (oB 0, 0) (lB, 0) :=
    Relation.EqvGen.trans _ _ _ (liftB _ _ (Relation.EqvGen.symm _ _ (hB.linkO 0 (by omega)))) jBH
  have hoB : oB 0 < lB := hB.oO_lt (by omega)
  -- the letters of `A`
  have letters : ∀ x, LetterAt W A 0 x →
      (x.1 < lB ∧ LetterAt W xB 0 x) ∨ (lB ≤ x.1 ∧ x.1 < lB + lH ∧ LetterAt W xH 0 (unshiftL lB x)) ∨
        x = (lB + lH, 0) := by
    intro x hx
    rcases letterAt_comp.mp hx with h | h
    · exact .inl ⟨by have := letterAt_range h; omega, h⟩
    · rw [Nat.zero_add] at h
      rcases letterAt_tensor.mp h with h | h
      · have hr := letterAt_range h
        refine .inr (.inl ⟨by omega, by omega, ?_⟩)
        rw [← letterAt_offset W xH lB, shiftL_unshiftL (by omega)]; exact h
      · exact .inr (.inr ((letterAt_cup_iff hw _).mp h))
  -- the joins of `A`
  have joins : ∀ x y, JoinsAt W A 0 x y →
      (x.1 < lB ∧ y.1 < lB) ∨
      (lB ≤ x.1 ∧ x.1 < lB + lH ∧ lB ≤ y.1 ∧ y.1 < lB + lH ∧
        JoinsAt W xH 0 (unshiftL lB x) (unshiftL lB y)) ∨
      (x = tgtLetter W xB 0 ∧ y = (lB, 0)) := by
    intro x y hj
    rcases joinsAt_comp0 xB _ hj with ⟨hx, hy, -⟩ | ⟨hx, hy, hjR⟩ | ⟨k, a, b, y₀, hx, hy, rfl⟩
    · exact .inl ⟨hx, hy⟩
    · rcases joinsAt_tensor0 xH _ hjR with ⟨hx', hy', hjH⟩ | ⟨-, -, hjC⟩
      · simp only [unshiftL] at hx' hy'
        exact .inr (.inl ⟨hx, by omega, hy, by omega, hjH⟩)
      · exact absurd hjC (not_joinsAt_cup _ _ _)
    · rw [htgtB] at hx
      have hk0 : k = 0 := by have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
      subst hk0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hx
      have hy' : (runSrc W xH 0 ++ runSrc W (CExpr.cup (S := P.R.signature) w) (0 + lH))[0]? = some (y₀, b) := hy
      rw [hsrcH] at hy'
      simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy'
      refine .inr (.inr ⟨hx.1.symm, ?_⟩)
      rw [← hy'.1]; simp [shiftL, hlB]
  have labB : ∀ x, x.1 < lB → gatherLab W xB xH x = .inr 0 := fun x hx => by simp [gatherLab, ← hlB, hx]
  have labH : ∀ x, lB ≤ x.1 → x.1 < lB + lH → gatherLab W xB xH x =
      if LinkedAt W xH 0 (unshiftL lB x) (0, 0) then .inr 0 else .inl 0 := fun x h1 h2 => by
    simp [gatherLab, ← hlB, ← hlH, h2, show ¬ x.1 < lB by omega]
  have labC : gatherLab W xB xH (lB + lH, 0) = .inl 1 := by simp [gatherLab, ← hlB, ← hlH]
  have hcAlone : ∀ y, ¬ JoinsAt W A 0 (lB + lH, 0) y ∧ ¬ JoinsAt W A 0 y (lB + lH, 0) := by
    intro y
    constructor
    · intro hj
      rcases joins _ _ hj with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩
      · simp at h1 <;> omega
      · simp at h1
      · have := hB.tgt_lt (j := 0) (by omega); rw [← h1] at this; simp at this; omega
    · intro hj
      rcases joins _ _ hj with ⟨-, h1⟩ | ⟨-, -, -, h1, -⟩ | ⟨-, h1⟩
      · simp at h1 <;> omega
      · simp at h1
      · simp only [Prod.mk.injEq] at h1; omega
  refine ⟨?_, htgtA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show runSrc W xB 0 = []; exact hsrcB
  · -- joinLab
    intro x y φ hj
    rcases joins x y ⟨φ, hj⟩ with ⟨hx, hy⟩ | ⟨hx1, hx2, hy1, hy2, hjH⟩ | ⟨rfl, rfl⟩
    · rw [labB x hx, labB y hy]
    · rw [labH x hx1 hx2, labH y hy1 hy2]
      have e : LinkedAt W xH 0 (unshiftL lB x) (0, 0) ↔ LinkedAt W xH 0 (unshiftL lB y) (0, 0) :=
        ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hjH)) h,
          fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hjH) h⟩
      simp only [e]
    · rw [labB _ (hB.tgt_lt (by omega)), labH _ (le_refl _) (by simp; omega)]
      rw [if_pos]; simp only [unshiftL, Nat.sub_self]; exact Relation.EqvGen.refl _
  · -- tgtLab
    intro k x b hk
    obtain ⟨rfl, rfl⟩ := hTk k x b hk
    have hlt := hH.tgt_lt (j := 0) (by omega)
    rw [labH _ (by simp [shiftL]) (by simp [shiftL]; omega)]
    rw [unshift_shift_emb, if_neg hsepIO]
  · rw [hTl]; exact labC
  · -- the cup letter is alone
    intro x hx
    have key := eqvGen_closed (fun z => z = (lB + lH, 0)) (R := JoinsAt W A 0)
      (fun a b hab ha => by subst ha; exact absurd hab (hcAlone b).1)
      (fun a b hab hb => by subst hb; exact absurd hab (hcAlone a).2) hx
    exact (key.mp rfl)
  · intro x k hx hk
    rcases letters x hx with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | rfl
    · rw [labB x h1] at hk; cases hk
    · rw [labH x h1 h2] at hk; split_ifs at hk <;> cases hk; rw [hTl]; omega
    · rw [labC] at hk; cases hk; rw [hTl]
  · -- linkT
    intro x k hx hk hkl
    rw [hTl] at hkl
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨b, hb⟩ := hT0
    refine ⟨_, b, hb, ?_⟩
    rcases letters x hx with ⟨h1, -⟩ | ⟨h1, h2, hl⟩ | rfl
    · rw [labB x h1] at hk; cases hk
    · rw [labH x h1 h2] at hk
      split_ifs at hk with hlk
      rcases hH.cover _ hl with ⟨j, hj, hl'⟩ | ⟨j, hj, hl'⟩
      · have : j = 0 := by omega
        subst this; exact absurd hl' hlk
      · have : j = 0 := by omega
        subst this
        have := liftH _ _ hl'
        rwa [shiftL_unshiftL (by omega)] at this
    · rw [labC] at hk; cases hk
  · -- markO
    intro k hk
    rw [hTl] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨b, hb⟩ := hT0
    obtain ⟨e, he, h1, -⟩ := hH.mkO 0 (by omega)
    refine ⟨_, b, hb, ⟨(e.1 + lB, e.2), ?_, by simp [h1, Nat.add_comm]⟩, ?_⟩
    · rw [mem_markers_comp]
      refine .inr ⟨e, ?_, rfl⟩
      rw [markers_tensor]; exact List.mem_append_left _ he
    · have := liftH _ _ (hH.linkO 0 (by omega))
      simpa [shiftL, Nat.add_comm] using this
  · -- linkC
    intro x hx hk
    rcases letters x hx with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | rfl
    · rw [labB x h1] at hk; cases hk
    · rw [labH x h1 h2] at hk; split_ifs at hk <;> simp [hTl] at hk
    · rfl
  · -- inner
    intro x j hx hk
    have hj0 : j = 0 := by
      rcases letters x hx with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | rfl
      · rw [labB x h1] at hk; cases hk; rfl
      · rw [labH x h1 h2] at hk; split_ifs at hk <;> cases hk; rfl
      · rw [labC] at hk; cases hk
    subst hj0
    obtain ⟨eB, heB, h1B, -⟩ := hB.mkO 0 (by omega)
    obtain ⟨eH, heH, h1H⟩ := hH.mkI 0 (by omega)
    have hlink : LinkedAt W A 0 x (lB, 0) := by
      rcases letters x hx with ⟨h1, hl⟩ | ⟨h1, h2, hl⟩ | rfl
      · rcases hB.cover _ hl with ⟨j, hj, -⟩ | ⟨j, hj, hl'⟩
        · omega
        · have : j = 0 := by omega
          subst this
          exact Relation.EqvGen.trans _ _ _ (liftB _ _ hl') jBH
      · rw [labH x h1 h2] at hk
        split_ifs at hk with hlk
        have := liftH _ _ hlk
        rw [shiftL_unshiftL (by omega)] at this
        have e : shiftL lB ((0 : ℕ), (0 : ℕ)) = (lB, 0) := by simp only [shiftL, Nat.zero_add]
        rwa [e] at this
      · rw [labC] at hk; cases hk
    refine ⟨by simp; omega, ⟨eB, mem_markers_comp.mpr (.inl heB), h1B⟩,
      ⟨(eH.1 + lB, eH.2), ?_, by simp [h1H]⟩, Relation.EqvGen.trans _ _ _ hlink (Relation.EqvGen.symm _ _ hBo), hlink⟩
    rw [mem_markers_comp]
    refine .inr ⟨eH, ?_, rfl⟩
    rw [markers_tensor]; exact List.mem_append_left _ heH
  · -- marks
    intro e he
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · rcases hB.marks e he with ⟨j, hj, -⟩ | ⟨j, hj, h1, -⟩
      · omega
      · have : j = 0 := by omega
        subst this
        right
        refine ⟨0, labB _ (by simp [h1]; exact hoB), .inl h1⟩
    · rcases markers_tensor_mem he' with ⟨he'', -⟩ | ⟨e'', he'', -⟩
      · rcases hH.marks e' he'' with ⟨j, hj, h1⟩ | ⟨j, hj, h1, -⟩
        · have : j = 0 := by omega
          subst this
          right
          refine ⟨0, ?_, .inr (by simp [h1, hlB])⟩
          rw [labH _ (by simp [hlB]) (by simp [h1, hlB]; omega)]
          rw [if_pos]; simp only [unshiftL, h1, ← hlB, Nat.zero_add, Nat.sub_self]; exact Relation.EqvGen.refl _
        · have : j = 0 := by omega
          subst this
          left
          refine ⟨0, by rw [hTl]; omega, ?_, by simp [h1, Nat.add_comm, hlB]⟩
          have hlt := hH.oO_lt (j := 0) (by omega)
          rw [labH _ (by simp [hlB]) (by simp [h1, hlB]; omega)]
          have hn : ¬ LinkedAt W xH 0 (oH 0, 0) (0, 0) := fun h =>
            hsepIO (Relation.EqvGen.trans _ _ _ (hH.linkO 0 (by omega)) h)
          simp only [unshiftL, h1, ← hlB, Nat.add_sub_cancel]
          rw [if_neg hn]
      · simp [markers_cup] at he''

end Gather

/-! ## Without the right wire -/

section Unit

variable {W : WordProgram} {xU : CExpr P.R.signature} {oU cU : ℕ → ℕ} {w : ℕ × Bool}
  (hU : GatherShape W xU 0 0 oU cU) (hw : (portWordAt W w).length = 1)

include hU hw in
/-- **The head of the emitted vector without the right wire.** -/
theorem addHead_unit :
    AddHead W (.comp xU (.cup w)) [] (leafCount xU, 0) (fun _ => .inl 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  set lU := leafCount xU with hlU
  have hsrcU : runSrc W xU 0 = [] := List.eq_nil_of_length_eq_zero hU.srcLen
  have htgtU : runTgt W xU 0 = [] := List.eq_nil_of_length_eq_zero hU.tgtLen
  have hjoin : ∀ x y, JoinsAt W (.comp xU (.cup w)) 0 x y → x.1 < lU ∧ y.1 < lU := by
    intro x y hj
    rcases joinsAt_comp0 xU _ hj with ⟨hx, hy, -⟩ | ⟨-, -, hjC⟩ | ⟨k, a, b, y₀, hx, -, -⟩
    · exact ⟨hx, hy⟩
    · exact absurd hjC (not_joinsAt_cup _ _ _)
    · rw [htgtU] at hx; simp at hx
  refine ⟨hsrcU, ?_, fun _ _ _ _ => rfl, fun k x b hk => by simp at hk, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show runTgt W (CExpr.cup (S := P.R.signature) w) (0 + lU) = _
    rw [Nat.zero_add, runTgt_cup_one hw]; rfl
  · intro x hx
    have key := eqvGen_closed (fun z => z = (lU, 0)) (R := JoinsAt W (.comp xU (.cup w)) 0)
      (fun a b hab ha => by subst ha; have := (hjoin _ _ hab).1; simp at this)
      (fun a b hab hb => by subst hb; have := (hjoin _ _ hab).2; simp at this) hx
    exact key.mp rfl
  · intro x k _ hk; cases hk; simp
  · intro x k _ _ hk; simp at hk
  · intro k hk; simp at hk
  · intro x hx _
    rcases letterAt_comp.mp hx with h | h
    · rcases hU.cover _ h with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
    · rw [Nat.zero_add] at h; exact (letterAt_cup_iff hw _).mp h
  · intro x j _ hk; cases hk
  · intro e he
    rcases mem_markers_comp.mp he with he | ⟨e', he', -⟩
    · rcases hU.marks e he with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ <;> omega
    · simp [markers_cup] at he'

end Unit

end SymPlGH.Paper.Section14Record
