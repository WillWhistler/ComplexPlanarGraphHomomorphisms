module

public import SymPlGH.Paper.Section14RecordPlusRunsSimAssoc

/-!
# Kept letters of the arms of a map, and the new letters of the middle part of a rotated map (Lemma 14.39, `A rotation, and the stored forms`)

The kept letters of the source and the target of a juxtaposition, under the new letters `newC` of its arms, are those
of its arms side by side, and those of the source of a composite are those of its first arm (`keep_src_tensor0`,
`keep_tgt_tensor0`, `keep_src_comp0`); a list with no new letter is kept everywhere, and one with only new letters
nowhere (`keep_map_all`, `keep_map_none`); the target of a juxtaposition has no new letter where its arms have none, and
that of a composite none where its second arm has none (`tgt_tensor_not_new`, `tgt_comp_not_new`); a simulation
whose two targets have no new letters keeps the length of the target (`RunSim.tgt_length_of`). `rotMidNew` gives the new letters of the middle part `1_Q ⊗ (x_J ⊗ 1_P)` of a rotated map:
those of the old map `x_J`, none in the identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Patterns

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem keep_map_all {l : List ((ℕ × ℕ) × Bool)} {N : ℕ × ℕ → Prop} (h : ∀ vb ∈ l, ¬ N vb.1) :
    l.map (keepP N) = List.replicate l.length true := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hb
  simp [keepP, h vb hvb]

theorem keep_map_none {l : List ((ℕ × ℕ) × Bool)} {N : ℕ × ℕ → Prop} (h : ∀ vb ∈ l, N vb.1) :
    l.map (keepP N) = List.replicate l.length false := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp hb
  simp [keepP, h vb hvb]

theorem keep_src_tensor0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    (runSrc W (.tensor f g) 0).map (keepP (newC (leafCount f) N₁ N₂)) =
      (runSrc W f 0).map (keepP N₁) ++ (runSrc W g 0).map (keepP N₂) := by
  show (runSrc W f 0 ++ runSrc W g (0 + leafCount f)).map _ = _
  have hc : ∀ vb ∈ runSrc W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) f 0 vb hvb); simpa using this.2
  rw [runSrc_zero_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro vb hvb; simp only [keepP, newC_lt (hc vb hvb)]
  · apply List.map_congr_left; intro vb _; simp only [Function.comp, keepP, shiftLB, newC_shift]

theorem keep_tgt_tensor0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    (runTgt W (.tensor f g) 0).map (keepP (newC (leafCount f) N₁ N₂)) =
      (runTgt W f 0).map (keepP N₁) ++ (runTgt W g 0).map (keepP N₂) := by
  show (runTgt W f 0 ++ runTgt W g (0 + leafCount f)).map _ = _
  have hc : ∀ vb ∈ runTgt W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runTgt_letter (ws := W) f 0 vb hvb); simpa using this.2
  rw [runTgt_zero_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left; intro vb hvb; simp only [keepP, newC_lt (hc vb hvb)]
  · apply List.map_congr_left; intro vb _; simp only [Function.comp, keepP, shiftLB, newC_shift]

theorem keep_src_comp0 (f g : CExpr S) (N₁ N₂ : ℕ × ℕ → Prop) :
    (runSrc W (.comp f g) 0).map (keepP (newC (leafCount f) N₁ N₂)) = (runSrc W f 0).map (keepP N₁) := by
  show (runSrc W f 0).map _ = _
  have hc : ∀ vb ∈ runSrc W f 0, vb.1.1 < leafCount f := fun vb hvb => by
    have := letterAt_range (runSrc_letter (ws := W) f 0 vb hvb); simpa using this.2
  apply List.map_congr_left; intro vb hvb; simp only [keepP, newC_lt (hc vb hvb)]

/-- The letters of the target of a juxtaposition are new for its new letters only where they are for its arms. -/
theorem tgt_tensor_not_new (f g : CExpr S) {N₁ N₂ : ℕ × ℕ → Prop} (h₁ : ∀ vb ∈ runTgt W f 0, ¬ N₁ vb.1)
    (h₂ : ∀ vb ∈ runTgt W g 0, ¬ N₂ vb.1) : ∀ vb ∈ runTgt W (.tensor f g) 0, ¬ newC (leafCount f) N₁ N₂ vb.1 := by
  intro vb hvb
  have hvb' : vb ∈ runTgt W f 0 ++ (runTgt W g 0).map (shiftLB (leafCount f)) := by
    rw [← runTgt_zero_add]; exact hvb
  rcases List.mem_append.mp hvb' with h | h
  · have := letterAt_range (runTgt_letter (ws := W) f 0 vb h)
    rw [newC_lt (by simpa using this.2)]; exact h₁ vb h
  · obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp h
    show ¬ newC (leafCount f) N₁ N₂ (shiftL (leafCount f) vb₀.1)
    rw [newC_shift]; exact h₂ vb₀ h0

theorem tgt_comp_not_new (f g : CExpr S) {N₁ N₂ : ℕ × ℕ → Prop} (h₂ : ∀ vb ∈ runTgt W g 0, ¬ N₂ vb.1) :
    ∀ vb ∈ runTgt W (.comp f g) 0, ¬ newC (leafCount f) N₁ N₂ vb.1 := by
  intro vb hvb
  have hvb' : vb ∈ (runTgt W g 0).map (shiftLB (leafCount f)) := by rw [← runTgt_zero_add]; exact hvb
  obtain ⟨vb₀, h0, rfl⟩ := List.mem_map.mp hvb'
  show ¬ newC (leafCount f) N₁ N₂ (shiftL (leafCount f) vb₀.1)
  rw [newC_shift]; exact h₂ vb₀ h0

theorem not_false_tgt (c : CExpr S) : ∀ vb ∈ runTgt W c 0, ¬ (fun _ : ℕ × ℕ => False) vb.1 := fun _ _ => id

theorem RunSim.tgt_length_of {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop}
    (h : RunSim W A B back NA NB) (hA : ∀ vb ∈ runTgt W A 0, ¬ NA vb.1) (hB : ∀ vb ∈ runTgt W B 0, ¬ NB vb.1) :
    (runTgt W A 0).length = (runTgt W B 0).length := by
  have e := congrArg List.length h.tgt
  rw [List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, hA vb hvb]),
    List.filter_eq_self.mpr (fun vb hvb => by simp [keepP, hB vb hvb])] at e
  simpa using e

end Patterns

section Rot

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The new letters of the middle part: those of the old map. -/
def rotMidNew (IQ xJ : CExpr S) (NX : ℕ × ℕ → Prop) : ℕ × ℕ → Prop :=
  newC (leafCount IQ) (fun _ => False) (newC (leafCount xJ) NX (fun _ => False))

end Rot

end SymPlGH.Paper.Section14Record
