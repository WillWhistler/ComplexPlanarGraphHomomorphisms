module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReps
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotContentChains

/-!
# A content inside the merged content (Theorem 14.10, `The diagram`)

`Embeds X o c`: the leaves and the composites of `X`, numbered from `o`, are leaves and composites of `c`, at every
first leaf. It holds for the two arms of a composite and of a juxtaposition, for the content of a rotation
(`embeds_rotE`) and of a closing, and passes along (`Embeds.trans`). Then an occurrence of a node in `X` is an
occurrence in `c` moved by `o`, and so is a step of a chain (`Embeds.occAt`, `Embeds.chainStep`). The contents of
the two faces lie inside the merged content (`embeds_mgZ6_B`, `embeds_mgZ6_D`), at the places of the occurrences
inherited from them (`MgInh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- **The expression `X`, its leaves numbered from `o`, inside `c`.** -/
def Embeds (X : CExpr S) (o : ℕ) (c : CExpr S) : Prop :=
  ∀ o', (∀ e ∈ leavesFrom X (o + o'), e ∈ leavesFrom c o') ∧ ∀ pr ∈ compPairs W X (o + o'), pr ∈ compPairs W c o'

variable {W}

theorem Embeds.refl (X : CExpr S) : Embeds W X 0 X := fun o' => by
  simp only [Nat.zero_add]; exact ⟨fun _ h => h, fun _ h => h⟩

theorem Embeds.trans {X c d : CExpr S} {o o₂ : ℕ} (h₁ : Embeds W X o c) (h₂ : Embeds W c o₂ d) :
    Embeds W X (o + o₂) d := fun o' => by
  have e : o + o₂ + o' = o + (o₂ + o') := by omega
  rw [e]
  exact ⟨fun x hx => (h₂ o').1 _ ((h₁ (o₂ + o')).1 x hx), fun x hx => (h₂ o').2 _ ((h₁ (o₂ + o')).2 x hx)⟩

theorem embeds_comp_left (f g : CExpr S) : Embeds W f 0 (.comp f g) := fun o' => by
  simp only [Nat.zero_add, leavesFrom, compPairs, List.mem_append, List.mem_cons]
  exact ⟨fun _ h => .inl h, fun _ h => .inr (.inl h)⟩

theorem embeds_comp_right (f g : CExpr S) : Embeds W g (leafCount f) (.comp f g) := fun o' => by
  simp only [leavesFrom, compPairs, List.mem_append, List.mem_cons, Nat.add_comm (leafCount f) o']
  exact ⟨fun _ h => .inr h, fun _ h => .inr (.inr h)⟩

theorem embeds_tensor_left (f g : CExpr S) : Embeds W f 0 (.tensor f g) := fun o' => by
  simp only [Nat.zero_add, leavesFrom, compPairs, List.mem_append]
  exact ⟨fun _ h => .inl h, fun _ h => .inl h⟩

theorem embeds_tensor_right (f g : CExpr S) : Embeds W g (leafCount f) (.tensor f g) := fun o' => by
  simp only [leavesFrom, compPairs, List.mem_append, Nat.add_comm (leafCount f) o']
  exact ⟨fun _ h => .inr h, fun _ h => .inr h⟩

/-- **An occurrence of `X` is an occurrence of `c`, moved.** -/
theorem Embeds.occAt {X c : CExpr S} {o Q : ℕ} (h : Embeds W X o c) {B : OccBlock} (hB : OccAt W X Q B) :
    OccAt W c Q (shiftB o B) := by
  obtain ⟨e, he, h1, bp, hbp, h2, h3⟩ := hB
  have hm : (e.1 + o, e.2) ∈ leavesFrom X o := by rw [leavesFrom_offset]; exact List.mem_map.mpr ⟨_, he, rfl⟩
  exact ⟨(e.1 + o, e.2), (h 0).1 _ (by rw [Nat.add_zero]; exact hm), by simp [shiftB, h1], bp, hbp, h2, h3⟩

/-- **A step of a chain of `X` is a step of `c`, moved.** -/
theorem Embeds.chainStep {X c : CExpr S} {o Q : ℕ} (h : Embeds W X o c) {B B' : OccBlock}
    (hs : ChainStep W X Q B B') : ChainStep W c Q (shiftB o B) (shiftB o B') := by
  rcases hs with ⟨l, s, t, hl, hleaf, hp0, hp1, hj⟩ | ⟨T, Sr, hT, hk⟩
  · left
    refine ⟨l, s, t, ?_, by simp [shiftB, hleaf], hp0, hp1, fun p hp => ?_⟩
    · have hm : (B.leaf + o, CExpr.table l s t) ∈ leavesFrom X o := by
        rw [leavesFrom_offset]; exact List.mem_map.mpr ⟨_, hl, rfl⟩
      exact (h 0).1 _ (by rw [Nat.add_zero]; exact hm)
    · obtain ⟨j, hj', e1, e2, e3⟩ := hj p hp
      refine ⟨j, hj', ?_, ?_, e3⟩
      · rw [show blockLetter W Q (shiftB o B') p = shiftL o (blockLetter W Q B' p) from rfl, e1]; rfl
      · rw [show blockLetter W Q (shiftB o B) p = shiftL o (blockLetter W Q B p) from rfl, e2]; rfl
  · right
    refine ⟨T.map (shiftL o), Sr.map (shiftL o), ?_, fun p hp => ?_⟩
    · have hm : (T.map (shiftL o), Sr.map (shiftL o)) ∈ compPairs W X o := by
        rw [compPairs_offset W X]; exact List.mem_map.mpr ⟨_, hT, rfl⟩
      exact (h 0).2 _ (by rw [Nat.add_zero]; exact hm)
    · obtain ⟨k, h1, h2⟩ := hk p hp
      exact ⟨k, by rw [List.getElem?_map, h1]; rfl, by rw [List.getElem?_map, h2]; rfl⟩

theorem shiftB_shiftB (a b : ℕ) (B : OccBlock) : shiftB a (shiftB b B) = shiftB (b + a) B := by
  simp only [shiftB, Nat.add_assoc]

section Merge

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem embeds_rotE (X : CExpr P.R.signature) (Y C : List (ℕ × Bool)) :
    Embeds (Cat.plusProgram ws) X (Cat.rotD ws Y) (Cat.rotE ws X Y C) := by
  have e : Cat.rotD ws Y = 0 + leafCount (Cat.idPorts ws (dualPorts Y)) + 0 +
      leafCount (Cat.cupPorts ws (dualPorts Y)) := by
    simp only [PlusCatalogue.rotD]; omega
  rw [e]
  exact ((((embeds_tensor_left _ _).trans (embeds_tensor_right _ _)).trans (embeds_comp_left _ _)).trans
    (embeds_comp_right _ _))

theorem embeds_rotO (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (X : CExpr P.R.signature) :
    Embeds (Cat.plusProgram ws) X (Cat.rotOShift ws o) (Cat.rotO ws o X) := by
  cases o with
  | none => exact Embeds.refl X
  | some YC => exact embeds_rotE X YC.1 YC.2

theorem embeds_closeO (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (X : CExpr P.R.signature) :
    Embeds (Cat.plusProgram ws) X 0 (Cat.closeO ws o X) := by
  cases o with
  | none => exact Embeds.refl X
  | some t => exact embeds_comp_left _ _

variable (xB xD : CExpr P.R.signature) (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
  (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))

/-- **The content of the face beyond inside the merged content**, at the places of its inherited occurrences. -/
theorem embeds_mgZ6_B : Embeds (Cat.plusProgram ws) xB (Cat.rotOShift ws o₁ + Cat.rotOShift ws o₅)
    (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) := by
  have e : Cat.rotOShift ws o₁ + Cat.rotOShift ws o₅ =
      Cat.rotOShift ws o₁ + 0 + 0 + Cat.rotOShift ws o₅ + 0 := by omega
  rw [e]
  exact ((((embeds_rotO o₁ xB).trans (embeds_tensor_left _ _)).trans (embeds_closeO o₃ _)).trans
    (embeds_rotO o₅ _)).trans (embeds_closeO o₆ _)

/-- **The content of the disk inside the merged content**, at the places of its inherited occurrences. -/
theorem embeds_mgZ6_D : Embeds (Cat.plusProgram ws) xD
    (Cat.rotOShift ws o₂ + leafCount (Cat.rotO ws o₁ xB) + Cat.rotOShift ws o₅)
    (mgZ6 Cat ws xB xD o₁ o₂ o₅ o₃ o₆) := by
  have e : Cat.rotOShift ws o₂ + leafCount (Cat.rotO ws o₁ xB) + Cat.rotOShift ws o₅ =
      Cat.rotOShift ws o₂ + leafCount (Cat.rotO ws o₁ xB) + 0 + Cat.rotOShift ws o₅ + 0 := by omega
  rw [e]
  exact ((((embeds_rotO o₂ xD).trans (embeds_tensor_right _ _)).trans (embeds_closeO o₃ _)).trans
    (embeds_rotO o₅ _)).trans (embeds_closeO o₆ _)

end Merge

end SymPlGH.Paper.Section14Record
