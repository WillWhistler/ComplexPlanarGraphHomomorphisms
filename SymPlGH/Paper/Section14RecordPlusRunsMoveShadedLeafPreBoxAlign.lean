module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxW
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBoxChain

/-!
# The runs of the shaded doubled leaf: the target items of the rotated content (Lemma
14.39(d))

The target items of the content of a face fall into blocks, one for each item of its reading, each with as many letters
as the string of its item (`SlLegsAligned`; `Record.ContentItems`). A rotation of the content past its first item keeps
this, with the first block read last (`rotate_aligned`): the rotation cuts the target items after the first block.
So the content of `W` after the two rotations of the pipeline has its target items in blocks along the rotated reading
(`slRotItems_aligned`), and its target items are cut after the blocks of any first items of the reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

/-- **Target items in blocks along a reading**: one block for each item, with as many letters as its string. -/
def SlLegsAligned (ws : WordProgram) (ta : List Item) (rd : List RItem) : Prop :=
  ∃ bs : List (List Item), ta = bs.flatten ∧
    List.Forall₂ (fun (it : RItem) (b : List Item) => (itemsWord ws b).length = (ws.word it.node).length) rd bs

/-- **Target items in blocks are cut after the blocks of the first items.** -/
theorem SlLegsAligned.cut {ws : WordProgram} {ta : List Item} {rd₁ rd₂ : List RItem}
    (h : SlLegsAligned ws ta (rd₁ ++ rd₂)) :
    ∃ T₁ T₂, ta = T₁ ++ T₂ ∧ (itemsWord ws T₁).length = (rd₁.map fun it => (ws.word it.node).length).sum := by
  obtain ⟨bs, rfl, hf⟩ := h
  induction rd₁ generalizing bs with
  | nil => exact ⟨[], bs.flatten, by simp, by simp [itemsWord]⟩
  | cons a rd₁ ih =>
    cases bs with
    | nil => cases hf
    | cons b bs =>
      obtain ⟨hab, hf⟩ := List.forall₂_cons.mp hf
      obtain ⟨T₁, T₂, he, hl⟩ := ih bs hf
      refine ⟨b ++ T₁, T₂, by rw [List.flatten_cons, he, List.append_assoc], ?_⟩
      rw [itemsWord_app, List.length_append, hab, hl]; simp

theorem forall₂_append_sl {α β : Type} {Rl : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List α} {l₄ : List β},
      List.Forall₂ Rl l₁ l₂ → List.Forall₂ Rl l₃ l₄ → List.Forall₂ Rl (l₁ ++ l₃) (l₂ ++ l₄)
  | [], [], _, _, _, h => by simpa using h
  | _ :: _, _ :: _, _, _, .cons h₁ h₂, h => .cons h₁ (forall₂_append_sl h₂ h)

/-- **A rotation of a content past its first item keeps its target items in blocks**, with the first block last. -/
theorem rotate_aligned {R : Record} (hT : R.WellTyped K)
    (hWN : ∀ p < R.program.length, R.program.word p ≠ []) {j c k : ℕ}
    (hrot : R.exprs[j]? = some (.rotate c k)) (hcj : c < j) {ta : List Item} {a : RItem} {rd : List RItem}
    (hl : R.exprLegs K c = some ([], ta)) (ha : SlLegsAligned R.program ta (a :: rd))
    (hk : k = (R.program.word a.node).length) :
    ∃ ta', R.exprLegs K j = some ([], ta') ∧ SlLegsAligned R.program ta' (rd ++ [a]) ∧ ta'.Perm ta := by
  obtain ⟨bs, rfl, hf⟩ := ha
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? hrot
  cases bs with
  | nil => cases hf
  | cons b₀ bs' =>
    obtain ⟨hb₀, hf⟩ := List.forall₂_cons.mp hf
    obtain ⟨sc, tc, hlc, -, -, hin⟩ := hT c (by omega)
    rw [hl] at hlc
    cases hlc
    have hne : ∀ it ∈ b₀, it.word R.program ≠ [] := by
      intro it hit
      have hip := hin it (by simp [hit])
      cases it with
      | node i b =>
        have hi : i < R.program.length := hip
        cases b
        · exact hWN i hi
        · intro h
          have := congrArg List.length h
          rw [show Item.word R.program (.node i true) = WordNode.dualWord (R.program.word i) from rfl,
            dualWord_length] at this
          exact hWN i hi (List.length_eq_zero_iff.mp this)
      | wire a => simp [Item.word]
    have hsp : splitItems R.program k (b₀ ++ bs'.flatten) = some (b₀, bs'.flatten) := by
      rw [hk, ← hb₀]; exact splitItems_of_append _ _ _ hne
    refine ⟨bs'.flatten ++ b₀, ?_, ⟨bs' ++ [b₀], by simp, forall₂_append_sl hf (.cons hb₀ .nil)⟩,
      by simpa using List.perm_append_comm⟩
    rw [exprLegs_eq K R j hj, hej]
    simp only [ENode.legs, hcj, ite_true, hl, Option.bind_some, List.flatten_cons, hsp]
    simp

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The rotations of a content past its first items keep its target items in blocks**, the first items read
last. -/
theorem slRotItems_aligned {R : Record} (hT : R.WellTyped K)
    (hWN : ∀ p < R.program.length, R.program.word p ≠ []) (fl : RItem → ℕ × Bool) (hfl : ∀ it, (fl it).1 = it.node) :
    ∀ (its rest : List RItem) (rf : Record × BVForm), (slRotItems ops (its.map fl) rf).1.Extends R →
      rf.2.node < rf.1.exprs.length → (∀ it ∈ its, it.node < rf.1.program.length) →
      ∀ ta, R.exprLegs K rf.2.node = some ([], ta) → SlLegsAligned R.program ta (its ++ rest) →
      ∃ ta', R.exprLegs K (slRotItems ops (its.map fl) rf).2.node = some ([], ta') ∧
        SlLegsAligned R.program ta' (rest ++ its) ∧ ta'.Perm ta
  | [], rest, rf, _, _, _, ta, hl, ha => ⟨ta, hl, by simpa using ha, List.Perm.refl _⟩
  | a :: its, rest, rf, hR, hc, hnodes, ta, hl, ha => by
    have hstep : slRotItems ops ((a :: its).map fl) rf = slRotItems ops (its.map fl) (slRotItem ops (fl a) rf) := rfl
    rw [hstep] at hR ⊢
    obtain ⟨hext, hlt, hex⟩ := slRotItem_node_grow K ops (fl a) hc
    have hR₁ : (slRotItem ops (fl a) rf).1.Extends R := (slRotItems_extends ops _ _).trans' hR
    have hexR := hR₁.getElem?_mg hex
    have ha' : (fl a).1 = a.node := hfl a
    have hna : a.node < rf.1.program.length := hnodes a List.mem_cons_self
    obtain ⟨mR, hmR⟩ := hR₁.program
    have hkR : (slRotItem ops (fl a) rf).1.program = (slNearNode rf.1.program (fl a).1 (fl a).2).2 := by
      unfold slRotItem; rw [Record.pushExprs_program]
    have hRp : ∃ more, R.program = (slNearNode rf.1.program (fl a).1 (fl a).2).2 ++ more := ⟨mR, by rw [hmR, hkR]⟩
    obtain ⟨hqlt, hqw⟩ := word_slNearNode (R := R) rf.1.program (by rw [ha']; exact hna) (fl a).2 hRp
    have hk : ((slNearNode rf.1.program (fl a).1 (fl a).2).2.word (slNearNode rf.1.program (fl a).1 (fl a).2).1).length =
        (R.program.word a.node).length := by
      obtain ⟨more, hm⟩ := hRp
      have hq' : (slNearNode rf.1.program (fl a).1 (fl a).2).1 < (slNearNode rf.1.program (fl a).1 (fl a).2).2.length := by
        have := slNearNode_lt rf.1.program (p := (fl a).1) (by rw [ha']; exact hna) (fl a).2
        exact this
      rw [← word_prefix _ more _ hq', ← hm, hqw, dualWord_length, ha']
      unfold crossWord; split <;> simp [dualWord_length]
    obtain ⟨ta₁, hl₁, ha₁, hp₁⟩ := rotate_aligned (a := a) (rd := its ++ rest) hT hWN hexR hlt hl (by simpa using ha) hk
    obtain ⟨ta', hl', ha', hp'⟩ := slRotItems_aligned hT hWN fl hfl its (rest ++ [a]) (slRotItem ops (fl a) rf) hR
      (by have := slRotItem_exprs_length ops (fl a) rf; rw [slRotItem_node]; omega)
      (fun it hit => by
        have := hnodes it (List.mem_cons_of_mem _ hit)
        obtain ⟨m, hm⟩ := hext.program
        rw [hm, List.length_append]; omega)
      ta₁ hl₁ (by simpa using ha₁)
    exact ⟨ta', hl', by simpa using ha', hp'.trans hp₁⟩

end Rot

end SymPlGH.Paper.Section14Record
