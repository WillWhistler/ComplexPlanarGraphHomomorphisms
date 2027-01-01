module

public import SymPlGH.Paper.Section14RecordPlusRunsChainProj
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsFuel

/-!
# The pieces of a ribbon cover its occurrences (Lemma 14.40, (R3))

Every occurrence of a flattened node `X` in `D⁺` is a direct root of `X` or the block of a child slot of `X` inside an
occurrence of a flattened parent (`occAt_cover`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A slot of `X` is a child slot that `flatSlots` lists.** -/
theorem slotAt_flatSlots {i X d : ℕ} {b : Bool} (hs : SlotAt (Record.tws Cat K r) i X d b) (hi : i < Cat.n0 r.program) :
    ∃ c, (i, c) ∈ Record.flatSlots Cat K r X ∧ Record.slotOf Cat K r i c = some (X, d, b) := by
  obtain ⟨hXi, -⟩ := slotAt_len _ hs
  have mem : ∀ c, c ∈ [0, 1] → Record.slotOf Cat K r i c = some (X, d, b) →
      (i, c) ∈ Record.flatSlots Cat K r X := by
    intro c hc hsl
    simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map, decide_eq_true_eq]
    exact ⟨i, ⟨hi, hXi⟩, c, ⟨hc, by rw [hsl]; rfl⟩, rfl⟩
  rcases hs with ⟨a, a', hc, ⟨rfl, ha, rfl, rfl⟩ | ⟨rfl, ha', rfl, rfl⟩⟩ | ⟨hd, hX, rfl, rfl⟩
  · have hsl : Record.slotOf Cat K r i 0 = some (X, 0, false) := by unfold Record.slotOf; rw [hc]; rfl
    exact ⟨0, mem 0 (by simp) hsl, hsl⟩
  · have hsl : Record.slotOf Cat K r i 1 =
        some (X, if a < i then ((Record.tws Cat K r).word a).length else 0, false) := by
      unfold Record.slotOf; rw [hc]; rfl
    exact ⟨1, mem 1 (by simp) hsl, hsl⟩
  · have hsl : Record.slotOf Cat K r i 0 = some (X, 0, true) := by unfold Record.slotOf; rw [hd]; rfl
    exact ⟨0, mem 0 (by simp) hsl, hsl⟩

/-- **Every occurrence of a flattened node is a direct root or lies in an occurrence of a flattened parent.** -/
theorem occAt_cover {X : ℕ} (hX : X < Cat.n0 r.program) {B : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) :
    B ∈ Record.directRoots Cat K r X ∨
      ∃ ic ∈ Record.flatSlots Cat K r X, ∃ s : ℕ × ℕ × Bool, Record.slotOf Cat K r ic.1 ic.2 = some s ∧
        ∃ B', OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 ic.1 B' ∧
          B = subBlock (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 B' := by
  obtain ⟨e, he, hel, bp, hbp, hbpo, hkd⟩ := hB
  simp only [portOccs, List.mem_map] at hkd
  obtain ⟨k, hk, hkB⟩ := hkd
  rcases subOcc_cover _ (Cat.n0 r.program) hX bp.2.1 k hk with hr | ⟨i, d, b, k', hs, hin, hk', rfl⟩
  · left
    unfold Record.directRoots
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨e, he, bp, hbp, (X, k.1, k.2), ⟨hr, rfl⟩, ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := B
    simp only at hel hbpo
    subst hel hbpo
    cases hp : bp.2.2 <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hkB ⊢ <;> simp_all [Record.flen]
  · right
    obtain ⟨c, hic, hsl⟩ := slotAt_flatSlots Cat K r hs hin
    obtain ⟨hXi, hlen⟩ := slotAt_len _ hs
    have hb1 := subOcc_inside i _ _ k' hk'
    let kk : ℕ × Bool := if bp.2.2 then (((Record.tws Cat K r).word bp.2.1).length - k'.1 -
        ((Record.tws Cat K r).word i).length, !k'.2) else k'
    refine ⟨(i, c), hic, (X, d, b), hsl, OccBlock.mk e.1 bp.1 kk.1 kk.2, ⟨e, he, rfl, bp, hbp, rfl, ?_⟩, ?_⟩
    · simp only [portOccs, List.mem_map]
      exact ⟨k', hk', rfl⟩
    · obtain ⟨b1, b2, b3, b4⟩ := B
      simp only at hel hbpo
      subst hel hbpo
      obtain ⟨k1, k2⟩ := k'
      simp only [compOcc] at hkB hb1
      simp only [kk, subBlock, Record.flen, OccBlock.mk.injEq, true_and]
      by_cases hp : bp.2.2 <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at hkB ⊢ <;>
        simp only [Prod.mk.injEq] at hkB <;> obtain ⟨h1, h2⟩ := hkB <;> subst h1 h2 <;>
        cases k2 <;> cases b <;> simp <;> omega

end SymPlGH.Paper.Section14Record
