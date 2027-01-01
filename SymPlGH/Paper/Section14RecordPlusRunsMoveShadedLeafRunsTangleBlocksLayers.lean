module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxBridge

/-!
# Occurrences carried down through a composite (Lemma 14.40, (R3); Lemma 14.22)

Chains read from the leaf `o` are the chains read from `0`, moved (`ChainX.offset`). When every occurrence of the
first arm of a composite is chained to its target, every occurrence at that target passes by a band into the second
arm, and every occurrence of the second arm is chained to its target, every occurrence of the composite is chained to
its target (`FreshRepX.compDown`): the occurrences are carried down, layer by layer, to the target of the box.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem CrossO.offset {c : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : CrossO Cat ws c 0 Q B B') :
    CrossO Cat ws c o Q (shiftB o B) (shiftB o B') := by
  obtain ⟨l, s, t, hm, h1, h2, h3, hj⟩ := h
  refine ⟨l, s, t, ?_, by simp [shiftB, h1], h2, h3, fun p hp => ?_⟩
  · rw [leavesFrom_offset]; exact List.mem_map.mpr ⟨_, hm, rfl⟩
  · obtain ⟨j, hj', e1, e2, e3⟩ := hj p hp
    refine ⟨j, hj', ?_, ?_, e3⟩
    · simp only [blockLetter, shiftB] at e1 ⊢; rw [Prod.mk.injEq] at e1 ⊢; exact ⟨by omega, e1.2⟩
    · simp only [blockLetter, shiftB] at e2 ⊢; rw [Prod.mk.injEq] at e2 ⊢; exact ⟨by omega, e2.2⟩

/-- **Chains read from the leaf `o`** are the chains read from `0`, moved. -/
theorem ChainX.offset {c : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainX Cat ws c 0 Q B B') :
    ChainX Cat ws c o Q (shiftB o B) (shiftB o B') := by
  induction h with
  | rel a b hab =>
    refine Relation.EqvGen.rel _ _ ⟨(OccAtO.offset_iff c o Q a).mpr hab.1, (OccAtO.offset_iff c o Q b).mpr hab.2.1, ?_⟩
    rcases hab.2.2 with h | h
    · exact .inl h.offset
    · exact .inr h.offset
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A target block of the second arm of a composite is a target block of the composite. -/
theorem TgtBlockAt.comp_right {f g : CExpr P.R.signature} {W : List (ℕ × Bool)} {Q : ℕ} {TB : OccBlock}
    {L : List (ℕ × Bool)} {w : ℕ × Bool} {R : List (ℕ × Bool)} {kd : ℕ × Bool}
    (h : TgtBlockAt (Cat := Cat) (ws := ws) g W Q TB L w R kd) :
    TgtBlockAt (Cat := Cat) (ws := ws) (.comp f g) W Q (shiftB (leafCount f) TB) L w R kd := by
  obtain ⟨hW, hk, hTB, hlet⟩ := h
  refine ⟨hW, hk, OccAtO.comp_right (by rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q TB).mpr hTB),
    fun p hp => ?_⟩
  rw [tgtL_comp, Nat.zero_add, tgtL_offset Cat ws g, List.getElem?_map, hlet p hp]
  rfl

/-- **Occurrences carried down through a composite** (see the head of the file). -/
theorem FreshRepX.compDown {f g : CExpr P.R.signature} {Wf Wg : List (ℕ × Bool)} {Q : ℕ}
    (hf : FreshRepX Cat ws f Wf Q) (hg : FreshRepX Cat ws g Wg Q)
    (hdown : ∀ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) f Wf Q TB L w R kd →
      ∃ B', OccAtO Cat ws g 0 Q B' ∧ StepO Cat ws (.comp f g) 0 Q TB (shiftB (leafCount f) B')) :
    FreshRepX Cat ws (.comp f g) Wg Q := by
  have lift : ∀ {X Y : OccBlock}, ChainX Cat ws g 0 Q X Y →
      ChainX Cat ws (.comp f g) 0 Q (shiftB (leafCount f) X) (shiftB (leafCount f) Y) :=
    fun hc => ChainX.comp_right (by rw [Nat.zero_add]; exact ChainX.offset hc)
  have unshift : ∀ B, OccAtO Cat ws g (0 + leafCount f) Q B →
      ∃ B₀, OccAtO Cat ws g 0 Q B₀ ∧ B = shiftB (leafCount f) B₀ := by
    intro B h
    have hle : leafCount f ≤ B.leaf := by
      have := (occ_leaf_range h).1; simp only [Nat.zero_add] at this; exact this
    refine ⟨⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩, ?_, ?_⟩
    · apply (OccAtO.offset_iff g (leafCount f) Q _).mp
      have e : shiftB (leafCount f) ⟨B.leaf - leafCount f, B.port, B.off, B.rev⟩ = B := by
        simp only [shiftB]; congr 1; omega
      rw [e]; rw [Nat.zero_add] at h; exact h
    · obtain ⟨l, pt, off, rev⟩ := B
      simp only [shiftB] at hle ⊢; congr 1; omega
  intro B hB
  rcases hB.of_comp with h | h
  · obtain ⟨L, w, R, kd, TB, ht, hc⟩ := hf B h
    obtain ⟨B', hB', hst⟩ := hdown L w R kd TB ht
    obtain ⟨L', w', R', kd', TB', ht', hc'⟩ := hg B' hB'
    refine ⟨L', w', R', kd', _, ht'.comp_right, hc.comp_left.trans _ _ _ ?_⟩
    refine (Relation.EqvGen.rel _ _ ⟨ht.2.2.1.comp_left, OccAtO.comp_right (by
      rw [Nat.zero_add]; exact (OccAtO.offset_iff g _ Q B').mpr hB'), .inl hst⟩).trans _ _ _ (lift hc')
  · obtain ⟨B₀, hB₀, rfl⟩ := unshift B h
    obtain ⟨L', w', R', kd', TB', ht', hc'⟩ := hg B₀ hB₀
    exact ⟨L', w', R', kd', _, ht'.comp_right, lift hc'⟩

end SymPlGH.Paper.Section14Record
