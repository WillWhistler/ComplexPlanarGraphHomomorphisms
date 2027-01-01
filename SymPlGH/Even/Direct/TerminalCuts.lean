module

public import SymPlGH.Even.Direct.TerminalCircles
public import SymPlGH.Even.Direct.TerminalValues
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The cuts of the strands of an owner recipe

See Lemmas 14.23 and 14.34 (a circle inside an owner is cut at its first read cap), Lemma 14.37, and
Lemma 14.24 (the physical rails are auxiliary letters, whose own data create no reader variables).

The strands of an owner recipe are cut at its circle cuts and at the letters of its cap words on the rails, which no
reader reads (`Expr.ownerCut`). Every circle passes a cap (`Expr.exists_cap_of_inner`), whose letter is a read cap
letter, on a circle with a cut, or a rail letter, itself cut (`Expr.inner_meets_cut`). So every cut strand has an end
without a partner (`Expr.exists_cutFree`), and no partner is the end itself (`Expr.joinPartner_ne_self`): the values of
the ends are defined along every cut strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **The cuts of the strands of an owner recipe** (for Lemma 14.24): the letters of its cap words
that are circle cuts or rail letters. -/
def ownerCut (r : SymPlGH.Record.Direct.Expr) (y : ℕ × ℕ) : Prop :=
  y.1 ∈ capAddrs r ∧ (y ∈ circleCutsOf ws listOne tsrc rail r ∨ rail (letterOf ws y) = true)

/-- A letter both of whose ends are on the source side of its atom is a letter of a cap word. -/
theorem capAddrs_of_places : ∀ (r : SymPlGH.Record.Direct.Expr) (z : ℕ × ℕ), z.1 ∈ r.addresses →
    endPlace r (z, false) = 0 → endPlace r (z, true) = 0 → z.1 ∈ capAddrs r
  | .coupon _ s _, z, _, h1, h2 => by
      by_cases hs : z.1 = s
      · simp [endPlace, hs] at h2
      · simp [endPlace, hs] at h1
  | .identity _, _, _, _, h2 => by simp [endPlace] at h2
  | .cup _, _, _, h1, _ => by simp [endPlace] at h1
  | .cap w, z, hz, _, _ => by simpa [capAddrs, addresses] using hz
  | .comp f g, z, hz, h1, h2 => by
      by_cases hf : z.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte] at h1 h2
        exact List.mem_append_left _ (capAddrs_of_places f z hf h1 h2)
      · have hg : z.1 ∈ g.addresses := by
          rcases List.mem_append.mp hz with h | h
          · exact absurd h hf
          · exact h
        simp only [endPlace, hf, ↓reduceIte] at h1 h2
        exact List.mem_append_right _ (capAddrs_of_places g z hg h1 h2)
  | .tensor f g, z, hz, h1, h2 => by
      by_cases hf : z.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte] at h1 h2
        exact List.mem_append_left _ (capAddrs_of_places f z hf h1 h2)
      · have hg : z.1 ∈ g.addresses := by
          rcases List.mem_append.mp hz with h | h
          · exact absurd h hf
          · exact h
        simp only [endPlace, hf, ↓reduceIte] at h1 h2
        exact List.mem_append_right _ (capAddrs_of_places g z hg h1 h2)

/-- The letters of the strand of a letter of a recipe are letters of the recipe. -/
theorem positions_of_linked {r : SymPlGH.Record.Direct.Expr} {x y : ℕ × ℕ} (h : Linked ws listOne tsrc r x y)
    (hx : x ∈ positions ws r) : y ∈ positions ws r := by
  have key : ∀ a b, Linked ws listOne tsrc r a b → (a ∈ positions ws r ↔ b ∈ positions ws r) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        obtain ⟨φ, hJ⟩ := hab
        exact ⟨fun _ => (joins_mem ws listOne tsrc r hJ).2, fun _ => (joins_mem ws listOne tsrc r hJ).1⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key x y h).mp hx

/-- **Every circle of an owner recipe meets a cut** (Lemmas 14.34 and 14.37): the cap it passes is a read
cap letter, on a circle with a cut, or a rail letter, itself cut. -/
theorem inner_meets_cut {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {x : ℕ × ℕ}
    (hx : x ∈ positions ws r) (hin : InnerLetter ws listOne tsrc r x) :
    ∃ y, Linked ws listOne tsrc r x y ∧ ownerCut ws listOne tsrc rail r y := by
  obtain ⟨z, hxz, h1, h2⟩ := exists_cap_of_inner ws listOne tsrc hnd hx hin
  have hzp := positions_of_linked ws listOne tsrc hxz hx
  have hcap := capAddrs_of_places r z (addr_of_mem_positions ws hzp) h1 h2
  cases hrl : rail (letterOf ws z)
  · obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hzp
    obtain ⟨hza1, hza2⟩ := (mem_posWord ws).mp hza
    have hzc : z ∈ capLetters ws rail r := (mem_capLetters ws rail).mpr ⟨hcap, hza1 ▸ hza2, hrl⟩
    obtain ⟨y, hy, hzy⟩ := exists_circleCut ws listOne tsrc rail hzc (hin.of_linked ws listOne tsrc hxz)
    exact ⟨y, Relation.EqvGen.trans _ _ _ hxz hzy,
      ((mem_capLetters ws rail).mp ((mem_circleCutsOf ws listOne tsrc rail).mp hy).1).1, Or.inl hy⟩
  · exact ⟨z, hxz, hcap, Or.inr hrl⟩

/-- **No end is its own partner through a join**, in a recipe reading each address once whose tables continue their
letters: a bend joins two distinct outputs, since an output is never the dual of itself. -/
theorem joinPartner_ne_self : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup →
    TablesContinue ws listOne tsrc r → ∀ e, joinPartner ws listOne tsrc r e ≠ some e
  | .coupon l s t, _, hC, e, h => by
      simp only [joinPartner] at h
      split_ifs at h with hl h1 h2
      · split at h
        · rename_i i hi
          split_ifs at h with h3 h4
          · have := congrArg Prod.snd (Option.some.inj h)
            simp [h1.2.1] at this
          · have he := Option.some.inj h
            have hj : e.1.2 = i - (ws.word s).length := by rw [← he]
            have hlet := hC hl e.1.2 h1.2.2 i (by omega) hi
            simp only [h3, ↓reduceIte] at hlet
            rw [← hj] at hlet
            have := congrArg Prod.snd hlet
            simp at this
        · exact absurd h (by simp)
      · obtain ⟨j, -, hj⟩ := Option.map_eq_some_iff.mp h
        have := congrArg Prod.snd hj
        simp [h2.2.1] at this
  | .identity _, _, _, _, h => by simp [joinPartner] at h
  | .cup _, _, _, _, h => by simp [joinPartner] at h
  | .cap _, _, _, _, h => by simp [joinPartner] at h
  | .comp f g, hnd, hC, e, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_comp] at h
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          rw [h] at hfe
          exact joinPartner_ne_self f hf hC.1 e hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          cases hge : joinPartner ws listOne tsrc g e with
          | some e₂ =>
              rw [hge, Option.orElse_some, Option.some.injEq] at h
              rw [h] at hge
              exact joinPartner_ne_self g hg hC.2 e hge
          | none =>
              rw [hge, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · exact disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws h1)
                  (mem_positions_of_srcEnds ws (List.mem_of_getElem? h))
              · exact disjoint_positions_append ws hnd (mem_positions_of_tgtEnds ws (List.mem_of_getElem? h))
                  (mem_positions_of_srcEnds ws h2)
  | .tensor f g, hnd, hC, e, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_tensor] at h
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          rw [h] at hfe
          exact joinPartner_ne_self f hf hC.1 e hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          exact joinPartner_ne_self g hg hC.2 e h

/-- **No end is its own cut partner.** -/
theorem cutPartner_ne_self {Cut : ℕ × ℕ → Prop} {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hC : TablesContinue ws listOne tsrc r) : ∀ u e, cutPartner ws listOne tsrc Cut r u e ≠ some e
  | true, e, h => by
      unfold cutPartner at h
      by_cases hc : Cut e.1
      · simp [hc] at h
      · simp only [↓reduceIte, hc, Option.some.injEq] at h
        have := congrArg Prod.snd h
        simp at this
  | false, e, h => by
      simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at h
      exact joinPartner_ne_self ws listOne tsrc r hnd hC e h

/-- **Every cut strand of an owner recipe has an end without a partner** (Lemma 14.34): a cut strand all of whose ends
have partners would be a circle meeting no cut; an end off the positions has no partner through a join. -/
theorem exists_cutFree {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (e : (ℕ × ℕ) × Bool) :
    ∃ a, CutFree ws listOne tsrc (ownerCut ws listOne tsrc rail r) r a ∧
      CutLinked ws listOne tsrc (ownerCut ws listOne tsrc rail r) r e a := by
  by_cases he : e.1 ∈ positions ws r
  swap
  · refine ⟨e, Or.inl ?_, Relation.EqvGen.refl _⟩
    simp only [cutPartner, Bool.false_eq_true, ↓reduceIte]
    exact joinPartner_eq_none_of_not_mem ws listOne tsrc he
  by_contra hno
  push Not at hno
  set Cut := ownerCut ws listOne tsrc rail r with hCut
  -- every end of the cut strand has both partners
  have hboth : ∀ a, CutLinked ws listOne tsrc Cut r e a → ¬ Cut a.1 ∧ joinPartner ws listOne tsrc r a ≠ none := by
    intro a ha
    have hnf := hno a
    unfold CutFree at hnf
    by_cases hc : Cut a.1
    · exact absurd ha (hnf (Or.inr (by simp [cutPartner, hc])))
    · refine ⟨hc, fun hj => ?_⟩
      exact absurd ha (hnf (Or.inl (by simpa [cutPartner] using hj)))
  -- so the cut strand contains every end of the strand
  have hS : ∀ y, Linked ws listOne tsrc r e.1 y → ∀ b, CutLinked ws listOne tsrc Cut r e (y, b) := by
    have hlet : ∀ y b, CutLinked ws listOne tsrc Cut r e (y, b) → ∀ b', CutLinked ws listOne tsrc Cut r e (y, b') := by
      intro y b h b'
      by_cases hbb : b' = b
      · rw [hbb]
        exact h
      · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        subst hb'
        refine Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.rel _ _ ⟨true, ?_⟩)
        simp [cutPartner, (hboth _ h).1]
    have key : ∀ a c, Linked ws listOne tsrc r a c →
        ((∀ b, CutLinked ws listOne tsrc Cut r e (a, b)) ↔ ∀ b, CutLinked ws listOne tsrc Cut r e (c, b)) := by
      intro a c hac
      induction hac with
      | rel a c hac =>
          obtain ⟨φ, hJ⟩ := hac
          obtain ⟨a0, c0, hj⟩ := joins_joinPartner ws listOne tsrc r hnd hJ
          have hj' := joinPartner_inv ws listOne tsrc r hnd hT hj
          refine ⟨fun h => hlet c c0 ?_, fun h => hlet a a0 ?_⟩
          · exact Relation.EqvGen.trans _ _ _ (h a0) (Relation.EqvGen.rel _ _ ⟨false, by simpa [cutPartner] using hj⟩)
          · exact Relation.EqvGen.trans _ _ _ (h c0) (Relation.EqvGen.rel _ _ ⟨false, by simpa [cutPartner] using hj'⟩)
      | refl a => exact Iff.rfl
      | symm a c _ ih => exact ih.symm
      | trans a c d _ _ ih1 ih2 => exact ih1.trans ih2
    intro y hy
    refine (key e.1 y hy).mp (hlet e.1 e.2 ?_)
    exact Relation.EqvGen.refl _
  -- the strand is a circle meeting no cut
  have hin : InnerLetter ws listOne tsrc r e.1 := fun y hy b => (hboth _ (hS y hy b)).2
  obtain ⟨y, hy, hcut⟩ := inner_meets_cut ws listOne tsrc rail hnd he hin
  exact (hboth _ (hS y hy false)).1 hcut

end Expr

end SymPlGH.Record.Direct
