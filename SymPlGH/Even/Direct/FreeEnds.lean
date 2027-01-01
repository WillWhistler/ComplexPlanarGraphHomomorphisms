module

public import SymPlGH.Even.Direct.StartRepProgram
public import SymPlGH.Even.Direct.RetireOwnerConn

/-!
# The ends of a typed recipe without a partner

Lemma 14.23 (a strand ends at a leg of a bounded coupon other than a continuation, or at the current argument of a
transport, unless it is a circle; every composition inside a recipe joins equal words). In a typed
recipe reading distinct addresses, an end of a letter
without a partner through a join is a place of its source or of its target, or an inner end of one of its coupons
without a partner through the join of the table of the coupon (`InnerFree`, `free_classify`): the identities, the cups
and the caps have only ends on their source and target, and every composition pairs the target of its first factor
with the source of its second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **An inner end of a coupon without a partner** (Section 14): the first end of a letter of its target or the second
end of a letter of its source, without a partner through the join of its table. -/
def InnerFree (c : ℕ × ℕ × ℕ) (e : (ℕ × ℕ) × Bool) : Prop :=
  ((e.1.1 = c.2.2 ∧ e.1.2 < (ws.word c.2.2).length ∧ e.2 = false) ∨
      (e.1.1 = c.2.1 ∧ e.1.2 < (ws.word c.2.1).length ∧ e.2 = true)) ∧
    joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = none

variable {ws listOne tsrc}

/-- An `orElse` that gives nothing has both options empty. -/
theorem eq_none_of_orElse {α : Type} {o : Option α} {f : Unit → Option α} (h : o.orElse f = none) :
    o = none ∧ f () = none := by
  cases o with
  | none => exact ⟨rfl, h⟩
  | some a => exact absurd h (by simp [Option.orElse])

/-- An end at a position of a word with the given bit lies in the tagged positions. -/
theorem mem_posWord_map {w : ℕ} {e : (ℕ × ℕ) × Bool} (b : Bool) (he : e.1 ∈ posWord ws w) (heb : e.2 = b) :
    e ∈ (posWord ws w).map fun x => (x, b) :=
  List.mem_map.mpr ⟨e.1, he, by rw [← heb]⟩

/-- **The ends of a typed recipe without a partner** (Section 14): places of its source or of its target, or
inner ends of its coupons without a partner. -/
theorem free_classify : ∀ r : SymPlGH.Record.Direct.Expr, r.Typed ws → r.addresses.Nodup →
    ∀ e : (ℕ × ℕ) × Bool, e.1 ∈ positions ws r → joinPartner ws listOne tsrc r e = none →
      e ∈ srcEnds ws r ∨ e ∈ tgtEnds ws r ∨ ∃ c ∈ recipeTriples r, InnerFree ws listOne tsrc c e
  | .coupon l s t, _, _, e, he, hj => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at he
      rcases he with hs | ht
      · obtain ⟨h1, h2⟩ := (mem_posWord ws).mp hs
        cases hb : e.2
        · exact Or.inl (mem_posWord_map false hs hb)
        · exact Or.inr (Or.inr ⟨(l, s, t), List.mem_singleton_self _, Or.inr ⟨h1, h1 ▸ h2, hb⟩, hj⟩)
      · obtain ⟨h1, h2⟩ := (mem_posWord ws).mp ht
        cases hb : e.2
        · exact Or.inr (Or.inr ⟨(l, s, t), List.mem_singleton_self _, Or.inl ⟨h1, h1 ▸ h2, hb⟩, hj⟩)
        · refine Or.inr (Or.inl ?_)
          unfold tgtEnds tgtPos
          rw [List.map_map]
          exact List.mem_map.mpr ⟨e.1, ht, Prod.ext rfl hb.symm⟩
  | .identity w, _, _, e, he, _ => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      cases hb : e.2
      · exact Or.inl (mem_posWord_map false he hb)
      · refine Or.inr (Or.inl ?_)
        unfold tgtEnds tgtPos
        rw [List.map_map]
        exact List.mem_map.mpr ⟨e.1, he, Prod.ext rfl hb.symm⟩
  | .cup w, _, _, e, he, _ => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      refine Or.inr (Or.inl ?_)
      unfold tgtEnds tgtPos
      rw [List.map_append, List.mem_append]
      cases hb : e.2
      · exact Or.inr (List.mem_map.mpr ⟨(e.1, true), List.mem_reverse.mpr (mem_posWord_map true he rfl),
          Prod.ext rfl hb.symm⟩)
      · exact Or.inl (List.mem_map.mpr ⟨(e.1, false), mem_posWord_map false he rfl, Prod.ext rfl hb.symm⟩)
  | .cap w, _, _, e, he, _ => by
      simp only [positions, addresses, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
      refine Or.inl ?_
      unfold srcEnds srcPos
      rw [List.mem_append]
      cases hb : e.2
      · exact Or.inr (mem_posWord_map false he hb)
      · exact Or.inl (List.mem_reverse.mpr (mem_posWord_map true he hb))
  | .comp f g, ⟨hf, hg, hfg⟩, hnd, e, he, hj => by
      have hndf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hndg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hlen : (tgtEnds ws f).length = (srcEnds ws g).length := by
        unfold tgtEnds srcEnds
        rw [List.length_map, length_tgtPos, length_srcPos, tgtLen_eq_length, srcLen_eq_length, hfg]
      rw [joinPartner_comp] at hj
      obtain ⟨hjf, hj2⟩ := eq_none_of_orElse hj
      obtain ⟨hjg, hjm⟩ := eq_none_of_orElse hj2
      have hdis : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb =>
        List.disjoint_of_nodup_append hnd ha hb
      simp only [positions, addresses, List.flatMap_append, List.mem_append] at he
      rcases he with hpf | hpg
      · rcases free_classify f hf hndf e hpf hjf with h | h | ⟨c, hc, hi⟩
        · exact Or.inl h
        · exfalso
          rw [ite_eq_left h] at hjm
          have hlt : (tgtEnds ws f).idxOf e < (srcEnds ws g).length := hlen ▸ List.idxOf_lt_length_of_mem h
          rw [List.getElem?_eq_getElem hlt] at hjm
          exact Option.some_ne_none _ hjm
        · exact Or.inr (Or.inr ⟨c, List.mem_append_left _ hc, hi⟩)
      · rcases free_classify g hg hndg e hpg hjg with h | h | ⟨c, hc, hi⟩
        · exfalso
          have hnt : e ∉ tgtEnds ws f := fun ht => by
            have h1 := mem_positions_of_tgtEnds ws ht
            have ha : e.1.1 ∈ f.addresses := addr_of_mem_positions ws h1
            have hb : e.1.1 ∈ g.addresses := addr_of_mem_positions ws hpg
            exact hdis _ ha hb
          rw [ite_eq_right hnt, ite_eq_left h] at hjm
          have hlt : (srcEnds ws g).idxOf e < (tgtEnds ws f).length := hlen ▸ List.idxOf_lt_length_of_mem h
          rw [List.getElem?_eq_getElem hlt] at hjm
          exact Option.some_ne_none _ hjm
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨c, List.mem_append_right _ hc, hi⟩)
  | .tensor f g, ⟨hf, hg⟩, hnd, e, he, hj => by
      have hndf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hndg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_tensor] at hj
      obtain ⟨hjf, hjg⟩ := eq_none_of_orElse hj
      simp only [positions, addresses, List.flatMap_append, List.mem_append] at he
      rcases he with hpf | hpg
      · rcases free_classify f hf hndf e hpf hjf with h | h | ⟨c, hc, hi⟩
        · exact Or.inl (List.mem_append_left _ h)
        · refine Or.inr (Or.inl ?_)
          unfold tgtEnds at h ⊢
          simp only [tgtPos, List.map_append, List.mem_append]
          exact Or.inl h
        · exact Or.inr (Or.inr ⟨c, List.mem_append_left _ hc, hi⟩)
      · rcases free_classify g hg hndg e hpg hjg with h | h | ⟨c, hc, hi⟩
        · exact Or.inl (List.mem_append_right _ h)
        · refine Or.inr (Or.inl ?_)
          unfold tgtEnds at h ⊢
          simp only [tgtPos, List.map_append, List.mem_append]
          exact Or.inr h
        · exact Or.inr (Or.inr ⟨c, List.mem_append_right _ hc, hi⟩)

end Expr

end SymPlGH.Record.Direct
