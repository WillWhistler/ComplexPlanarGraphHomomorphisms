module

public import SymPlGH.Even.Direct.TerminalCuts
public import SymPlGH.Even.Direct.TerminalFlow

/-!
# The factors of the steps of the strands of a recipe

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`).

A step of a strand through a join of a recipe carries its value by a factor (`joinFactor`): up across the middle word
of a composite, by the multiplier of the place of the second arm it enters (`srcMult`); down, by its inverse; inside a
table, unchanged. The factor of a step back is the inverse of the factor of the step forth (`joinFactor_inv`). Values on
the ends carried by these factors, equal on the two ends of every letter off the cap words and agreeing with the members
of the creators, satisfy the laws of the flow (`flowLaws_of_vals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Factors

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The factor of a step of a strand through a join of a recipe** (the variable offset `offV`): up across the middle
word of a composite, the multiplier of the place of the second arm it enters; down, its inverse; inside a table, one. -/
def joinFactor : Recipe → ℕ → (ℕ × ℕ) × Bool → AccTerm
  | .comp f g, offV, e =>
      if (Expr.joinPartner ws0 listOne tsrc f e).isSome then joinFactor f offV e
      else if (Expr.joinPartner ws0 listOne tsrc g e).isSome then
        joinFactor g (offV + nVars (recipeC NT ws ra cutsAt f)) e
      else if e ∈ Expr.tgtEnds ws0 f then
        srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) ((Expr.tgtEnds ws0 f).idxOf e)
      else .inv (srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f))
        ((Expr.srcEnds ws0 g).idxOf e))
  | .tensor f g, offV, e =>
      if (Expr.joinPartner ws0 listOne tsrc f e).isSome then joinFactor f offV e
      else joinFactor g (offV + nVars (recipeC NT ws ra cutsAt f)) e
  | _, _, _ => .one

/-- Every term is the same as itself. -/
theorem AccSame.refl (a : AccTerm) : AccSame a a := fun _ _ _ _ => rfl

/-- Being the same term is symmetric. -/
theorem AccSame.symm {a b : AccTerm} (h : AccSame a b) : AccSame b a := fun _ _ leaf fr => (h _ leaf fr).symm

/-- Being the same term is transitive. -/
theorem AccSame.trans {a b c : AccTerm} (h : AccSame a b) (h' : AccSame b c) : AccSame a c :=
  fun _ _ leaf fr => (h _ leaf fr).trans (h' _ leaf fr)

/-- **The factor of a step back is the inverse of the factor of the step forth.** -/
theorem joinFactor_inv : ∀ (r : Recipe) (offV : ℕ), r.addresses.Nodup → r.TablesOnce ws0 listOne tsrc →
    ∀ {e e' : (ℕ × ℕ) × Bool}, Expr.joinPartner ws0 listOne tsrc r e = some e' →
      AccSame (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e')
        (.inv (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e))
  | .coupon _ _ _, _, _, _, _, _, _ => fun _ _ => by simp [joinFactor, AccTerm.eval]
  | .identity _, _, _, _, _, _, h => by simp [Expr.joinPartner] at h
  | .cup _, _, _, _, _, _, h => by simp [Expr.joinPartner] at h
  | .cap _, _, _, _, _, _, h => by simp [Expr.joinPartner] at h
  | .comp f g, offV, hnd, hT, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [Expr.joinPartner_comp] at h
      cases hfe : Expr.joinPartner ws0 listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          rw [h] at hfe
          have hfe' := Expr.joinPartner_inv ws0 listOne tsrc f hf hT.1 hfe
          simp only [joinFactor, hfe, hfe', Option.isSome_some, ↓reduceIte]
          exact joinFactor_inv f offV hf hT.1 hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          cases hge : Expr.joinPartner ws0 listOne tsrc g e with
          | some e₂ =>
              rw [hge, Option.orElse_some, Option.some.injEq] at h
              rw [h] at hge
              have hge' := Expr.joinPartner_inv ws0 listOne tsrc g hg hT.2 hge
              have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g hge).2
              have hfe' : Expr.joinPartner ws0 listOne tsrc f e' = none :=
                Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
                  (fun hpf => Expr.disjoint_positions_append ws0 hnd hpf hpg)
              simp only [joinFactor, hfe, hge, hfe', hge', Option.isSome_some, Option.isSome_none,
                Bool.false_eq_true, ↓reduceIte]
              exact joinFactor_inv g _ hg hT.2 hge
          | none =>
              rw [hge, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · -- up across the middle word: back down by the inverse
                have he' : e' ∈ Expr.srcEnds ws0 g := List.mem_of_getElem? h
                have hpg := Expr.mem_positions_of_srcEnds ws0 he'
                have hfe' : Expr.joinPartner ws0 listOne tsrc f e' = none :=
                  Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
                    (fun hpf => Expr.disjoint_positions_append ws0 hnd hpf hpg)
                have hge' : Expr.joinPartner ws0 listOne tsrc g e' = none :=
                  Expr.joinPartner_boundary ws0 listOne tsrc g hg e' (Or.inl he')
                have hn1 : e' ∉ Expr.tgtEnds ws0 f := fun hm =>
                  Expr.disjoint_positions_append ws0 hnd (Expr.mem_positions_of_tgtEnds ws0 hm) hpg
                obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp h
                have hidx : (Expr.srcEnds ws0 g).idxOf e' = (Expr.tgtEnds ws0 f).idxOf e := by
                  rw [← hk', List.Nodup.idxOf_getElem (Expr.srcEnds_nodup ws0 g hg)]
                simp only [joinFactor, hfe, hge, hfe', hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  h1, hn1, hidx]
                exact AccSame.refl _
              · -- down across the middle word: back up by the multiplier
                have he' : e' ∈ Expr.tgtEnds ws0 f := List.mem_of_getElem? h
                have hpf := Expr.mem_positions_of_tgtEnds ws0 he'
                have hfe' : Expr.joinPartner ws0 listOne tsrc f e' = none :=
                  Expr.joinPartner_boundary ws0 listOne tsrc f hf e' (Or.inr he')
                have hge' : Expr.joinPartner ws0 listOne tsrc g e' = none :=
                  Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
                    (fun hpg => Expr.disjoint_positions_append ws0 hnd hpf hpg)
                obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp h
                have hidx : (Expr.tgtEnds ws0 f).idxOf e' = (Expr.srcEnds ws0 g).idxOf e := by
                  rw [← hk', List.Nodup.idxOf_getElem (Expr.tgtEnds_nodup ws0 f hf)]
                simp only [joinFactor, hfe, hge, hfe', hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                  h1, he', hidx]
                intro _ _ leaf fr
                simp [AccTerm.eval]
  | .tensor f g, offV, hnd, hT, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [Expr.joinPartner_tensor] at h
      cases hfe : Expr.joinPartner ws0 listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          rw [h] at hfe
          have hfe' := Expr.joinPartner_inv ws0 listOne tsrc f hf hT.1 hfe
          simp only [joinFactor, hfe, hfe', Option.isSome_some, ↓reduceIte]
          exact joinFactor_inv f offV hf hT.1 hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).2
          have hfe' : Expr.joinPartner ws0 listOne tsrc f e' = none :=
            Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
              (fun hpf => Expr.disjoint_positions_append ws0 hnd hpf hpg)
          simp only [joinFactor, hfe, hfe', Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact joinFactor_inv g _ hg hT.2 h

/-- **Across the middle word of a composite the place `k` of the target of the first arm is joined to the place `k` of
the source of the second.** -/
theorem joinPartner_comp_mid {f g : Recipe} (hnd : (Expr.comp f g).addresses.Nodup) {offV k : ℕ}
    (hk : k < (Expr.tgtEnds ws0 f).length) (hlen : (Expr.tgtEnds ws0 f).length = (Expr.srcEnds ws0 g).length) :
    Expr.joinPartner ws0 listOne tsrc (.comp f g) ((Expr.tgtEnds ws0 f).getD k ((0, 0), false)) =
      some ((Expr.srcEnds ws0 g).getD k ((0, 0), false)) ∧
      joinFactor NT ws ra cutsAt segs ws0 listOne tsrc (.comp f g) offV ((Expr.tgtEnds ws0 f).getD k ((0, 0), false)) =
        srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) k := by
  have hf := (List.nodup_append.mp hnd).1
  have hg := (List.nodup_append.mp hnd).2.1
  set e := (Expr.tgtEnds ws0 f).getD k ((0, 0), false) with he
  have hem : e ∈ Expr.tgtEnds ws0 f := by
    rw [he, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  have hpf := Expr.mem_positions_of_tgtEnds ws0 hem
  have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
    Expr.joinPartner_boundary ws0 listOne tsrc f hf e (Or.inr hem)
  have hge : Expr.joinPartner ws0 listOne tsrc g e = none :=
    Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc (fun hpg => Expr.disjoint_positions_append ws0 hnd hpf hpg)
  have hidx : (Expr.tgtEnds ws0 f).idxOf e = k := by
    rw [he, List.getD_eq_getElem _ _ hk, List.Nodup.idxOf_getElem (Expr.tgtEnds_nodup ws0 f hf)]
  refine ⟨?_, ?_⟩
  · rw [Expr.joinPartner_comp, hfe, Option.orElse_none, hge, Option.orElse_none]
    simp only [hem, ↓reduceIte, hidx]
    rw [List.getD_eq_getElem _ _ (hlen ▸ hk)]
    exact List.getElem?_eq_getElem (hlen ▸ hk)
  · simp only [joinFactor, hfe, hge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hem, hidx]

/-- **Values carried by the factors of the joins, equal on the two ends of every letter off the cap words and agreeing
with the members of the creators, satisfy the laws of the flow** (Lemma 14.34). -/
theorem flowLaws_of_vals (mem : ℕ × Bool × Bool × ℕ → AccTerm) (val : (ℕ × ℕ) × Bool → AccTerm) :
    ∀ (r : Recipe) (offV : ℕ), r.addresses.Nodup → r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true ∨
      ∃ k, NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k) →
    (∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' →
      AccSame (val e') (.mul (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e) (val e))) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r → AccSame (val (x, true)) (val (x, false))) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r →
      AccSame (mem ((segs (ra x.1)).getD x.2 (0, false, false, 0))) (val (x, true))) →
    FlowLaws NT ws ra cutsAt segs mem ws0 val r offV
  | .coupon l s t, _, _, _, hlen, hkind, _, _, hcr => by
      refine ⟨hkind (l, s, t) (by simp [recipeTriples]), fun k hk => ?_⟩
      have hkt : k < (ws0.word t).length := hlen t (by simp [Expr.addresses]) ▸ hk
      exact hcr (t, k) (List.mem_flatMap.mpr ⟨t, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hkt⟩⟩)
        (by simp [Expr.capAddrs])
  | .identity w, _, _, _, _, _, _, hlet, _ => fun i hi =>
      (hlet (w, i) (List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hi⟩⟩)
        (by simp [Expr.capAddrs])).symm
  | .cup w, _, _, _, hlen, _, _, hlet, hcr => fun i hi => by
      have hiw : i < (ws0.word w).length := hlen w (by simp [Expr.addresses]) ▸ hi
      have hp : (w, i) ∈ Expr.positions ws0 (.cup w) :=
        List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hiw⟩⟩
      have hnc : (w, i).1 ∉ Expr.capAddrs (.cup w) := by simp [Expr.capAddrs]
      exact ⟨hcr (w, i) hp hnc, (hcr (w, i) hp hnc).trans (hlet (w, i) hp hnc)⟩
  | .cap _, _, _, _, _, _, _, _, _ => trivial
  | .comp f g, offV, hnd, hT, hlen, hkind, hjoin, hlet, hcr => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg, hfg⟩ := hT
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      refine ⟨flowLaws_of_vals mem val f offV hf hTf (fun a ha => hlen a (List.mem_append_left _ ha))
          (fun c hc => hkind c (List.mem_append_left _ hc)) (fun e e' h => ?_)
          (fun x hx hc => hlet x (Expr.positions_comp_left ws0 hx) (hnf x hx hc))
          (fun x hx hc => hcr x (Expr.positions_comp_left ws0 hx) (hnf x hx hc)),
        flowLaws_of_vals mem val g _ hg hTg (fun a ha => hlen a (List.mem_append_right _ ha))
          (fun c hc => hkind c (List.mem_append_right _ hc)) (fun e e' h => ?_)
          (fun x hx hc => hlet x (Expr.positions_comp_right ws0 hx) (hng x hx hc))
          (fun x hx hc => hcr x (Expr.positions_comp_right ws0 hx) (hng x hx hc)), fun k hk => ?_⟩
      · have h1 : Expr.joinPartner ws0 listOne tsrc (.comp f g) e = some e' := by
          rw [Expr.joinPartner_comp, h, Option.orElse_some]
        have h2 : joinFactor NT ws ra cutsAt segs ws0 listOne tsrc (.comp f g) offV e =
            joinFactor NT ws ra cutsAt segs ws0 listOne tsrc f offV e := by
          simp only [joinFactor, h, Option.isSome_some, ↓reduceIte]
        rw [← h2]
        exact hjoin e e' h1
      · have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
            (fun hpf => Expr.disjoint_positions_append ws0 hnd hpf hpg)
        have h1 : Expr.joinPartner ws0 listOne tsrc (.comp f g) e = some e' := by
          rw [Expr.joinPartner_comp, hfe, Option.orElse_none, h, Option.orElse_some]
        have h2 : joinFactor NT ws ra cutsAt segs ws0 listOne tsrc (.comp f g) offV e =
            joinFactor NT ws ra cutsAt segs ws0 listOne tsrc g (offV + nVars (recipeC NT ws ra cutsAt f)) e := by
          simp only [joinFactor, hfe, h, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
        rw [← h2]
        exact hjoin e e' h1
      · have hlenE : (Expr.tgtEnds ws0 f).length = (Expr.srcEnds ws0 g).length := by
          have := congrArg List.length hfg
          rw [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
          simpa [Expr.tgtEnds, Expr.srcEnds] using this
        have hk' : k < (Expr.tgtEnds ws0 f).length := by simpa [Expr.tgtEnds] using hk
        obtain ⟨hj, hfac⟩ := joinPartner_comp_mid NT ws ra cutsAt segs ws0 listOne tsrc (offV := offV) hnd hk' hlenE
        have := hjoin _ _ hj
        rw [hfac] at this
        exact this
  | .tensor f g, offV, hnd, hT, hlen, hkind, hjoin, hlet, hcr => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg⟩ := hT
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      refine ⟨flowLaws_of_vals mem val f offV hf hTf (fun a ha => hlen a (List.mem_append_left _ ha))
          (fun c hc => hkind c (List.mem_append_left _ hc)) (fun e e' h => ?_)
          (fun x hx hc => hlet x (Expr.positions_tensor_left ws0 hx) (hnf x hx hc))
          (fun x hx hc => hcr x (Expr.positions_tensor_left ws0 hx) (hnf x hx hc)),
        flowLaws_of_vals mem val g _ hg hTg (fun a ha => hlen a (List.mem_append_right _ ha))
          (fun c hc => hkind c (List.mem_append_right _ hc)) (fun e e' h => ?_)
          (fun x hx hc => hlet x (Expr.positions_tensor_right ws0 hx) (hng x hx hc))
          (fun x hx hc => hcr x (Expr.positions_tensor_right ws0 hx) (hng x hx hc))⟩
      · have h1 : Expr.joinPartner ws0 listOne tsrc (.tensor f g) e = some e' := by
          rw [Expr.joinPartner_tensor, h, Option.orElse_some]
        have h2 : joinFactor NT ws ra cutsAt segs ws0 listOne tsrc (.tensor f g) offV e =
            joinFactor NT ws ra cutsAt segs ws0 listOne tsrc f offV e := by
          simp only [joinFactor, h, Option.isSome_some, ↓reduceIte]
        rw [← h2]
        exact hjoin e e' h1
      · have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
            (fun hpf => Expr.disjoint_positions_append ws0 hnd hpf hpg)
        have h1 : Expr.joinPartner ws0 listOne tsrc (.tensor f g) e = some e' := by
          rw [Expr.joinPartner_tensor, hfe, Option.orElse_none]
          exact h
        have h2 : joinFactor NT ws ra cutsAt segs ws0 listOne tsrc (.tensor f g) offV e =
            joinFactor NT ws ra cutsAt segs ws0 listOne tsrc g (offV + nVars (recipeC NT ws ra cutsAt f)) e := by
          simp only [joinFactor, hfe, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [← h2]
        exact hjoin e e' h1

end Factors

end SymPlGH.Record.Direct
