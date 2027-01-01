module

public import SymPlGH.Even.Direct.Cut.CutGraph

/-!
# The factors of the joins on blocks of letters

See Lemma 14.34. The end bits, the direction signs and the endpoint offsets are constant on the pairs of a
piece, and each source leaf interval has a fixed path to its source, so one shared product serves the whole interval.

The target and source ends of a recipe are the letters of some words, each with one end bit (`tgtWB`, `srcWB`;
`mem_tgtEnds_iff`, `mem_srcEnds_iff`). The multiplier of a source place depends only on the word of the place
(`srcMult_sameWord`), and the factor of a join only on the words and end bits of the two ends (`joinFactor_sameWord`):
on a piece of the joins whose two sides each lie in one block of the ends of one word with one end bit, the factor is
one group term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

/-- The words of the target ends of a recipe, each with its end bit. -/
def tgtWB : Recipe → List (ℕ × Bool)
  | .coupon _ _ t => [(t, true)]
  | .identity w => [(w, true)]
  | .cup w => [(w, true), (w, false)]
  | .cap _ => []
  | .comp _ g => tgtWB g
  | .tensor f g => tgtWB f ++ tgtWB g

/-- The words of the source ends of a recipe, each with its end bit. -/
def srcWB : Recipe → List (ℕ × Bool)
  | .coupon _ s _ => [(s, false)]
  | .identity w => [(w, false)]
  | .cup _ => []
  | .cap w => [(w, true), (w, false)]
  | .comp f _ => srcWB f
  | .tensor f g => srcWB f ++ srcWB g

variable (ws : WordProgram)

/-- A pair is in a list tagged with `b` exactly when its first component is in the list and its tag
is `b`. -/
theorem mem_map_withBit {l : List (ℕ × ℕ)} {b : Bool} {e : (ℕ × ℕ) × Bool} :
    e ∈ l.map (fun x => (x, b)) ↔ e.1 ∈ l ∧ e.2 = b := by
  obtain ⟨x, c⟩ := e
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨hy, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl, rfl⟩

/-- The target ends of a coupon are the positions of its target word. -/
theorem tgtEnds_coupon (l s t : ℕ) : tgtEnds ws (.coupon l s t) = (posWord ws t).map (fun x => (x, true)) := by
  simp [tgtEnds, tgtPos, List.map_map, Function.comp_def]

/-- The target ends of an identity are the positions of its word. -/
theorem tgtEnds_identity (w : ℕ) : tgtEnds ws (.identity w) = (posWord ws w).map (fun x => (x, true)) := by
  simp [tgtEnds, tgtPos, List.map_map, Function.comp_def]

/-- The target ends of a cup are the positions of its word and their mirror images. -/
theorem tgtEnds_cup (w : ℕ) : tgtEnds ws (.cup w) =
    (posWord ws w).map (fun x => (x, true)) ++ ((posWord ws w).map (fun x => (x, false))).reverse := by
  simp [tgtEnds, tgtPos, List.map_map, Function.comp_def, List.map_reverse]

/-- **The target ends of a recipe** are the letters of its target words with their end bits. -/
theorem mem_tgtEnds_iff : ∀ (r : Recipe) (e : (ℕ × ℕ) × Bool),
    e ∈ tgtEnds ws r ↔ (e.1.1, e.2) ∈ tgtWB r ∧ e.1.2 < (ws.word e.1.1).length
  | .coupon l s t, ⟨⟨w, j⟩, b⟩ => by
      rw [tgtEnds_coupon, mem_map_withBit, mem_posWord]
      simp only [tgtWB, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hj⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩, hj⟩
        exact ⟨⟨rfl, hj⟩, rfl⟩
  | .identity t, ⟨⟨w, j⟩, b⟩ => by
      rw [tgtEnds_identity, mem_map_withBit, mem_posWord]
      simp only [tgtWB, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hj⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩, hj⟩
        exact ⟨⟨rfl, hj⟩, rfl⟩
  | .cup t, ⟨⟨w, j⟩, b⟩ => by
      rw [tgtEnds_cup, List.mem_append, List.mem_reverse, mem_map_withBit, mem_map_withBit, mem_posWord]
      simp only [tgtWB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨rfl, hj⟩, rfl⟩ | ⟨⟨rfl, hj⟩, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hj⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hj⟩
        · exact Or.inl ⟨⟨rfl, hj⟩, rfl⟩
        · exact Or.inr ⟨⟨rfl, hj⟩, rfl⟩
  | .cap _, e => by simp [tgtEnds, tgtPos, tgtWB]
  | .comp _ g, e => by
      rw [show tgtEnds ws (.comp _ g) = tgtEnds ws g from rfl, mem_tgtEnds_iff g e]
      rfl
  | .tensor f g, e => by
      rw [show tgtEnds ws (.tensor f g) = tgtEnds ws f ++ tgtEnds ws g by simp [tgtEnds, tgtPos],
        List.mem_append, mem_tgtEnds_iff f e, mem_tgtEnds_iff g e]
      simp only [tgtWB, List.mem_append]
      tauto

/-- The source ends of a coupon are the positions of its source word. -/
theorem srcEnds_coupon (l s t : ℕ) : srcEnds ws (.coupon l s t) = (posWord ws s).map (fun x => (x, false)) := rfl

/-- The source ends of an identity are the positions of its word. -/
theorem srcEnds_identity (w : ℕ) : srcEnds ws (.identity w) = (posWord ws w).map (fun x => (x, false)) := rfl

/-- The source ends of a cap are the mirrored positions of its word followed by the positions. -/
theorem srcEnds_cap (w : ℕ) : srcEnds ws (.cap w) =
    ((posWord ws w).map (fun x => (x, true))).reverse ++ (posWord ws w).map (fun x => (x, false)) := rfl

/-- **The source ends of a recipe** are the letters of its source words with their end bits. -/
theorem mem_srcEnds_iff : ∀ (r : Recipe) (e : (ℕ × ℕ) × Bool),
    e ∈ srcEnds ws r ↔ (e.1.1, e.2) ∈ srcWB r ∧ e.1.2 < (ws.word e.1.1).length
  | .coupon l s t, ⟨⟨w, j⟩, b⟩ => by
      rw [srcEnds_coupon, mem_map_withBit, mem_posWord]
      simp only [srcWB, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hj⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩, hj⟩
        exact ⟨⟨rfl, hj⟩, rfl⟩
  | .identity t, ⟨⟨w, j⟩, b⟩ => by
      rw [srcEnds_identity, mem_map_withBit, mem_posWord]
      simp only [srcWB, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, hj⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩, hj⟩
        exact ⟨⟨rfl, hj⟩, rfl⟩
  | .cup _, e => by simp [srcEnds, srcPos, srcWB]
  | .cap t, ⟨⟨w, j⟩, b⟩ => by
      rw [srcEnds_cap, List.mem_append, List.mem_reverse, mem_map_withBit, mem_map_withBit, mem_posWord]
      simp only [srcWB, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · rintro (⟨⟨rfl, hj⟩, rfl⟩ | ⟨⟨rfl, hj⟩, rfl⟩)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, hj⟩
        · exact ⟨Or.inr ⟨rfl, rfl⟩, hj⟩
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hj⟩
        · exact Or.inl ⟨⟨rfl, hj⟩, rfl⟩
        · exact Or.inr ⟨⟨rfl, hj⟩, rfl⟩
  | .comp f _, e => by
      rw [show srcEnds ws (.comp f _) = srcEnds ws f from rfl, mem_srcEnds_iff f e]
      rfl
  | .tensor f g, e => by
      rw [show srcEnds ws (.tensor f g) = srcEnds ws f ++ srcEnds ws g from rfl, List.mem_append,
        mem_srcEnds_iff f e, mem_srcEnds_iff g e]
      simp only [srcWB, List.mem_append]
      tauto

/-- A target end of a recipe with the word and the end bit of another, at a letter of the word, is one. -/
theorem mem_tgtEnds_sameWord {r : Recipe} {e e' : (ℕ × ℕ) × Bool} (h : e ∈ tgtEnds ws r) (hw : e'.1.1 = e.1.1)
    (hb : e'.2 = e.2) (hj : e'.1.2 < (ws.word e'.1.1).length) : e' ∈ tgtEnds ws r := by
  rw [mem_tgtEnds_iff] at h ⊢
  refine ⟨?_, hj⟩
  rw [hw, hb]
  exact h.1

/-- A source end of a recipe with the word and the end bit of another, at a letter of the word, is one. -/
theorem mem_srcEnds_sameWord {r : Recipe} {e e' : (ℕ × ℕ) × Bool} (h : e ∈ srcEnds ws r) (hw : e'.1.1 = e.1.1)
    (hb : e'.2 = e.2) (hj : e'.1.2 < (ws.word e'.1.1).length) : e' ∈ srcEnds ws r := by
  rw [mem_srcEnds_iff] at h ⊢
  refine ⟨?_, hj⟩
  rw [hw, hb]
  exact h.1

end Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The multiplier of a source place depends only on its word.** -/
theorem srcMult_sameWord : ∀ (g : Recipe) (offV : ℕ), g.addresses.Nodup →
    (∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ k₁ k₂ (h₁ : k₁ < (Expr.srcEnds ws0 g).length) (h₂ : k₂ < (Expr.srcEnds ws0 g).length),
      ((Expr.srcEnds ws0 g)[k₁]).1.1 = ((Expr.srcEnds ws0 g)[k₂]).1.1 →
      srcMult NT ws ra cutsAt segs g offV k₁ = srcMult NT ws ra cutsAt segs g offV k₂
  | .coupon _ _ _, _, _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _, _, _, _ => rfl
  | .comp f g, offV, hnd, hseg, k₁, k₂, h₁, h₂, hw => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      exact srcMult_sameWord f offV hf (fun a ha => hseg a (List.mem_append_left _ ha)) k₁ k₂ h₁ h₂ hw
  | .tensor f g, offV, hnd, hseg, k₁, k₂, h₁, h₂, hw => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hsf : (f.segSrc segs ra).length = (Expr.srcEnds ws0 f).length :=
        length_segSrc ra segs ws0 f (fun a ha => hseg a (List.mem_append_left _ ha))
      have hlen : (Expr.srcEnds ws0 (.tensor f g)).length = (Expr.srcEnds ws0 f).length +
          (Expr.srcEnds ws0 g).length := by
        rw [show Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g from rfl,
          List.length_append]
      -- the two places lie in the same arm
      have hget : ∀ k (hk : k < (Expr.srcEnds ws0 (.tensor f g)).length),
          (Expr.srcEnds ws0 (.tensor f g))[k] = if h : k < (Expr.srcEnds ws0 f).length then (Expr.srcEnds ws0 f)[k]
            else (Expr.srcEnds ws0 g)[k - (Expr.srcEnds ws0 f).length]'(by omega) := by
        intro k hk
        have e : Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g := rfl
        simp only [e, List.getElem_append]
      have hmemf : ∀ k (hk : k < (Expr.srcEnds ws0 f).length), ((Expr.srcEnds ws0 f)[k]).1.1 ∈ f.addresses :=
        fun k hk => Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_srcEnds ws0 (List.getElem_mem hk))
      have hmemg : ∀ k (hk : k < (Expr.srcEnds ws0 g).length), ((Expr.srcEnds ws0 g)[k]).1.1 ∈ g.addresses :=
        fun k hk => Expr.addr_of_mem_positions ws0 (Expr.mem_positions_of_srcEnds ws0 (List.getElem_mem hk))
      have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb =>
        (List.nodup_append.mp hnd).2.2 a ha a hb rfl
      rw [hget k₁ h₁, hget k₂ h₂] at hw
      simp only [srcMult]
      rw [hsf]
      by_cases c₁ : k₁ < (Expr.srcEnds ws0 f).length <;> by_cases c₂ : k₂ < (Expr.srcEnds ws0 f).length <;>
        simp only [c₁, c₂, dite_true, dite_false, ↓reduceIte] at hw ⊢
      · rw [srcMult_sameWord f offV hf (fun a ha => hseg a (List.mem_append_left _ ha)) k₁ k₂ c₁ c₂ hw]
      · exact (hdisj _ (hmemf k₁ c₁) (by rw [hw]; exact hmemg _ (by omega))).elim
      · exact (hdisj _ (hmemf k₂ c₂) (by rw [← hw]; exact hmemg _ (by omega))).elim
      · exact srcMult_sameWord g _ hg (fun a ha => hseg a (List.mem_append_right _ ha)) _ _ (by omega) (by omega) hw

section Factor

variable {NT ws ra cutsAt segs ws0 listOne tsrc}

/-- At a composite with distinct addresses, an end whose word is read by the first arm is joined inside the first arm,
or is a target end of the first arm joined across the middle word. -/
theorem comp_join_cases_left {f g : Recipe} (hnd : (Expr.comp f g).addresses.Nodup) {e e' : (ℕ × ℕ) × Bool}
    (hp : Expr.joinPartner ws0 listOne tsrc (.comp f g) e = some e') (hw : e.1.1 ∈ f.addresses) :
    (Expr.joinPartner ws0 listOne tsrc f e = some e' ∧ e ∉ Expr.tgtEnds ws0 f) ∨
      (Expr.joinPartner ws0 listOne tsrc f e = none ∧ Expr.joinPartner ws0 listOne tsrc g e = none ∧
        e ∈ Expr.tgtEnds ws0 f ∧ (Expr.srcEnds ws0 g)[(Expr.tgtEnds ws0 f).idxOf e]? = some e') := by
  have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb => (List.nodup_append.mp hnd).2.2 a ha a hb rfl
  have hg : Expr.joinPartner ws0 listOne tsrc g e = none := Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
    fun hm => hdisj _ hw (Expr.addr_of_mem_positions ws0 hm)
  have hs : e ∉ Expr.srcEnds ws0 g := fun hm => hdisj _ hw (Expr.addr_of_mem_positions ws0
    (Expr.mem_positions_of_srcEnds ws0 hm))
  rw [Expr.joinPartner_comp, hg] at hp
  cases hf : Expr.joinPartner ws0 listOne tsrc f e with
  | some x =>
      rw [hf] at hp
      simp only [Option.orElse_some, Option.some.injEq] at hp
      subst hp
      refine Or.inl ⟨rfl, fun ht => ?_⟩
      have := Expr.joinPartner_boundary ws0 listOne tsrc f (List.nodup_append.mp hnd).1 e (Or.inr ht)
      rw [hf] at this
      exact absurd this (by simp)
  | none =>
      rw [hf] at hp
      simp only [Option.orElse_none] at hp
      by_cases ht : e ∈ Expr.tgtEnds ws0 f
      · rw [ite_eq_left ht] at hp
        exact Or.inr ⟨rfl, hg, ht, hp⟩
      · rw [ite_eq_right ht, ite_eq_right hs] at hp
        exact absurd hp (by simp)

/-- At a composite with distinct addresses, an end whose word is read by the second arm is joined inside the second arm,
or is a source end of the second arm joined across the middle word. -/
theorem comp_join_cases_right {f g : Recipe} (hnd : (Expr.comp f g).addresses.Nodup) {e e' : (ℕ × ℕ) × Bool}
    (hp : Expr.joinPartner ws0 listOne tsrc (.comp f g) e = some e') (hw : e.1.1 ∈ g.addresses) :
    (Expr.joinPartner ws0 listOne tsrc f e = none ∧ Expr.joinPartner ws0 listOne tsrc g e = some e' ∧
        e ∉ Expr.srcEnds ws0 g) ∨
      (Expr.joinPartner ws0 listOne tsrc f e = none ∧ Expr.joinPartner ws0 listOne tsrc g e = none ∧
        e ∉ Expr.tgtEnds ws0 f ∧ e ∈ Expr.srcEnds ws0 g ∧
        (Expr.tgtEnds ws0 f)[(Expr.srcEnds ws0 g).idxOf e]? = some e') := by
  have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb => (List.nodup_append.mp hnd).2.2 a ha a hb rfl
  have hf : Expr.joinPartner ws0 listOne tsrc f e = none := Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc
    fun hm => hdisj _ (Expr.addr_of_mem_positions ws0 hm) hw
  have ht : e ∉ Expr.tgtEnds ws0 f := fun hm => hdisj _ (Expr.addr_of_mem_positions ws0
    (Expr.mem_positions_of_tgtEnds ws0 hm)) hw
  rw [Expr.joinPartner_comp, hf] at hp
  simp only [Option.orElse_none] at hp
  cases hg : Expr.joinPartner ws0 listOne tsrc g e with
  | some x =>
      rw [hg] at hp
      simp only [Option.orElse_some, Option.some.injEq] at hp
      subst hp
      refine Or.inl ⟨hf, rfl, fun hs => ?_⟩
      have := Expr.joinPartner_boundary ws0 listOne tsrc g (List.nodup_append.mp hnd).2.1 e (Or.inl hs)
      rw [hg] at this
      exact absurd this (by simp)
  | none =>
      rw [hg] at hp
      simp only [Option.orElse_none] at hp
      rw [ite_eq_right ht] at hp
      by_cases hs : e ∈ Expr.srcEnds ws0 g
      · rw [ite_eq_left hs] at hp
        exact Or.inr ⟨hf, rfl, ht, hs, hp⟩
      · rw [ite_eq_right hs] at hp
        exact absurd hp (by simp)

variable (NT ws ra cutsAt segs ws0 listOne tsrc)

/-- **The factor of a join depends only on the words and end bits of its ends** (on a piece of the joins between two
blocks of letters of one word with one end bit each, the factor is one group term). -/
theorem joinFactor_sameWord : ∀ (r : Recipe) (offV : ℕ), r.addresses.Nodup →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    ∀ {e₁ e₂ e₁' e₂' : (ℕ × ℕ) × Bool}, Expr.joinPartner ws0 listOne tsrc r e₁ = some e₁' →
      Expr.joinPartner ws0 listOne tsrc r e₂ = some e₂' → e₁.1.1 = e₂.1.1 → e₁.2 = e₂.2 → e₁'.1.1 = e₂'.1.1 →
      joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e₁ =
        joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e₂
  | .coupon _ _ _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .comp f g, offV, hnd, hseg, e₁, e₂, e₁', e₂', h₁, h₂, hw, hb, hw' => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hsegf := fun a ha => hseg a (List.mem_append_left g.addresses ha)
      have hsegg := fun a ha => hseg a (List.mem_append_right f.addresses ha)
      have hpos₁ := (Expr.joinPartner_mem ws0 listOne tsrc _ h₁).1
      have hpos₂ := (Expr.joinPartner_mem ws0 listOne tsrc _ h₂).1
      have hj₁ : e₁.1.2 < (ws0.word e₁.1.1).length := by
        have := Expr.addr_of_mem_positions ws0 hpos₁
        obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hpos₁
        exact ((Expr.mem_posWord ws0).mp ha).2 |> fun h => by rw [((Expr.mem_posWord ws0).mp ha).1]; exact h
      have hj₂ : e₂.1.2 < (ws0.word e₂.1.1).length := by
        obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hpos₂
        exact ((Expr.mem_posWord ws0).mp ha).2 |> fun h => by rw [((Expr.mem_posWord ws0).mp ha).1]; exact h
      have haddr := Expr.addr_of_mem_positions ws0 hpos₁
      simp only [joinFactor]
      rcases List.mem_append.mp haddr with hwf | hwg
      · have hwf₂ : e₂.1.1 ∈ f.addresses := hw ▸ hwf
        rcases comp_join_cases_left hnd h₁ hwf with ⟨hf₁, ht₁⟩ | ⟨hf₁, hg₁, ht₁, hm₁⟩ <;>
          rcases comp_join_cases_left hnd h₂ hwf₂ with ⟨hf₂, ht₂⟩ | ⟨hf₂, hg₂, ht₂, hm₂⟩
        · rw [hf₁, hf₂]
          simp only [Option.isSome_some, ↓reduceIte]
          exact joinFactor_sameWord f offV hf hsegf hf₁ hf₂ hw hb hw'
        · exact absurd (Expr.mem_tgtEnds_sameWord ws0 ht₂ hw hb hj₁) ht₁
        · exact absurd (Expr.mem_tgtEnds_sameWord ws0 ht₁ hw.symm hb.symm hj₂) ht₂
        · rw [hf₁, hf₂, hg₁, hg₂]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ite_eq_left ht₁, ite_eq_left ht₂]
          obtain ⟨hk₁, he₁⟩ := List.getElem?_eq_some_iff.mp hm₁
          obtain ⟨hk₂, he₂⟩ := List.getElem?_eq_some_iff.mp hm₂
          exact srcMult_sameWord NT ws ra cutsAt segs ws0 g _ hg hsegg _ _ hk₁ hk₂ (by rw [he₁, he₂]; exact hw')
      · have hwg₂ : e₂.1.1 ∈ g.addresses := hw ▸ hwg
        rcases comp_join_cases_right hnd h₁ hwg with ⟨hf₁, hg₁, hs₁⟩ | ⟨hf₁, hg₁, ht₁, hs₁, hm₁⟩ <;>
          rcases comp_join_cases_right hnd h₂ hwg₂ with ⟨hf₂, hg₂, hs₂⟩ | ⟨hf₂, hg₂, ht₂, hs₂, hm₂⟩
        · rw [hf₁, hf₂, hg₁, hg₂]
          simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
          exact joinFactor_sameWord g _ hg hsegg hg₁ hg₂ hw hb hw'
        · exact absurd (Expr.mem_srcEnds_sameWord ws0 hs₂ hw hb hj₁) hs₁
        · exact absurd (Expr.mem_srcEnds_sameWord ws0 hs₁ hw.symm hb.symm hj₂) hs₂
        · rw [hf₁, hf₂, hg₁, hg₂]
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ite_eq_right ht₁, ite_eq_right ht₂]
          have hk₁ := List.idxOf_lt_length_iff.mpr hs₁
          have hk₂ := List.idxOf_lt_length_iff.mpr hs₂
          rw [srcMult_sameWord NT ws ra cutsAt segs ws0 g _ hg hsegg _ _ hk₁ hk₂
            (by rw [List.getElem_idxOf, List.getElem_idxOf]; exact hw)]
  | .tensor f g, offV, hnd, hseg, e₁, e₂, e₁', e₂', h₁, h₂, hw, hb, hw' => by
      have hf : f.addresses.Nodup := (List.nodup_append.mp hnd).1
      have hg : g.addresses.Nodup := (List.nodup_append.mp hnd).2.1
      have hsegf := fun a ha => hseg a (List.mem_append_left g.addresses ha)
      have hsegg := fun a ha => hseg a (List.mem_append_right f.addresses ha)
      have hdisj : ∀ a ∈ f.addresses, a ∉ g.addresses := fun a ha hb => (List.nodup_append.mp hnd).2.2 a ha a hb rfl
      have hpos₁ := (Expr.joinPartner_mem ws0 listOne tsrc _ h₁).1
      have haddr := Expr.addr_of_mem_positions ws0 hpos₁
      simp only [joinFactor]
      rw [Expr.joinPartner_tensor] at h₁ h₂
      rcases List.mem_append.mp haddr with hwf | hwg
      · have hg₁ : Expr.joinPartner ws0 listOne tsrc g e₁ = none := Expr.joinPartner_eq_none_of_not_mem ws0
          listOne tsrc fun hm => hdisj _ hwf (Expr.addr_of_mem_positions ws0 hm)
        have hg₂ : Expr.joinPartner ws0 listOne tsrc g e₂ = none := Expr.joinPartner_eq_none_of_not_mem ws0
          listOne tsrc fun hm => hdisj _ (hw ▸ hwf) (Expr.addr_of_mem_positions ws0 hm)
        rw [hg₁] at h₁
        rw [hg₂] at h₂
        cases hf₁ : Expr.joinPartner ws0 listOne tsrc f e₁ with
        | none => rw [hf₁] at h₁; exact absurd h₁ (by simp)
        | some x₁ =>
            cases hf₂ : Expr.joinPartner ws0 listOne tsrc f e₂ with
            | none => rw [hf₂] at h₂; exact absurd h₂ (by simp)
            | some x₂ =>
                rw [hf₁] at h₁
                rw [hf₂] at h₂
                simp only [Option.orElse_some, Option.some.injEq] at h₁ h₂
                subst h₁; subst h₂
                simp only [Option.isSome_some, ↓reduceIte]
                exact joinFactor_sameWord f offV hf hsegf hf₁ hf₂ hw hb hw'
      · have hf₁ : Expr.joinPartner ws0 listOne tsrc f e₁ = none := Expr.joinPartner_eq_none_of_not_mem ws0
          listOne tsrc fun hm => hdisj _ (Expr.addr_of_mem_positions ws0 hm) hwg
        have hf₂ : Expr.joinPartner ws0 listOne tsrc f e₂ = none := Expr.joinPartner_eq_none_of_not_mem ws0
          listOne tsrc fun hm => hdisj _ (Expr.addr_of_mem_positions ws0 hm) (hw ▸ hwg)
        rw [hf₁] at h₁
        rw [hf₂] at h₂
        simp only [Option.orElse_none] at h₁ h₂
        rw [hf₁, hf₂]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        exact joinFactor_sameWord g _ hg hsegg h₁ h₂ hw hb hw'

end Factor

end SymPlGH.Record.Direct
