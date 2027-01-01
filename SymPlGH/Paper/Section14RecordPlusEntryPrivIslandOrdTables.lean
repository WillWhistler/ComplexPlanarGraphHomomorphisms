module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkPlusShape
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The tables of the templates of the ordinary nodes (Section 14.10; proof of Lemma 14.23)

The expansion of `D⁺` at an ordinary node (neither a detached tree nor a fixed tensor) writes no table but the
transport tables (`leavesOut_nodePlus`). So every literal table token of the template of an ordinary node carries the
transport label (`litAt_table_ordinary`): the template, assembled over identities for the earlier nodes, gives the
tokens of the expansion of the node over those identities, which contain its literal tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Tokens

variable {n : ℕ} {S : CouponSignature n} (trL : ℕ)

/-- An expression whose tables all carry the label `trL`. -/
abbrev TrTables : CExpr S → Prop := LeavesOut (fun _ => false) (fun s => ∀ l a b, s = .table l a b → l = trL)
  (fun _ => False)

/-- **The table tokens of an expression whose tables carry the label `trL` carry it.** -/
theorem tokens_trTables : ∀ (c : CExpr S), TrTables trL c → ∀ τ ∈ c.tokens, τ.1 = 2 → τ.2.1 = trL
  | .comp f g, h, τ, hτ, h2 => by
      rcases h with ⟨h1, -⟩ | ⟨hf, hg⟩
      · cases h1
      · simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at hτ
        rcases hτ with (hτ | hτ) | rfl
        · exact tokens_trTables f hf τ hτ h2
        · exact tokens_trTables g hg τ hτ h2
        · simp [compTok] at h2
  | .tensor f g, h, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_append, List.mem_singleton] at hτ
      rcases hτ with (hτ | hτ) | rfl
      · exact tokens_trTables f h.1 τ hτ h2
      · exact tokens_trTables g h.2 τ hτ h2
      · simp [tensTok] at h2
  | .table l a b, h, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_singleton] at hτ
      subst hτ
      exact h l a b rfl
  | .occ _, _, τ, hτ, h2 | .read _, _, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_singleton] at hτ; subst hτ; simp at h2
  | .identity _, _, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_singleton] at hτ; subst hτ; simp [idTok] at h2
  | .cup _, _, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_singleton] at hτ; subst hτ; simp [cupTok] at h2
  | .cap _, _, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_singleton] at hτ; subst hτ; simp [capTok] at h2
  | .select _, _, τ, hτ, h2 => by
      simp only [CExpr.tokens, List.mem_cons, List.mem_map] at hτ
      rcases hτ with rfl | ⟨a, -, rfl⟩ <;> simp at h2

/-- **A literal token of a template is a token of its assembly.** -/
theorem mem_assemble_of_litAt {tm : Option (List Seg)} {envT : ℕ → Option (List CToken)} {T : List CToken}
    (h : assemble tm envT = some T) {s j : ℕ} {τ : CToken} (hl : litAt tm s j = some τ) : τ ∈ T := by
  cases tm with
  | none => simp [litAt] at hl
  | some segs =>
      simp only [assemble, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨Ts, hTs, rfl⟩ := h
      simp only [litAt, Option.bind_some] at hl
      cases hg : segs[s]? with
      | none => rw [hg] at hl; cases hl
      | some g =>
          rw [hg] at hl
          cases g with
          | inr a => cases hl
          | inl L =>
              have hL : L ∈ Ts := by
                have key : ∀ (segs : List Seg) (Ts : List (List CToken)),
                    segs.mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => envT a) = some Ts →
                    ∀ s : ℕ, segs[s]? = some (Sum.inl L : Seg) → L ∈ Ts := by
                  intro segs
                  induction segs with
                  | nil => intro Ts _ s hs; simp at hs
                  | cons g gs ih =>
                      intro Ts hT s hs
                      obtain ⟨T₀, Ts', hT₀, hTs', rfl⟩ := (mapM_cons_eq_some _ g gs Ts).mp hT
                      cases s with
                      | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
                          subst hs
                          simp only [Option.some.injEq] at hT₀
                          rw [hT₀]; exact List.mem_cons_self
                      | succ s =>
                          simp only [List.getElem?_cons_succ] at hs
                          exact List.mem_cons_of_mem _ (ih Ts' hTs' s hs)
                exact key segs Ts hTs s hg
              exact List.mem_flatten.mpr ⟨L, hL, List.mem_of_getElem? hl⟩

end Tokens

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **A literal table token of the template of an ordinary node of `D⁺` carries the transport label**, at a covered
record. -/
theorem litAt_table_ordinary (r : Record) (hcov : r.Covered Cat K) {k : ℕ} (hk : k < r.exprs.length)
    (hsp : Record.specNode r k = false) {s j : ℕ} {τ : CToken}
    (hl : litAt (Cat.nodeTemplate r.program leg K (r.exprLegs K) k (r.exprs.getD k (.cup 0))) s j = some τ)
    (h2 : τ.1 = 2) : τ.2.1 = Cat.transLabel := by
  set e := r.exprs.getD k (.cup 0) with he
  have hmem : e ∈ r.exprs := by
    rw [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  have hdet : ∀ t w, e ≠ .detached t w := fun t w h => by
    unfold Record.specNode at hsp; rw [← he, h] at hsp; cases hsp
  have hfx : ∀ t s g, e ≠ .fixed t s g := fun t s g h => by
    unfold Record.specNode at hsp; rw [← he, h] at hsp; cases hsp
  have hfm : ∀ t s g, e ≠ .fixedMap t s g := fun t s g h => by
    unfold Record.specNode at hsp; rw [← he, h] at hsp; cases hsp
  set env : ℕ → Option (CExpr P.R.signature) := fun _ => some (.identity (0, false)) with henv
  -- the template assembles over identities to the tokens of the expansion over identities
  obtain ⟨segs, hsegs⟩ : ∃ segs, Cat.nodeTemplate r.program leg K (r.exprLegs K) k e = some segs := by
    cases h : Cat.nodeTemplate r.program leg K (r.exprLegs K) k e with
    | none => rw [h] at hl; simp [litAt] at hl
    | some segs => exact ⟨segs, rfl⟩
  have hass : ∃ T, assemble (Cat.nodeTemplate r.program leg K (r.exprLegs K) k e)
      (fun j => (env j).map CExpr.tokens) = some T := by
    rw [hsegs]
    simp only [assemble, Option.bind_some]
    have : ∀ (gs : List Seg), ∃ Ts, gs.mapM (fun g => match g with
        | Sum.inl t => some t | Sum.inr a => (env a).map CExpr.tokens) = some Ts := by
      intro gs
      induction gs with
      | nil => exact ⟨[], rfl⟩
      | cons g gs ih =>
          obtain ⟨Ts, hTs⟩ := ih
          cases g with
          | inl t => exact ⟨t :: Ts, (mapM_cons_eq_some _ _ _ _).mpr ⟨t, Ts, rfl, hTs, rfl⟩⟩
          | inr a => exact ⟨_ :: Ts, (mapM_cons_eq_some _ _ _ _).mpr ⟨_, Ts, rfl, hTs, rfl⟩⟩
    obtain ⟨Ts, hTs⟩ := this segs
    exact ⟨Ts.flatten, (congrArg (Option.map List.flatten) hTs).trans rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, Cat.nodePlus r.program leg K (r.exprLegs K) env k e = some x := by
    by_cases hr : ∃ tR tL j k', e = .rotMap tR tL j k'
    · obtain ⟨tR, tL, j, k', hrot⟩ := hr
      rw [hrot] at hsegs
      simp only [PlusCatalogue.nodeTemplate, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsegs
      obtain ⟨lR, h4, lL, h5, lJ, h6, cJ, s1, cR, s2, cL, s3, cLt, s4, cRt, s5, -⟩ := hsegs
      rw [hrot]
      simp only [PlusCatalogue.nodePlus, henv, h4, h5, h6, s1, s2, s3, s4, s5, Option.bind_some, Option.map_some]
      exact ⟨_, rfl⟩
    · simp only [not_exists] at hr
      obtain ⟨T, hT⟩ := hass
      have h1 := tokens_nodePlus_eq Cat r.program leg K (r.exprLegs K) env k e hr
      rw [hT] at h1
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h1
      exact ⟨x, hx⟩
  have htok := tokens_nodePlus Cat r.program leg K (r.exprLegs K) env (fun j => (env j).map CExpr.tokens)
    (fun j y h => by rw [h]; rfl) k e x hx
  have hτ := mem_assemble_of_litAt htok hl
  have hL : TrTables Cat.transLabel x :=
    PlusCatalogue.leavesOut_nodePlus r.program (fun _ => True) (fun _ _ _ _ h => by cases h)
      (fun _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (fun _ _ => trivial) (fun _ _ _ _ _ l a b h => by injection h with h1; exact h1.symm)
      (fun _ _ _ _ _ _ h => by cases h) leg K (r.exprLegs K) env
      (fun _ c h => by rw [henv] at h; cases h; exact fun _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial) k e (hcov e hmem) hdet hfx hfm x hx
  exact tokens_trTables _ x hL τ hτ h2

end Record

end SymPlGH.Paper.Section14Record
