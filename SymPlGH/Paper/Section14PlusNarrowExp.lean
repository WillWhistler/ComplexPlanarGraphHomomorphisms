module

public import SymPlGH.Paper.Section14PlusPrefixKey

/-!
# Short words at every node of the expansion of a compressed expression (Lemma 14.36)

The expansion of a compressed expression has words of length at most `N` at every node (`Narrow`) when its coupons,
selections and juxtapositions have short words and the words of its identities, cups, caps and tables are short and
listed (`CNarrow`): the expansion of such a word is one of finitely many expressions, whose nodes have words of length
at most a fixed bound (`leafWidth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion portWordAt OExpr WordProgram Letter Word castSource
  readsOn)

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n}

/-! ## The width of an expression -/

/-- **The width of an expression**: the largest length of a word at one of its nodes. -/
def nodeWidth : ∀ {u v : List (Fin n)}, Expr S u v → ℕ
  | _, _, .coupon k => max (S.input k).length (S.output k).length
  | _, _, .id w => w.length
  | _, _, .read _ => 1
  | _, _, .comp (u := u) (w := w) f g => max (max u.length w.length) (max (nodeWidth f) (nodeWidth g))
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g =>
      max (max (u ++ u').length (v ++ v').length) (max (nodeWidth f) (nodeWidth g))

theorem narrow_exprWidth : ∀ {u v : List (Fin n)} (e : Expr S u v) (N : ℕ), nodeWidth e ≤ N → Narrow N e
  | _, _, .coupon k, N, h => ⟨le_of_max_le_left h, le_of_max_le_right h⟩
  | _, _, .id w, N, h => h
  | _, _, .read _, N, h => h
  | _, _, .comp f g, N, h => by
      simp only [nodeWidth, max_le_iff] at h
      exact ⟨h.1.1, h.1.2, narrow_exprWidth f N h.2.1, narrow_exprWidth g N h.2.2⟩
  | _, _, .tensor f g, N, h => by
      simp only [nodeWidth, max_le_iff] at h
      exact ⟨h.1.1, h.1.2, narrow_exprWidth f N h.2.1, narrow_exprWidth g N h.2.2⟩

theorem narrow_mono : ∀ {u v : List (Fin n)} (e : Expr S u v) {N N' : ℕ}, N ≤ N' → Narrow N e → Narrow N' e
  | _, _, .coupon _, _, _, hN, h => ⟨h.1.trans hN, h.2.trans hN⟩
  | _, _, .id _, _, _, hN, h => (h : _ ≤ _).trans hN
  | _, _, .read _, _, _, hN, h => (h : 1 ≤ _).trans hN
  | _, _, .comp f g, _, _, hN, h => ⟨h.1.trans hN, h.2.1.trans hN, narrow_mono f hN h.2.2.1, narrow_mono g hN h.2.2.2⟩
  | _, _, .tensor f g, _, _, hN, h =>
      ⟨h.1.trans hN, h.2.1.trans hN, narrow_mono f hN h.2.2.1, narrow_mono g hN h.2.2.2⟩

/-- The width of the expansion of a letter of a key. -/
def optWidth : Option (Σ u v, OExpr S u v) → ℕ
  | some s => nodeWidth s.2.2
  | none => 0

variable (Ls : List Letter) (B trl : ℕ) (X : CompressedExpansion S)

/-- The expansion of a leaf letter of a key: a table, an identity, a cup or a cap. -/
def leafExp : RTok n S.coupons Ls.length B → Option (Σ u v, OExpr S u v)
  | .table tr u v => (keyWordOf Ls B u).bind fun u' => (keyWordOf Ls B v).bind fun v' =>
      (X.table (if tr then trl else trl + 1) u' v').map fun e => ⟨_, _, e⟩
  | .identity w => (keyWordOf Ls B w).map fun w' => ⟨_, _, Expr.id (w'.map X.letterOf)⟩
  | .cup w => (keyWordOf Ls B w).bind fun w' => (X.cup w').map fun e => ⟨_, _, e⟩
  | .cap w => (keyWordOf Ls B w).bind fun w' => (X.cap w').map fun e => ⟨_, _, e⟩
  | _ => none

/-- **The bound of the widths of the expansions of the leaves** with short listed words. -/
def leafWidth : ℕ := ∑ t : RTok n S.coupons Ls.length B, optWidth (leafExp Ls B trl X t)

theorem optWidth_le (t : RTok n S.coupons Ls.length B) : optWidth (leafExp Ls B trl X t) ≤ leafWidth Ls B trl X :=
  Finset.single_le_sum (f := fun t => optWidth (leafExp Ls B trl X t)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

/-- **A compressed expression with short words at its coupons, selections and juxtapositions and short listed words at
its leaves.** -/
def CNarrow (N : ℕ) (ws : WordProgram) : CExpr S → Prop
  | .occ k => (S.input k).length ≤ N ∧ (S.output k).length ≤ N
  | .read _ => 1 ≤ N
  | .table _ s t => (spellCode Ls B (portWordAt ws s)).isSome ∧ (spellCode Ls B (portWordAt ws t)).isSome
  | .identity w => (spellCode Ls B (portWordAt ws w)).isSome
  | .cup w => (spellCode Ls B (portWordAt ws w)).isSome
  | .cap w => (spellCode Ls B (portWordAt ws w)).isSome
  | .select ls => ls.length ≤ N ∧ 1 ≤ N
  | .comp f g => CNarrow N ws f ∧ CNarrow N ws g
  | .tensor f g => CNarrow N ws f ∧ CNarrow N ws g ∧
      ∀ s p, CExpr.expandVars X ws (.tensor f g) = some (s, p) → s.1.length ≤ N ∧ s.2.1.length ≤ N

theorem narrow_readsOn (N : ℕ) : ∀ ls : List (Fin n), ls.length ≤ N → 1 ≤ N → Narrow N (readsOn (S := S) ls)
  | [], _, _ => by simp [readsOn, Narrow]
  | a :: ls, h, h1 => by
      simp only [readsOn]
      have ih := narrow_readsOn N ls (by simp at h; omega) h1
      show Narrow N (castSource _ (Expr.tensor (Expr.read a) (readsOn ls)))
      generalize_proofs hc
      have : ∀ {u : List (Fin n)} (hu : [a] ++ ls = u) (e : OExpr S ([a] ++ ls) ([a] ++ ls)), Narrow N e →
          Narrow N (castSource hu e) := by
        intro u hu e he; subst hu; exact he
      refine this hc _ ⟨by simpa using h, by simpa using h, h1, ih⟩

/-- **Short words at every node of the expansion.** -/
theorem narrow_of_cNarrow (htab : ∀ l u v, l ≠ trl → X.table l u v = none) (ws : WordProgram) (N : ℕ)
    (hN : leafWidth Ls B trl X ≤ N) :
    ∀ (c : CExpr S) (s : Σ u v, OExpr S u v) (p : List ℕ), CExpr.expandVars X ws c = some (s, p) →
      CNarrow Ls B X N ws c → Narrow N s.2.2 := by
  intro c
  induction c with
  | occ k =>
      intro s p h hc
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hc
  | read a =>
      intro s p h hc
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hc
  | table l s₀ t₀ =>
      intro s p h hc
      simp only [CExpr.expandVars] at h
      cases ht : X.table l (portWordAt ws s₀) (portWordAt ws t₀) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hl : l = trl := by
            by_contra hne
            rw [htab l _ _ hne] at ht
            simp at ht
          subst hl
          have hw := optWidth_le Ls B l X (.table true (spellCode Ls B (portWordAt ws s₀))
            (spellCode Ls B (portWordAt ws t₀)))
          simp only [leafExp, wordOf_spellCode Ls B hc.1, wordOf_spellCode Ls B hc.2, Option.bind_some, ite_true, ht,
            Option.map_some, optWidth] at hw
          exact narrow_exprWidth _ _ (hw.trans hN)
  | identity w =>
      intro s p h hc
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hw := optWidth_le Ls B trl X (.identity (spellCode Ls B (portWordAt ws w)))
      simp only [leafExp, wordOf_spellCode Ls B hc, Option.map_some, optWidth] at hw
      exact narrow_exprWidth _ _ (hw.trans hN)
  | cup w =>
      intro s p h hc
      simp only [CExpr.expandVars] at h
      cases ht : X.cup (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hw := optWidth_le Ls B trl X (.cup (spellCode Ls B (portWordAt ws w)))
          simp only [leafExp, wordOf_spellCode Ls B hc, Option.bind_some, ht, Option.map_some, optWidth] at hw
          exact narrow_exprWidth _ _ (hw.trans hN)
  | cap w =>
      intro s p h hc
      simp only [CExpr.expandVars] at h
      cases ht : X.cap (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hw := optWidth_le Ls B trl X (.cap (spellCode Ls B (portWordAt ws w)))
          simp only [leafExp, wordOf_spellCode Ls B hc, Option.bind_some, ht, Option.map_some, optWidth] at hw
          exact narrow_exprWidth _ _ (hw.trans hN)
  | select ls =>
      intro s p h hc
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact narrow_readsOn N ls hc.1 hc.2
  | comp f g ihf ihg =>
      intro s p h hc
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨v', w, e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only at h
              split_ifs at h with hvv
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have n1 := ihf _ _ hf hc.1
              have n2 := ihg _ _ hg hc.2
              subst hvv
              exact ⟨(narrow_words N e n1).1, (narrow_words N e' n2).2, n1, n2⟩
  | tensor f g ihf ihg =>
      intro s p h hc
      have hw := hc.2.2 s p h
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u, v, e⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨u', v', e'⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact ⟨hw.1, hw.2, ihf _ _ hf hc.1, ihg _ _ hg hc.2.1⟩

end SymPlGH.Paper.Section14Record
