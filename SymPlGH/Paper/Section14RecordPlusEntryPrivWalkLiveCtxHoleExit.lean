module

public import SymPlGH.Paper.Section14RecordZstarGateAddedChains
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSumBlindCores

/-!
# The boundary letters of a hole of a context leave the hole by a band (Section 14.10, Lemma 14.47; Lemma
14.37)

A letter of the source or of the target of a hole of a context whose first filling expands is a letter of the source or
of the target of the first filling, or it is joined by a band of the first filling to a letter outside the hole
(`ctxHole_bnd_exit`): at a composite the letters of the target of the first arm face the letters of the source of the
second arm, as many as they are. So in a first filling with empty source and target every boundary letter of a hole
is joined by a band to a letter outside it, and a chain of one band step leaves the hole there
(`ctxHole_bnd_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Exit

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **The letters of the target of the first arm of an expanding composite face as many letters of the source of the
second.** -/
theorem length_runTgt_runSrc_comp (Xe : CompressedExpansion R₀.signature) {f g : CExpr R₀.signature}
    (h : (CExpr.expandVars Xe ws (.comp f g)).isSome) (o o' : ℕ) :
    (runTgt ws f o).length = (runSrc ws g o').length := by
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨Ef, pf, Eg, pg, hf, hg, hfg, -, -⟩ := expandVars_comp_words hE
  rw [length_runTgt_outL (X := Xe) f o, length_runSrc_inL (X := Xe) g o', ← outLettersC_spec Xe ws f hf,
    ← EvenProg.inLettersC_spec Xe ws g hg, hfg]

/-- **A boundary letter of a hole of a context** is a boundary letter of the first filling, or it is joined by a band
of the first filling to a letter outside the hole. -/
theorem ctxHole_bnd_exit (Xe : CompressedExpansion R₀.signature) {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H}
    {o o' : ℕ} {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    (CExpr.expandVars Xe ws K.fillL).isSome → ∀ (b : Bool) (j : ℕ) (x : ℕ × ℕ), holeBnd ws e oE b j = some x →
      (b = true ∧ x ∈ (runSrc ws K.fillL o).map Prod.fst) ∨ (b = false ∧ x ∈ (runTgt ws K.fillL o).map Prod.fst) ∨
      ∃ (Tl Sr : List (ℕ × ℕ)) (k : ℕ) (y : ℕ × ℕ), (Tl, Sr) ∈ compPairs ws K.fillL o ∧
        ((Tl[k]? = some x ∧ Sr[k]? = some y) ∨ (Sr[k]? = some x ∧ Tl[k]? = some y)) ∧
        ¬ (oE ≤ y.1 ∧ y.1 < oE + leafCount e) := by
  induction hH with
  | here =>
      intro _ b j x hx
      cases b with
      | true =>
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
          exact Or.inl ⟨rfl, List.mem_map_of_mem (List.mem_of_getElem? hw)⟩
      | false =>
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
          exact Or.inr (Or.inl ⟨rfl, List.mem_map_of_mem (List.mem_of_getElem? hw)⟩)
  | @compL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hf ih =>
      intro hE b j x hx
      have hEa := expandVars_comp_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE
      have hr := hf.range
      rcases ih hEa.1 b j x hx with ⟨hb, hm⟩ | ⟨hb, hm⟩ | ⟨Tl, Sr, k, y, hp, hk, hy⟩
      · exact Or.inl ⟨hb, hm⟩
      · right; right
        obtain ⟨⟨x', bx⟩, hx', rfl⟩ := List.mem_map.mp hm
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx'
        have hlt : k < (runSrc ws g.fillL (o + leafCount f.fillL)).length := by
          rw [← length_runTgt_runSrc_comp Xe (f := f.fillL) (g := g.fillL) hE o]
          exact (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨yb, hyb⟩ : ∃ yb, (runSrc ws g.fillL (o + leafCount f.fillL))[k]? = some yb :=
          ⟨_, List.getElem?_eq_getElem hlt⟩
        refine ⟨_, _, k, yb.1, List.mem_cons_self, Or.inl ⟨by rw [List.getElem?_map, hk]; rfl,
          by rw [List.getElem?_map, hyb]; rfl⟩, ?_⟩
        have := runSrc_range ws g.fillL _ yb (List.mem_of_getElem? hyb)
        omega
      · exact Or.inr (Or.inr ⟨Tl, Sr, k, y, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hk, hy⟩)
  | @compR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hg ih =>
      intro hE b j x hx
      have hEa := expandVars_comp_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE
      have hr := hg.range
      rcases ih hEa.2 b j x hx with ⟨hb, hm⟩ | ⟨hb, hm⟩ | ⟨Tl, Sr, k, y, hp, hk, hy⟩
      · right; right
        obtain ⟨⟨x', bx⟩, hx', rfl⟩ := List.mem_map.mp hm
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx'
        have hlt : k < (runTgt ws f.fillL o).length := by
          rw [length_runTgt_runSrc_comp Xe (f := f.fillL) (g := g.fillL) hE o (o + leafCount f.fillL)]
          exact (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨yb, hyb⟩ : ∃ yb, (runTgt ws f.fillL o)[k]? = some yb := ⟨_, List.getElem?_eq_getElem hlt⟩
        refine ⟨_, _, k, yb.1, List.mem_cons_self, Or.inr ⟨by rw [List.getElem?_map, hk]; rfl,
          by rw [List.getElem?_map, hyb]; rfl⟩, ?_⟩
        have := runTgt_range ws f.fillL _ yb (List.mem_of_getElem? hyb)
        omega
      · exact Or.inr (Or.inl ⟨hb, by simpa [SiteCtx.fillL, runTgt] using hm⟩)
      · exact Or.inr (Or.inr ⟨Tl, Sr, k, y, List.mem_cons_of_mem _ (List.mem_append_right _ hp), hk, hy⟩)
  | @tensorL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hf ih =>
      intro hE b j x hx
      have hEa := expandVars_tensor_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE
      rcases ih hEa.1 b j x hx with ⟨hb, hm⟩ | ⟨hb, hm⟩ | ⟨Tl, Sr, k, y, hp, hk, hy⟩
      · exact Or.inl ⟨hb, by simp only [SiteCtx.fillL, runSrc, List.map_append]; exact List.mem_append_left _ hm⟩
      · exact Or.inr (Or.inl ⟨hb, by simp only [SiteCtx.fillL, runTgt, List.map_append]; exact List.mem_append_left _ hm⟩)
      · exact Or.inr (Or.inr ⟨Tl, Sr, k, y, List.mem_append_left _ hp, hk, hy⟩)
  | @tensorR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hg ih =>
      intro hE b j x hx
      have hEa := expandVars_tensor_isSome (X := Xe) (ws := ws) (f := f.fillL) (g := g.fillL) hE
      rcases ih hEa.2 b j x hx with ⟨hb, hm⟩ | ⟨hb, hm⟩ | ⟨Tl, Sr, k, y, hp, hk, hy⟩
      · exact Or.inl ⟨hb, by simp only [SiteCtx.fillL, runSrc, List.map_append]; exact List.mem_append_right _ hm⟩
      · exact Or.inr (Or.inl ⟨hb, by simp only [SiteCtx.fillL, runTgt, List.map_append]; exact List.mem_append_right _ hm⟩)
      · exact Or.inr (Or.inr ⟨Tl, Sr, k, y, List.mem_append_right _ hp, hk, hy⟩)

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}

/-- **A boundary letter of a hole of a closed first filling leaves the hole by one band step.** -/
theorem ctxHole_bnd_leaves (Xe : CompressedExpansion R₀.signature) {K : SiteCtx R₀.signature} {ρ : H}
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE') {E : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Xe ws K.fillL = some (⟨[], [], E⟩, ps)) {b : Bool} {j : ℕ} {x : ℕ × ℕ}
    (hx : holeBnd ws e oE b j = some x) :
    ∃ (s : List (FlowStep × Bool)) (w : ℕ × ℕ), LetterChainOK ws passes K.fillL x s w ∧
      ¬ (oE ≤ w.1 ∧ w.1 < oE + leafCount e) := by
  have hsrc : runSrc ws K.fillL 0 = [] := by
    rw [← List.length_eq_zero_iff, length_runSrc_inL (X := Xe), ← EvenProg.inLettersC_spec Xe ws _ hE]
    rfl
  have htgt : runTgt ws K.fillL 0 = [] := by
    rw [← List.length_eq_zero_iff, length_runTgt_outL (X := Xe), ← outLettersC_spec Xe ws _ hE]
    rfl
  rcases ctxHole_bnd_exit Xe hH (by rw [hE]; rfl) b j x hx with ⟨-, hm⟩ | ⟨-, hm⟩ | ⟨Tl, Sr, k, y, hp, hk, hy⟩
  · rw [hsrc] at hm; simp at hm
  · rw [htgt] at hm; simp at hm
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨[(.band i k, true)], y, ⟨y, ⟨Tl, Sr, hi, h1, h2⟩, rfl⟩, hy⟩
    · exact ⟨[(.band i k, false)], y, ⟨y, ⟨Tl, Sr, hi, h2, h1⟩, rfl⟩, hy⟩

end Exit

end SymPlGH.Paper.Section14Record
