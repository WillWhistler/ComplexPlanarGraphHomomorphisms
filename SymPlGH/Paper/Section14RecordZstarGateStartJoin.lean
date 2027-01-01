module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleExit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripSiteHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagKeptCtx

/-!
# A reader inside a fixed tensor of a context leaves its hole along a chain (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

A variable of the first filling of a context at a letter inside a hole is a variable of the hole there
(`varLetters_ctxHole`), and a leaf of the hole is a leaf of the filling (`leavesFrom_ctxHole`). A variable of a local
tensor with its legs, its source legs readers or identities and its target legs readers, selections or identities, sits
at a letter of its target, or at the letter of the target of a reader on a source leg, whose letter of the source is a
letter of the source of the local tensor (`wrapOcc_varLetter`). So at a closed first filling a variable of a fixed
tensor of a record in a hole leaves the hole along a chain: one read step to the source of its reader if it is on a
source leg, and one band step out of the hole (`fixed_start_leaves`, with `ctxHole_bnd_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Holes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **A variable of the first filling at a letter inside a hole is a variable of the hole.** -/
theorem varLetters_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters K.fillL vb o → oE ≤ x.1 → x.1 < oE + leafCount e →
      ∃ v', (x, v') ∈ varLetters e vbE oE := by
  induction h with
  | here => intro x v hx _ _; exact ⟨v, hx⟩
  | @compL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hf ih =>
      intro x v hx h1 h2
      have hr := hf.range
      simp only [SiteCtx.fillL, varLetters] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih hx h1 h2
      · have := varLetters_bounds_gen _ _ _ _ _ hx
        omega
  | @compR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hg ih =>
      intro x v hx h1 h2
      have hr := hg.range
      simp only [SiteCtx.fillL, varLetters] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := varLetters_bounds_gen _ _ _ _ _ hx
        omega
      · exact ih hx h1 h2
  | @tensorL f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hf ih =>
      intro x v hx h1 h2
      have hr := hf.range
      simp only [SiteCtx.fillL, varLetters] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih hx h1 h2
      · have := varLetters_bounds_gen _ _ _ _ _ hx
        omega
  | @tensorR f g vb vb' ρ o o' e e' vbE vbE' ρE oE oE' hg ih =>
      intro x v hx h1 h2
      have hr := hg.range
      simp only [SiteCtx.fillL, varLetters] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := varLetters_bounds_gen _ _ _ _ _ hx
        omega
      · exact ih hx h1 h2

/-- **A leaf of a hole is a leaf of the first filling.** -/
theorem leavesFrom_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ {q : ℕ × CExpr R₀.signature}, q ∈ leavesFrom e oE → q ∈ leavesFrom K.fillL o := by
  induction h with
  | here => exact fun hq => hq
  | compL _ ih => intro q hq; simp only [SiteCtx.fillL, leavesFrom]; exact List.mem_append_left _ (ih hq)
  | compR _ ih => intro q hq; simp only [SiteCtx.fillL, leavesFrom]; exact List.mem_append_right _ (ih hq)
  | tensorL _ ih => intro q hq; simp only [SiteCtx.fillL, leavesFrom]; exact List.mem_append_left _ (ih hq)
  | tensorR _ ih => intro q hq; simp only [SiteCtx.fillL, leavesFrom]; exact List.mem_append_right _ (ih hq)

end Holes

section Legs

variable {P : PlusData} (Cat : PlusCatalogue P) (ws₀ ws : WordProgram)

/-- **A variable of a chain of legs read by pieces of legs sits at a letter of its target.** -/
theorem readsAt_varLetter_tgt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true) :
    ∀ (w : Word) (off vb o : ℕ) {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters (Cat.readsAt ws₀ lg off w) vb o →
      x ∈ (runTgt ws (Cat.readsAt ws₀ lg off w) o).map Prod.fst
  | [], _, _, _, _, _, hx => by simp [PlusCatalogue.readsAt, varLetters] at hx
  | a :: rest, off, vb, o, x, v, hx => by
      simp only [PlusCatalogue.readsAt, varLetters, runTgt, List.map_append] at hx ⊢
      rcases List.mem_append.mp hx with hx | hx
      · refine List.mem_append_left _ ?_
        have hp := hlg off a
        generalize lg off a = c at hx hp ⊢
        cases c with
        | read b =>
            simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at hx
            obtain ⟨rfl, -⟩ := hx
            simp [runTgt]
        | select ls =>
            simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
            obtain ⟨j, hj, rfl, -⟩ := hx
            simp only [runTgt, List.map_map, List.mem_map, List.mem_range, Function.comp]
            exact ⟨j, hj, rfl⟩
        | comp _ _ => simp [legPiece] at hp
        | tensor _ _ => simp [legPiece] at hp
        | _ => simp [varLetters] at hx
      · refine List.mem_append_right _ ?_
        have hl : leafCount (lg off a) = 1 := by
          have hp := hlg off a
          generalize lg off a = c at hp ⊢
          cases c <;> simp_all [legPiece, leafCount]
        rw [hl] at hx ⊢
        exact readsAt_varLetter_tgt lg hlg rest (off + 1) _ (o + 1) hx

/-- **A variable of a chain of legs read by readers and identities sits at the letter of the target of a reader**,
whose letter of the source is a letter of the source of the chain. -/
theorem readsAt_varLetter_src (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (w : Word) (off vb o : ℕ),
      (∀ o' a, off ≤ o' → o' < off + w.length → (∃ b, lg o' a = .read b) ∨ ∃ q, lg o' a = .identity q) →
      ∀ {x : ℕ × ℕ} {v : ℕ}, (x, v) ∈ varLetters (Cat.readsAt ws₀ lg off w) vb o →
        x.2 = 1 ∧ (∃ b, (x.1, CExpr.read b) ∈ leavesFrom (Cat.readsAt ws₀ lg off w) o) ∧
          (x.1, 0) ∈ (runSrc ws (Cat.readsAt ws₀ lg off w) o).map Prod.fst
  | [], _, _, _, _, _, _, hx => by simp [PlusCatalogue.readsAt, varLetters] at hx
  | a :: rest, off, vb, o, hlg, x, v, hx => by
      simp only [PlusCatalogue.readsAt, varLetters, leavesFrom, runSrc, List.map_append] at hx ⊢
      have hp := hlg off a le_rfl (by simp)
      have hl : leafCount (lg off a) = 1 := by
        rcases hp with ⟨b, hb⟩ | ⟨q, hb⟩ <;> rw [hb] <;> rfl
      rcases List.mem_append.mp hx with hx | hx
      · rcases hp with ⟨b, hb⟩ | ⟨q, hq⟩
        · rw [hb] at hx ⊢
          simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at hx
          obtain ⟨rfl, -⟩ := hx
          refine ⟨rfl, ⟨b, List.mem_append_left _ (by simp [leavesFrom])⟩, List.mem_append_left _ ?_⟩
          simp [runSrc, lettersAt]
        · rw [hq] at hx; simp [varLetters] at hx
      · rw [hl] at hx ⊢
        obtain ⟨h1, ⟨b, hb⟩, h3⟩ := readsAt_varLetter_src lg rest (off + 1) _ (o + 1)
          (fun o' a' h₁ h₂ => hlg o' a' (by omega) (by simp; omega)) hx
        exact ⟨h1, ⟨b, List.mem_append_right _ hb⟩, List.mem_append_right _ h3⟩

/-- **A variable of a local tensor with its legs** sits at a letter of its target, or at the letter of the target of a
reader on a source leg whose letter of the source is a letter of the source of the local tensor, when the source legs
are readers or identities and all legs are pieces of legs. -/
theorem wrapOcc_varLetter (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word)
    (hsrc : ∀ o' a, o' < u.length → (∃ b, lg o' a = .read b) ∨ ∃ q, lg o' a = .identity q) (vb o : ℕ)
    {x : ℕ × ℕ} {w : ℕ} (hx : (x, w) ∈ varLetters (Cat.wrapOcc ws₀ lg k u v) vb o) :
    x ∈ (runTgt ws (Cat.wrapOcc ws₀ lg k u v) o).map Prod.fst ∨
      (x.2 = 1 ∧ (∃ b, (x.1, CExpr.read b) ∈ leavesFrom (Cat.wrapOcc ws₀ lg k u v) o) ∧
        (x.1, 0) ∈ (runSrc ws (Cat.wrapOcc ws₀ lg k u v) o).map Prod.fst) := by
  simp only [PlusCatalogue.wrapOcc, varLetters, leavesFrom, runSrc, runTgt] at hx ⊢
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨h1, ⟨b, hb⟩, h3⟩ := readsAt_varLetter_src Cat ws₀ ws lg u 0 vb o
      (fun o' a _ h => hsrc o' a (by omega)) hx
    exact Or.inr ⟨h1, ⟨b, List.mem_append_left _ hb⟩, h3⟩
  · rcases List.mem_append.mp hx with hx | hx
    · simp [varLetters] at hx
    · exact Or.inl (readsAt_varLetter_tgt Cat ws₀ ws lg hlg v _ _ _ hx)

end Legs

section Fixed

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The expansion of a fixed tensor is a local tensor with its legs, read by readers or identities at its source**:
no output read forwards is a source leg. -/
theorem fixed_node_wrapOcc (starts : ℕ → ℕ → ℕ → Bool) {env : ℕ → Option (CExpr P.R.signature)} {i : ℕ}
    {e : CExpr P.R.signature}
    (hfix : (∃ t s g, r.exprs.getD i (.cup 0) = .fixed t s g) ∨ ∃ t s g, r.exprs.getD i (.cup 0) = .fixedMap t s g)
    (hn : Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
      (r.exprs.getD i (.cup 0)) = some e) :
    ∃ (k : Fin P.R.signature.coupons) (u v : Word),
      e = Cat.wrapOcc r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0) k u v ∧
      ∀ o' a, o' < u.length →
        (∃ b, Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0 o' a = .read b) ∨
          ∃ q, Cat.stdLegS r.program (Record.fwdOut Cat K r) starts i 0 o' a = .identity q := by
  rcases hfix with ⟨t, s, g, hi⟩ | ⟨t, s, g, hi⟩ <;>
  · rw [hi] at hn
    simp only [PlusCatalogue.nodePlus, PlusCatalogue.occSelAt, PlusCatalogue.occAt] at hn
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    refine ⟨k, _, _, rfl, fun o' a ho => ?_⟩
    have hf : Record.fwdOut Cat K r i 0 o' = false := by
      simp only [Record.fwdOut, Record.legWords, hi, hk, Option.isSome_some, and_self, ↓reduceIte, fwdOutLeg,
        Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
      first | (left; exact ho) | (right; left; exact ho) | omega | simp_all
    simp only [PlusCatalogue.stdLegS, hf, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

end Fixed

end SymPlGH.Paper.Section14Record
