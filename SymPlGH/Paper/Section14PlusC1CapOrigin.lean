module

public import SymPlGH.Paper.Section14PlusLegFvRoot

/-!
# The origin of an index of the front of a disc at the disc of the root (proof of Lemma 14.36)

At a disc with an empty front, the coordinate of the front of a disc of the pruned family at an index does not depend on
the coordinates of the outermost front, so its origin is a reader of a pairing (`legOrigin_inr_of`): the reader `i` of a
pairing of the family at a prefix of the position, whose coordinates of the readers hold the coordinate at the place
`i` (`frontVarsAt_legOrigin_pair`). The origin is a program (`legOriginP`, `legOriginP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run natProgram natProgram_run revProgram
  revProgram_run)

section Generic

variable {W A : Type} {capV : List Step → Disc W A → List ℕ}

/-- **An origin that is a reader** comes from an insertion of the chain whose readers include it. -/
theorem legOriginOf_inr : ∀ (pds : List LegPDesc) (m c i : ℕ), legOriginOf pds m = .inr (c, i) →
    ∃ k n, (.inr (k, n, c) : LegPDesc) ∈ pds ∧ i < n
  | [], m, c, i, h => by simp [legOriginOf] at h
  | d :: pds, m, c, i, h => by
      change legOriginStep d (legOriginOf pds m) = .inr (c, i) at h
      rcases ho : legOriginOf pds m with j | ⟨c', i'⟩ <;> rw [ho] at h
      · rcases d with a | ⟨k, n, c''⟩
        · simp [legOriginStep] at h
        · simp only [legOriginStep] at h
          split_ifs at h with h1 h2
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨k, n, List.mem_cons_self .., by omega⟩
      · simp only [legOriginStep] at h
        obtain ⟨k, n, hm, hi⟩ := legOriginOf_inr pds m c' i' ho
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨k, n, List.mem_cons_of_mem _ hm, hi⟩

/-- **An index whose coordinate does not depend on the outermost front has a reader as its origin.** -/
theorem legOrigin_inr_of (cv : ℕ → ℕ → ℕ) {pds : List LegPDesc} {ds : List (LegDesc W A)}
    (h : List.Forall₂ (LegDescRel capV cv) pds ds) {m v : ℕ} (hF : ∀ F, legEval capV ds F m = v) :
    ∃ c i, legOriginOf pds m = .inr (c, i) ∧ cv c i = v := by
  rcases ho : legOriginOf pds m with j | ⟨c, i⟩
  · have e := (hF fun _ => v + 1).symm
    rw [legEval_eq_originOf capV cv pds ds h, ho] at e
    simp [legResolve] at e
  · refine ⟨c, i, rfl, ?_⟩
    have e := hF fun _ => 0
    rw [legEval_eq_originOf capV cv pds ds h, ho] at e
    exact e

theorem capForall₂_mem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ a ∈ l, ∃ b ∈ l', R a b
  | [], [], _, a, h => by simp at h
  | _ :: _, b :: _, .cons hab t, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨b, List.mem_cons_self .., hab⟩
      · obtain ⟨b', hb', hr⟩ := capForall₂_mem t a h
        exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩

end Generic

variable {P : PlusData} (leaf : Disc Letter (Section14Composite.Piece P) → Bool)

/-- The chain of a position of the pruned family agrees with its coordinates at every value of the outermost front. -/
theorem frontVarsAt_legChain_all (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ)
    (Δ : Disc Letter (Section14Composite.Piece P)) (hc : CapFits List.length capV [] Δ)
    (hf : dFrontLen List.length Δ = 0) {p : List Step} {fv : List ℕ}
    (hp : (frontVarsOf List.length leaf capV [] [] Δ).lookup p = some fv) :
    ∃ ds, (legChainOf List.length leaf [] [] Δ).lookup p = some ds ∧ ∀ F, LegAgree fv (legEval capV ds F) := by
  have h := fun F => frontVarsOf_legChainOf List.length leaf capV F [] [] [] Δ hc (by simp [hf])
    (fun m hm => by simp at hm)
  obtain ⟨ds, hds, -⟩ := legLookup_forall₂ (Q := fun fv ds => LegAgree fv (legEval capV ds fun _ => 0))
    ((h fun _ => 0).imp fun _ _ h => ⟨h.1, h.2⟩) hp
  refine ⟨ds, hds, fun F => ?_⟩
  obtain ⟨ds', hds', hag⟩ := legLookup_forall₂ (Q := fun fv ds => LegAgree fv (legEval capV ds F))
    ((h F).imp fun _ _ h => ⟨h.1, h.2⟩) hp
  rw [hds] at hds'
  cases hds'
  exact hag

variable (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The origin of an index of the front of a disc of the pruned family is a reader of a pairing** at a prefix of the
position, the coordinate of the front at the index being the coordinate of that reader. -/
theorem frontVarsAt_legOrigin_pair (capV : List Step → Disc Letter (Section14Composite.Piece P) → List ℕ)
    (sΔ : SDisc P) (Δ : Disc Letter (Section14Composite.Piece P)) (hr : DRel Cat ws sΔ Δ)
    (hc : CapFits List.length capV [] Δ) (hf : dFrontLen List.length Δ = 0)
    {δ : Disc Letter (Section14Composite.Piece P)}
    {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) (capLenC : ℕ → ℕ) (capC : ℕ → ℕ → ℕ)
    (hcap : ∀ q δ', (δ', q) ∈ Δ.family → LegIsPair δ' → q <+: p → capLenC q.length = (capV q δ').length ∧
      ∀ i < (capV q δ').length, capC q.length i = (capV q δ').getD i 0)
    (m : ℕ) (hml : m < (frontVarsAt leaf capV Δ p).length) :
    ∃ i q δ', legOriginOf (((legWalk p (legNorm (Disc.stoks Cat ws sΔ), 0, 0, [])).2.2.2).map
        (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLenC)) m = .inr (q.length, i) ∧
      (δ', q) ∈ Δ.family ∧ LegIsPair δ' ∧ q <+: p ∧
      (capV q δ')[i]? = some ((frontVarsAt leaf capV Δ p).getD m 0) := by
  have hpos : p ∈ (frontVarsOf List.length leaf capV [] [] Δ).map Prod.fst := by
    rw [map_fst_frontVarsOf_nil]
    exact List.mem_map.mpr ⟨(δ, p), hm, rfl⟩
  obtain ⟨fv, hfv⟩ := legLookup_of_mem hpos
  obtain ⟨ds, hds, hag⟩ := frontVarsAt_legChain_all leaf capV Δ hc hf hfv
  have hmem := legMem_of_lookup hds
  obtain ⟨rest, extra, pextra, R', h1, h2, h3, h4⟩ :=
    legWalk_chainOf Cat ws leaf sΔ Δ hr [] [] [] [] (p, ds) hmem
  simp only [List.nil_append, List.append_nil, List.length_nil] at h1 h2 h3
  subst h1
  subst h2
  have hfa : frontVarsAt leaf capV Δ p = fv := by
    unfold frontVarsAt; rw [hfv]; rfl
  rw [hfa] at hml ⊢
  rw [h3]
  simp only
  let R : LegPDesc → LegDesc Letter (Section14Composite.Piece P) → Prop := fun pd d =>
    LegDescRel capV capC pd d ∧ ∀ k n c, pd = .inr (k, n, c) → ∃ q δ', d = .inr (k, q, δ') ∧ c = q.length ∧
      (δ', q) ∈ Δ.family ∧ LegIsPair δ' ∧ q <+: p
  have hR : List.Forall₂ R (pextra.map
      (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLenC)) ds := by
    rw [List.forall₂_map_left_iff]
    refine (legForall₂_mem h4).imp fun r d hrd => ⟨?_, ?_⟩
    · refine legConv_rel Cat ws capV p _ _ r d hrd.1 ?_
      intro k q δ' hd
      obtain ⟨hrd, hdm⟩ := hrd
      subst hd
      obtain ⟨-, -, hlen, hpre⟩ := hrd
      rcases legChainOf_pairsP leaf Δ [] [] (p, ds) hmem k q δ' hdm with h | ⟨q', hq', h, hpair⟩
      · simp at h
      · simp only [List.nil_append] at hq'
        subst hq'
        exact hcap _ δ' h hpair hpre
    · intro k n c hpd
      obtain ⟨hrd, hdm⟩ := hrd
      rcases d with a | ⟨k', q, δ'⟩
      · rcases hrd with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
          simp [legConv, h0] at hpd
      · obtain ⟨h0, h1, h2, hpre⟩ := hrd
        rcases legChainOf_pairsP leaf Δ [] [] (p, ds) hmem k' q δ' hdm with h | ⟨q', hq', h, hpair⟩
        · simp at h
        · simp only [List.nil_append] at hq'
          subst hq'
          simp only [legConv, h0, show ¬ (2 : ℕ) = 0 from by decide, show ¬ (2 : ℕ) = 1 from by decide,
            ite_false, Sum.inr.injEq, Prod.mk.injEq] at hpd
          obtain ⟨hk, -, hc'⟩ := hpd
          refine ⟨q, δ', ?_, by rw [← hc', h2], h, hpair, hpre⟩
          rw [← hk, ← h1]
          simp [legWLen_eq]
  have hR1 : List.Forall₂ (LegDescRel capV capC) (pextra.map
      (legConv (SymPlGH.Record.Direct.CoreProg.wordLens (Cat.plusProgram ws)) capLenC)) ds :=
    hR.imp fun _ _ h => h.1
  obtain ⟨c, i, ho, hv⟩ := legOrigin_inr_of capC hR1 (m := m) (v := fv.getD m 0) fun F => (hag F m hml).symm
  obtain ⟨k, n, hkm, hin⟩ := legOriginOf_inr _ m c i ho
  obtain ⟨d, -, hrel1, hrel2⟩ := capForall₂_mem hR _ hkm
  obtain ⟨q, δ', rfl, rfl, hfam, hpair, hpre⟩ := hrel2 k n c rfl
  obtain ⟨-, hn, hcv⟩ := hrel1
  refine ⟨i, q, δ', ho, hfam, hpair, hpre, ?_⟩
  rw [List.getElem?_eq_getElem (by omega), ← hv, hcv i hin, List.getD_eq_getElem _ _ (by omega)]

/-! ## The origin as a program -/

variable {I : Type} {eI : BitEncoding I} (lensP : Program I (List ℕ) eI (listBitEncoding NB))
  (capLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (toksP : Program I (List (DTok P)) eI (dtoksBits P)) (pathP : Program I (List Step) eI stepsBits)
  (mP : Program I ℕ eI NB)

/-- **The origin of an index**, as numbers (`legEncO`), as a program. -/
def legOriginP : Program I (Bool × ℕ × ℕ) eI legOB :=
  let pds := (projectSecond NB _).comp ((projectSecond NB _).comp ((projectSecond (dtoksBits P) _).comp
    (legWalkP toksP pathP)))
  let ds := mapWithProgram pds (legConvP lensP capLenP)
  legOFoldP.comp (((constant _ BB false).fanout (mP.fanout (natProgram 0))).fanout (revProgram ds))

theorem legOriginP_run (x : I) :
    (legOriginP lensP capLenP toksP pathP mP).run x =
      legEncO (legOriginOf (((legWalk (pathP.run x) (legNorm (toksP.run x), 0, 0, [])).2.2.2).map
        (legConv (lensP.run x) fun c => capLenP.run (x, c))) (mP.run x)) := by
  rw [legEncO_originOf]
  simp only [legOriginP, Program.comp_run, Program.fanout_run, projectSecond_run,
    legOFoldP_run, constant_run, natProgram_run, revProgram_run, mapWithProgram_run, legWalkP_run, legConvP_run,
    List.map_map]
  rfl

end SymPlGH.Paper.Section14Record
