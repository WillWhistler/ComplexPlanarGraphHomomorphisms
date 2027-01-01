module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSpliceMain

/-!
# The turn slots of a common subterm in the two fillings of a context (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

A common subterm of the two fillings of a context agreeing off the sites (`SameOK`) with the same turn slots at its
tables has as many turn slots in both (`nTurns_of_sameOK`), and its letters carrying turn coordinates in the second
filling are those of the first, shifted (`turnLetters_shift_same`). Along the context, a letter of a common subterm
carrying the turn coordinate `m` of the first filling is sent with its letter to the turn coordinate `turnMap m` of the
second (`turnLetters_ctx`), and every letter of a common subterm carrying a turn coordinate of the second filling
arises so (`turnLetters_ctx_rev`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **The common subterms of a context have a property.** -/
def SiteCtx.LeavesOK (P : CExpr S → Prop) : SiteCtx S → Prop
  | .leaf c => P c
  | .hole _ _ => True
  | .comp f g => f.LeavesOK P ∧ g.LeavesOK P
  | .tensor f g => f.LeavesOK P ∧ g.LeavesOK P

/-- **A letter of a common subterm in the numbering of the second filling**, by the number `p'` of its leaf there,
numbered from `o'`. -/
def SiteCtx.OffAtR : SiteCtx S → ℕ → ℕ → Prop
  | .leaf c, o', p' => o' ≤ p' ∧ p' < o' + leafCount c
  | .hole _ _, _, _ => False
  | .comp f g, o', p' => f.OffAtR o' p' ∨ g.OffAtR (o' + leafCount f.fillR) p'
  | .tensor f g, o', p' => f.OffAtR o' p' ∨ g.OffAtR (o' + leafCount f.fillR) p'

theorem SiteCtx.OffAtR.range : ∀ {K : SiteCtx S} {o' p' : ℕ}, K.OffAtR o' p' →
    o' ≤ p' ∧ p' < o' + leafCount K.fillR
  | .leaf _, _, _, h => h
  | .hole _ _, _, _, h => h.elim
  | .comp f g, o', p', h => by
      rcases h with h | h
      · have := SiteCtx.OffAtR.range h; simp only [SiteCtx.fillR, leafCount]; omega
      · have := SiteCtx.OffAtR.range h; simp only [SiteCtx.fillR, leafCount]; omega
  | .tensor f g, o', p', h => by
      rcases h with h | h
      · have := SiteCtx.OffAtR.range h; simp only [SiteCtx.fillR, leafCount]; omega
      · have := SiteCtx.OffAtR.range h; simp only [SiteCtx.fillR, leafCount]; omega

/-- **The number in the first filling of a leaf of a common subterm** of the second, numbered from `o`. -/
def SiteCtx.offMapR : SiteCtx S → ℕ → ℕ → ℕ → ℕ
  | .leaf _, o, o', p' => p' - o' + o
  | .hole _ _, _, _, p' => p'
  | .comp f g, o, o', p' => if p' < o' + leafCount f.fillR then f.offMapR o o' p'
      else g.offMapR (o + leafCount f.fillL) (o' + leafCount f.fillR) p'
  | .tensor f g, o, o', p' => if p' < o' + leafCount f.fillR then f.offMapR o o' p'
      else g.offMapR (o + leafCount f.fillL) (o' + leafCount f.fillR) p'

/-- **A leaf of a common subterm of the second filling comes from one of the first.** -/
theorem SiteCtx.offAt_offMapR : ∀ (K : SiteCtx S) (o o' p' : ℕ), K.OffAtR o' p' →
    K.OffAt o (K.offMapR o o' p') ∧ K.offMap o o' (K.offMapR o o' p') = p'
  | .leaf _, o, o', p', h => by
      simp only [SiteCtx.OffAtR] at h
      simp only [SiteCtx.OffAt, SiteCtx.offMapR, SiteCtx.offMap]
      omega
  | .hole _ _, _, _, _, h => h.elim
  | .comp f g, o, o', p', h => by
      rcases h with h | h
      · have hr := h.range
        obtain ⟨h1, h2⟩ := SiteCtx.offAt_offMapR f o o' p' h
        have hq := h1.range
        simp only [SiteCtx.offMapR, if_pos hr.2, SiteCtx.offMap, if_pos hq.2]
        exact ⟨Or.inl h1, h2⟩
      · have hr := h.range
        obtain ⟨h1, h2⟩ := SiteCtx.offAt_offMapR g (o + leafCount f.fillL) (o' + leafCount f.fillR) p' h
        have hq := h1.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ p' < o' + leafCount f.fillR by omega), SiteCtx.offMap,
          if_neg (show ¬ g.offMapR (o + leafCount f.fillL) (o' + leafCount f.fillR) p' < o + leafCount f.fillL by
            omega)]
        exact ⟨Or.inr h1, h2⟩
  | .tensor f g, o, o', p', h => by
      rcases h with h | h
      · have hr := h.range
        obtain ⟨h1, h2⟩ := SiteCtx.offAt_offMapR f o o' p' h
        have hq := h1.range
        simp only [SiteCtx.offMapR, if_pos hr.2, SiteCtx.offMap, if_pos hq.2]
        exact ⟨Or.inl h1, h2⟩
      · have hr := h.range
        obtain ⟨h1, h2⟩ := SiteCtx.offAt_offMapR g (o + leafCount f.fillL) (o' + leafCount f.fillR) p' h
        have hq := h1.range
        simp only [SiteCtx.offMapR, if_neg (show ¬ p' < o' + leafCount f.fillR by omega), SiteCtx.offMap,
          if_neg (show ¬ g.offMapR (o + leafCount f.fillL) (o' + leafCount f.fillR) p' < o + leafCount f.fillL by
            omega)]
        exact ⟨Or.inr h1, h2⟩

/-- **A leaf of a common subterm of the first filling is a leaf of one of the second.** -/
theorem SiteCtx.offAtR_offMap : ∀ (K : SiteCtx S) (o o' p : ℕ), K.OffAt o p → K.OffAtR o' (K.offMap o o' p)
  | .leaf _, o, o', p, h => by
      simp only [SiteCtx.OffAt] at h
      simp only [SiteCtx.OffAtR, SiteCtx.offMap]
      omega
  | .hole _ _, _, _, _, h => h.elim
  | .comp f g, o, o', p, h => by
      rcases h with h | h
      · have hr := h.range
        simp only [SiteCtx.offMap, if_pos hr.2]
        exact Or.inl (SiteCtx.offAtR_offMap f o o' p h)
      · have hr := h.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega)]
        exact Or.inr (SiteCtx.offAtR_offMap g _ _ p h)
  | .tensor f g, o, o', p, h => by
      rcases h with h | h
      · have hr := h.range
        simp only [SiteCtx.offMap, if_pos hr.2]
        exact Or.inl (SiteCtx.offAtR_offMap f o o' p h)
      · have hr := h.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega)]
        exact Or.inr (SiteCtx.offAtR_offMap g _ _ p h)

/-- **The leaf map of a context is one to one on the common subterms.** -/
theorem SiteCtx.offMap_inj : ∀ (K : SiteCtx S) (o o' p q : ℕ), K.OffAt o p → K.OffAt o q →
    K.offMap o o' p = K.offMap o o' q → p = q
  | .leaf _, o, o', p, q, hp, hq, h => by
      simp only [SiteCtx.OffAt] at hp hq
      simp only [SiteCtx.offMap] at h
      omega
  | .hole _ _, _, _, _, _, hp, _, _ => hp.elim
  | .comp f g, o, o', p, q, hp, hq, h => by
      have hp' := hp.range
      have hq' := hq.range
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos a.2, if_pos b.2] at h
        exact SiteCtx.offMap_inj f o o' p q hp hq h
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos a.2, if_neg (show ¬ q < o + leafCount f.fillL by omega)] at h
        have := (SiteCtx.offAtR_offMap f o o' p hp).range
        have := (SiteCtx.offAtR_offMap g _ (o' + leafCount f.fillR) q hq).range
        omega
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos b.2, if_neg (show ¬ p < o + leafCount f.fillL by omega)] at h
        have := (SiteCtx.offAtR_offMap f o o' q hq).range
        have := (SiteCtx.offAtR_offMap g _ (o' + leafCount f.fillR) p hp).range
        omega
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega),
          if_neg (show ¬ q < o + leafCount f.fillL by omega)] at h
        exact SiteCtx.offMap_inj g _ _ p q hp hq h
  | .tensor f g, o, o', p, q, hp, hq, h => by
      have hp' := hp.range
      have hq' := hq.range
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos a.2, if_pos b.2] at h
        exact SiteCtx.offMap_inj f o o' p q hp hq h
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos a.2, if_neg (show ¬ q < o + leafCount f.fillL by omega)] at h
        have := (SiteCtx.offAtR_offMap f o o' p hp).range
        have := (SiteCtx.offAtR_offMap g _ (o' + leafCount f.fillR) q hq).range
        omega
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_pos b.2, if_neg (show ¬ p < o + leafCount f.fillL by omega)] at h
        have := (SiteCtx.offAtR_offMap f o o' q hq).range
        have := (SiteCtx.offAtR_offMap g _ (o' + leafCount f.fillR) p hp).range
        omega
      · have a := hp.range; have b := hq.range
        simp only [SiteCtx.offMap, if_neg (show ¬ p < o + leafCount f.fillL by omega),
          if_neg (show ¬ q < o + leafCount f.fillL by omega)] at h
        exact SiteCtx.offMap_inj g _ _ p q hp hq h

end Leaves

section Turns

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])

/-- **The turn coordinate in the second filling of a turn coordinate of a common subterm**, its letter at the leaf
`p`. -/
def SiteCtx.turnMap : SiteCtx R₀.signature → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | .leaf _, tb, tb', _, _, m => m - tb + tb'
  | .hole _ _, _, _, _, _, m => m
  | .comp f g, tb, tb', o, p, m => if p < o + leafCount f.fillL then f.turnMap tb tb' o p m
      else g.turnMap (tb + nTurns X ws letterCup f.fillL) (tb' + nTurns X' ws' letterCup' f.fillR)
        (o + leafCount f.fillL) p m
  | .tensor f g, tb, tb', o, p, m => if p < o + leafCount f.fillL then f.turnMap tb tb' o p m
      else g.turnMap (tb + nTurns X ws letterCup f.fillL) (tb' + nTurns X' ws' letterCup' f.fillR)
        (o + leafCount f.fillL) p m

variable (tabTurns tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

theorem turnLetters_bounds_gen : ∀ (c : CExpr R₀.signature) (tb o : ℕ) (x : ℕ × ℕ) (m : ℕ),
    (x, m) ∈ turnLetters X ws letterCup tabTurns c tb o → o ≤ x.1 ∧ x.1 < o + leafCount c ∧ tb ≤ m
  | .comp f g, tb, o, x, m, h => by
      rcases List.mem_append.mp h with h | h
      · have := turnLetters_bounds_gen f tb o x m h; simp only [leafCount]; omega
      · have := turnLetters_bounds_gen g _ _ x m h; simp only [leafCount]; omega
  | .tensor f g, tb, o, x, m, h => by
      rcases List.mem_append.mp h with h | h
      · have := turnLetters_bounds_gen f tb o x m h; simp only [leafCount]; omega
      · have := turnLetters_bounds_gen g _ _ x m h; simp only [leafCount]; omega
  | .cup q, tb, o, x, m, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, hi, rfl, rfl⟩ := h
      rw [List.getD_eq_getElem _ _ hi]
      have := runTgt_range ws (CExpr.cup (S := R₀.signature) q) o _ (List.getElem_mem hi)
      simp only [leafCount] at this ⊢
      omega
  | .cap q, tb, o, x, m, h => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨i, hi, rfl, rfl⟩ := h
      rw [List.getD_eq_getElem _ _ hi]
      have := runSrc_range ws (CExpr.cap (S := R₀.signature) q) o _ (List.getElem_mem hi)
      simp only [leafCount] at this ⊢
      omega
  | .table l s t, tb, o, x, m, h => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨p, -, rfl, rfl⟩ := h
      simp [leafCount]
  | .occ _, _, _, _, _, h | .read _, _, _, _, _, h | .select _, _, _, _, _, h | .identity _, _, _, _, _, h => by
      simp [turnLetters] at h

variable {d : ℕ} {H : Type} (tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount →
  TSel R₀.readerCount)

/-- **A subterm agreeing off the sites has as many turn slots in both expressions.** -/
theorem nTurns_of_sameOK : ∀ c : CExpr R₀.signature, SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    nTurns X' ws' letterCup' c = nTurns X ws letterCup c
  | .comp f g, h => by
      rw [Evaluation.Odd.Record.nTurns_comp, Evaluation.Odd.Record.nTurns_comp, nTurns_of_sameOK f h.1, nTurns_of_sameOK g h.2]
  | .tensor f g, h => by
      rw [nTurns_tensor, nTurns_tensor, nTurns_of_sameOK f h.1, nTurns_of_sameOK g h.2]
  | .table _ _ _, h => h.2.2.2
  | .identity _, h => h.2
  | .cup _, h => h.2
  | .cap _, h => h.2
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

/-- **The letters carrying turn coordinates of a subterm agreeing off the sites with the same turn slots at its
tables** are those of the first expression, shifted to the leaves from `o'` and the turn slots from `tb'`. -/
theorem turnLetters_shift_same : ∀ (c : CExpr R₀.signature) (tb tb' o o' : ℕ),
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c →
    (∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom c o → tabTurns' l s t = tabTurns l s t) →
    turnLetters X' ws' letterCup' tabTurns' c tb' o' =
      (turnLetters X ws letterCup tabTurns c tb o).map fun e => ((e.1.1 - o + o', e.1.2), e.2 - tb + tb')
  | .comp f g, tb, tb', o, o', h, ht => by
      simp only [turnLetters, List.map_append]
      rw [turnLetters_shift_same f tb tb' o o' h.1 (fun p l s t hp => ht p l s t (List.mem_append_left _ hp)),
        turnLetters_shift_same g (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f)
          (o + leafCount f) (o' + leafCount f) h.2 (fun p l s t hp => ht p l s t (List.mem_append_right _ hp)),
        nTurns_of_sameOK X X' ws ws' letterCup letterCup' tabF tabF' f h.1]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := turnLetters_bounds_gen X ws letterCup tabTurns g _ _ e.1 e.2 he
      simp only [Prod.mk.injEq]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
  | .tensor f g, tb, tb', o, o', h, ht => by
      simp only [turnLetters, List.map_append]
      rw [turnLetters_shift_same f tb tb' o o' h.1 (fun p l s t hp => ht p l s t (List.mem_append_left _ hp)),
        turnLetters_shift_same g (tb + nTurns X ws letterCup f) (tb' + nTurns X' ws' letterCup' f)
          (o + leafCount f) (o' + leafCount f) h.2 (fun p l s t hp => ht p l s t (List.mem_append_right _ hp)),
        nTurns_of_sameOK X X' ws ws' letterCup letterCup' tabF tabF' f h.1]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have := turnLetters_bounds_gen X ws letterCup tabTurns g _ _ e.1 e.2 he
      simp only [Prod.mk.injEq]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
  | .cup q, tb, tb', o, o', h, _ => by
      have hr := runTgt_portsShift (ws := ws) (ws' := ws') (CExpr.cup (S := R₀.signature) q) o o' h.1
      simp only [turnLetters, List.map_map]
      rw [hr, List.length_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, corrRun, Prod.mk.injEq]
      have := runTgt_range ws (CExpr.cup (S := R₀.signature) q) o _ (List.getElem_mem hi)
      exact ⟨trivial, by omega⟩
  | .cap q, tb, tb', o, o', h, _ => by
      have hr := runSrc_portsShift (ws := ws) (ws' := ws') (CExpr.cap (S := R₀.signature) q) o o' h.1
      simp only [turnLetters, List.map_map]
      rw [hr, List.length_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, corrRun, Prod.mk.injEq]
      have := runSrc_range ws (CExpr.cap (S := R₀.signature) q) o _ (List.getElem_mem hi)
      exact ⟨trivial, by omega⟩
  | .table l s t, tb, tb', o, o', h, ht => by
      have e := ht o l s t (by simp [leavesFrom])
      simp only [turnLetters, List.map_map, e, h.2.1]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨⟨by omega, trivial⟩, by omega⟩
  | .occ _, _, _, _, _, _, _ | .read _, _, _, _, _, _, _ | .select _, _, _, _, _, _, _
  | .identity _, _, _, _, _, _, _ => by simp [turnLetters]

variable {X X' ws ws' letterCup letterCup' tabTurns tabTurns' tabF tabF'}

/-- **A letter of a common subterm carrying a turn coordinate of the first filling carries its mapped turn coordinate
of the second**, at the mapped leaf. -/
theorem turnLetters_ctx : ∀ (K : SiteCtx R₀.signature) (tb tb' o o' : ℕ),
    K.LeavesOK (SameOK X X' ws ws' letterCup letterCup' tabF tabF') →
    (∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL o → tabTurns' l s t = tabTurns l s t) →
    ∀ (x : ℕ × ℕ) (m : ℕ), K.OffAt o x.1 → (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL tb o →
      ((K.offMap o o' x.1, x.2), K.turnMap X X' ws ws' letterCup letterCup' tb tb' o x.1 m) ∈
        turnLetters X' ws' letterCup' tabTurns' K.fillR tb' o'
  | .leaf c, tb, tb', o, o', hK, ht, x, m, _, h => by
      show ((x.1 - o + o', x.2), m - tb + tb') ∈ turnLetters X' ws' letterCup' tabTurns' c tb' o'
      rw [turnLetters_shift_same X X' ws ws' letterCup letterCup' tabTurns tabTurns' tabF tabF' c tb tb' o o' hK ht]
      exact List.mem_map.mpr ⟨(x, m), h, rfl⟩
  | .hole _ _, _, _, _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, tb, tb', o, o', hK, ht, x, m, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnLetters] at h ⊢
      have htf : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom f.fillL o → tabTurns' l s t = tabTurns l s t :=
        fun p l s t hp => ht p l s t (List.mem_append_left _ hp)
      have htg : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom g.fillL (o + leafCount f.fillL) →
          tabTurns' l s t = tabTurns l s t := fun p l s t hp => ht p l s t (List.mem_append_right _ hp)
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (turnLetters_ctx f tb tb' o o' hK.1 htf x m hp h)
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
        · exact List.mem_append_right _ (turnLetters_ctx g _ _ _ _ hK.2 htg x m hp h)
  | .tensor f g, tb, tb', o, o', hK, ht, x, m, hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnLetters] at h ⊢
      have htf : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom f.fillL o → tabTurns' l s t = tabTurns l s t :=
        fun p l s t hp => ht p l s t (List.mem_append_left _ hp)
      have htg : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom g.fillL (o + leafCount f.fillL) →
          tabTurns' l s t = tabTurns l s t := fun p l s t hp => ht p l s t (List.mem_append_right _ hp)
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.turnMap, if_pos hr.2]
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (turnLetters_ctx f tb tb' o o' hK.1 htf x m hp h)
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
      · have hr := hp.range
        simp only [SiteCtx.offMap, SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X ws letterCup tabTurns _ _ _ x m h; omega
        · exact List.mem_append_right _ (turnLetters_ctx g _ _ _ _ hK.2 htg x m hp h)

/-- **Every letter of a common subterm carrying a turn coordinate of the second filling comes from the first**: from
a letter of the mapped leaf carrying a turn coordinate mapped to it. -/
theorem turnLetters_ctx_rev : ∀ (K : SiteCtx R₀.signature) (tb tb' o o' : ℕ),
    K.LeavesOK (SameOK X X' ws ws' letterCup letterCup' tabF tabF') →
    (∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom K.fillL o → tabTurns' l s t = tabTurns l s t) →
    ∀ (x' : ℕ × ℕ) (m' : ℕ), K.OffAtR o' x'.1 → (x', m') ∈ turnLetters X' ws' letterCup' tabTurns' K.fillR tb' o' →
      ∃ (x : ℕ × ℕ) (m : ℕ), K.OffAt o x.1 ∧ (x, m) ∈ turnLetters X ws letterCup tabTurns K.fillL tb o ∧
        x' = (K.offMap o o' x.1, x.2) ∧ m' = K.turnMap X X' ws ws' letterCup letterCup' tb tb' o x.1 m
  | .leaf c, tb, tb', o, o', hK, ht, x', m', hp, h => by
      change (x', m') ∈ turnLetters X' ws' letterCup' tabTurns' c tb' o' at h
      rw [turnLetters_shift_same X X' ws ws' letterCup letterCup' tabTurns tabTurns' tabF tabF' c tb tb' o o' hK ht] at h
      obtain ⟨⟨x, m⟩, hm, he⟩ := List.mem_map.mp h
      have hb := turnLetters_bounds_gen X ws letterCup tabTurns c tb o x m hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, m, ⟨hb.1, hb.2.1⟩, hm, rfl, rfl⟩
  | .hole _ _, _, _, _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, tb, tb', o, o', hK, ht, x', m', hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnLetters] at h ⊢
      have htf : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom f.fillL o → tabTurns' l s t = tabTurns l s t :=
        fun p l s t hp => ht p l s t (List.mem_append_left _ hp)
      have htg : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom g.fillL (o + leafCount f.fillL) →
          tabTurns' l s t = tabTurns l s t := fun p l s t hp => ht p l s t (List.mem_append_right _ hp)
      rcases hp with hp | hp
      · have hr := hp.range
        rcases List.mem_append.mp h with h | h
        · obtain ⟨x, m, h1, h2, h3, h4⟩ := turnLetters_ctx_rev f tb tb' o o' hK.1 htf x' m' hp h
          have hq := h1.range
          refine ⟨x, m, Or.inl h1, List.mem_append_left _ h2, ?_, ?_⟩
          · simp only [SiteCtx.offMap, if_pos hq.2]; exact h3
          · simp only [SiteCtx.turnMap, if_pos hq.2]; exact h4
        · have := turnLetters_bounds_gen X' ws' letterCup' tabTurns' _ _ _ x' m' h; omega
      · have hr := hp.range
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X' ws' letterCup' tabTurns' _ _ _ x' m' h; omega
        · obtain ⟨x, m, h1, h2, h3, h4⟩ := turnLetters_ctx_rev g _ _ _ _ hK.2 htg x' m' hp h
          have hq := h1.range
          refine ⟨x, m, Or.inr h1, List.mem_append_right _ h2, ?_, ?_⟩
          · simp only [SiteCtx.offMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h3
          · simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h4
  | .tensor f g, tb, tb', o, o', hK, ht, x', m', hp, h => by
      simp only [SiteCtx.fillL, SiteCtx.fillR, turnLetters] at h ⊢
      have htf : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom f.fillL o → tabTurns' l s t = tabTurns l s t :=
        fun p l s t hp => ht p l s t (List.mem_append_left _ hp)
      have htg : ∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom g.fillL (o + leafCount f.fillL) →
          tabTurns' l s t = tabTurns l s t := fun p l s t hp => ht p l s t (List.mem_append_right _ hp)
      rcases hp with hp | hp
      · have hr := hp.range
        rcases List.mem_append.mp h with h | h
        · obtain ⟨x, m, h1, h2, h3, h4⟩ := turnLetters_ctx_rev f tb tb' o o' hK.1 htf x' m' hp h
          have hq := h1.range
          refine ⟨x, m, Or.inl h1, List.mem_append_left _ h2, ?_, ?_⟩
          · simp only [SiteCtx.offMap, if_pos hq.2]; exact h3
          · simp only [SiteCtx.turnMap, if_pos hq.2]; exact h4
        · have := turnLetters_bounds_gen X' ws' letterCup' tabTurns' _ _ _ x' m' h; omega
      · have hr := hp.range
        rcases List.mem_append.mp h with h | h
        · have := turnLetters_bounds_gen X' ws' letterCup' tabTurns' _ _ _ x' m' h; omega
        · obtain ⟨x, m, h1, h2, h3, h4⟩ := turnLetters_ctx_rev g _ _ _ _ hK.2 htg x' m' hp h
          have hq := h1.range
          refine ⟨x, m, Or.inr h1, List.mem_append_right _ h2, ?_, ?_⟩
          · simp only [SiteCtx.offMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h3
          · simp only [SiteCtx.turnMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]; exact h4

end Turns

section MatchLeaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

/-- **The common subterms of a matched context agree off the sites.** -/
theorem leavesOK_of_ctxMatch {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) :
    K.LeavesOK (SameOK X X' ws ws' letterCup letterCup' tabF tabF') := by
  induction h with
  | leaf hs _ _ => exact hs
  | hole _ => trivial
  | comp _ _ _ ihf ihg => exact ⟨ihf, ihg⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩

end MatchLeaves

end SymPlGH.Paper.Section14Record
