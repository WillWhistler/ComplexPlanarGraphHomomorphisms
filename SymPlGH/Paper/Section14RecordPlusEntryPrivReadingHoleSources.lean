module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingFixedLegs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtx

/-!
# The private variables inside the holes of a context (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

A hole of a context whose holes are sites is reached from the roots of its two fillings (`pairReach_ctxHole`): the
descent to the hole is a descent through composites and tensor products of related arms, at the same variables,
leaves and right lifts. So the sources of the sites of the hole stand in those of the roots at its variables
(`srcIn_reach`), and every private variable of the second filling is kept or lies in a hole of the context
(`srcCover_ctx`): along a common subterm the sources are its own variables.

At a fixed tensor with its legs against its evaluation, an added private variable is the variable of the selection at
an identity leg of the target (`fixed_added_pos`): the variables of the source legs and of the coupon are kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Descent

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}
  {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}

/-- **A hole of a context whose holes are sites is reached** from the roots wherever the two fillings of the context
are, at the variables, leaves and right lift of the hole. -/
theorem pairReach_ctxHole {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    K.HolesOK Site → ∀ {tb tb' ob ob' : ℕ} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        K.fillL K.fillR vb vb' tb tb' ob ob' o o' ρ σ →
      ∃ (tbE tbE' obE obE' : ℕ) (σE : TSel R₀.readerCount),
        PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
          e e' vbE vbE' tbE tbE' obE obE' oE oE' ρE σE := by
  induction hH with
  | here => exact fun _ _ _ _ _ _ h => ⟨_, _, _, _, _, h⟩
  | @compL f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hK _ _ _ _ _ h => ih hK.1 (PairReach.compL (f := f.fillL) (g := g.fillL) (f' := f.fillR)
        (g' := g.fillR) h (f.sited hK.1) (g.sited hK.2))
  | @compR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hK _ _ _ _ _ h => ih hK.2 (PairReach.compR (f := f.fillL) (g := g.fillL) (f' := f.fillR)
        (g' := g.fillR) h (f.sited hK.1) (g.sited hK.2))
  | @tensorL f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hK _ _ _ _ _ h => ih hK.1 (PairReach.tensorL (f := f.fillL) (g := g.fillL) (f' := f.fillR)
        (g' := g.fillR) h (f.sited hK.1) (g.sited hK.2))
  | @tensorR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hK _ _ _ _ _ h => ih hK.2 (PairReach.tensorR (f := f.fillL) (g := g.fillL) (f' := f.fillR)
        (g' := g.fillR) h (f.sited hK.1) (g.sited hK.2))

/-- **Every private variable of the second filling is kept or lies in a hole**: along a context whose holes are
sites without a private table outside `Lt`, reached from roots with the variable invariant, a private variable of the
second filling either has a public source in the sources of the roots or lies among the private variables of a hole
of the context. -/
theorem srcCover_ctx {Lt : ℕ → Prop}
    {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l)
    (h₀ : VarsInv X ws Lt special y y' c₀ c₀' 0 0) :
    ∀ (K : SiteCtx R₀.signature) {vb vb' tb tb' ob ob' o o' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      K.HolesOK Site →
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        K.fillL K.fillR vb vb' tb tb' ob ob' o o' ρ σ →
      ∀ j, vb' ≤ j → j < vb' + nVars K.fillR →
        (∃ i, (pairSites X ws (SpecL Lt) special c₀ c₀').1[j]? = some (some i)) ∨
        ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
          CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE' ∧ vbE' ≤ j ∧ j < vbE' + nVars e'
  | .leaf c, vb, vb', _, _, _, _, _, _, _, _, _, hr, j, h1, h2 => by
      left
      have hs := srcIn_reach (special := special) hSiteT h₀ hr
      obtain ⟨-, ⟨E, ps, hE⟩, -, -⟩ := varsInv_reach hSiteT h₀ hr
      simp only [SiteCtx.fillL, SiteCtx.fillR] at hs hE h2
      rw [pairSites_eq, reflSrc_eq_range hE] at hs
      have := hs (j - vb') (some (j - vb')) (by simp [List.getElem?_range (show j - vb' < nVars c by omega)])
      rw [show vb' + (j - vb') = j by omega] at this
      exact ⟨_, this⟩
  | .hole e e', vb, vb', _, _, _, _, o, o', ρ, _, _, _, j, h1, h2 =>
      Or.inr ⟨e, e', vb, vb', ρ, o, o', .here, h1, h2⟩
  | .comp f g, vb, vb', _, _, _, _, _, _, _, _, hK, hr, j, h1, h2 => by
      have hn : nVars (SiteCtx.comp f g).fillR = nVars f.fillR + nVars g.fillR := nVars_comp_sites _ _
      by_cases hj : j < vb' + nVars f.fillR
      · rcases srcCover_ctx hSiteT h₀ f hK.1 (PairReach.compL (f := f.fillL) (g := g.fillL) (f' := f.fillR)
          (g' := g.fillR) hr (f.sited hK.1) (g.sited hK.2)) j h1 hj with h | ⟨e, e', a, b, c, p, q, hH, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, e', a, b, c, p, q, .compL hH, h3, h4⟩
      · rcases srcCover_ctx hSiteT h₀ g hK.2 (PairReach.compR (f := f.fillL) (g := g.fillL) (f' := f.fillR)
          (g' := g.fillR) hr (f.sited hK.1) (g.sited hK.2)) j (by omega) (by omega) with
          h | ⟨e, e', a, b, c, p, q, hH, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, e', a, b, c, p, q, .compR hH, h3, h4⟩
  | .tensor f g, vb, vb', _, _, _, _, _, _, _, _, hK, hr, j, h1, h2 => by
      have hn : nVars (SiteCtx.tensor f g).fillR = nVars f.fillR + nVars g.fillR := nVars_tensor_sites _ _
      by_cases hj : j < vb' + nVars f.fillR
      · rcases srcCover_ctx hSiteT h₀ f hK.1 (PairReach.tensorL (f := f.fillL) (g := g.fillL) (f' := f.fillR)
          (g' := g.fillR) hr (f.sited hK.1) (g.sited hK.2)) j h1 hj with h | ⟨e, e', a, b, c, p, q, hH, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, e', a, b, c, p, q, .tensorL hH, h3, h4⟩
      · rcases srcCover_ctx hSiteT h₀ g hK.2 (PairReach.tensorR (f := f.fillL) (g := g.fillL) (f' := f.fillR)
          (g' := g.fillR) hr (f.sited hK.1) (g.sited hK.2)) j (by omega) (by omega) with
          h | ⟨e, e', a, b, c, p, q, hH, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, e', a, b, c, p, q, .tensorR hH, h3, h4⟩

/-- **The second site of a hole is a letter list of the second filling**: the letters of the readers of the hole are
letters of the readers of the second filling. -/
theorem CtxHole.varLetters_fillR {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ}
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    ∀ z, z ∈ varLetters e' vbE' oE' → z ∈ varLetters K.fillR vb' o' := by
  induction hH with
  | here => exact fun z hz => hz
  | compL _ ih =>
      intro z hz
      simp only [SiteCtx.fillR, varLetters, List.mem_append]
      exact Or.inl (ih z hz)
  | compR _ ih =>
      intro z hz
      simp only [SiteCtx.fillR, varLetters, List.mem_append]
      exact Or.inr (ih z hz)
  | tensorL _ ih =>
      intro z hz
      simp only [SiteCtx.fillR, varLetters, List.mem_append]
      exact Or.inl (ih z hz)
  | tensorR _ ih =>
      intro z hz
      simp only [SiteCtx.fillR, varLetters, List.mem_append]
      exact Or.inr (ih z hz)

/-- **The holes of a context carry sites.** -/
theorem CtxHole.site {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ}
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') : K.HolesOK Site → Site e e' := by
  induction hH with
  | here => exact fun h => h
  | compL _ ih => exact fun h => ih h.1
  | compR _ ih => exact fun h => ih h.2
  | tensorL _ ih => exact fun h => ih h.1
  | tensorR _ ih => exact fun h => ih h.2

end Descent

section Fixed

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **An added private variable of a fixed tensor against its evaluation is at an identity leg of its target**: the
variables of its source legs and of its coupon are kept, and the variable of the selection at the target leg `jl` is
added exactly where the leg carries no variable. -/
theorem fixed_added_pos {Lt : ℕ → Prop}
    {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (k : Fin R₀.signature.coupons) (U V : Word)
    {y y' : List (Fin d)} {vb vb' : ℕ} (src : List (Option ℕ))
    (hV : VarsInv X ws Lt (chainOrIsland isl) y y'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf)))) vb vb')
    (h : SrcIn src (pairSites X ws (SpecL Lt) (chainOrIsland isl)
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))).1 vb vb')
    (m : ℕ) (hm : m < nVars (CExpr.comp (legChain lg (.identity e0) 0 U)
      (.comp (.occ k) (.select (V.map X.letterOf)))))
    (hnone : src[vb' + m]? = some none) :
    ∃ jl, jl < V.length ∧ (chainSrc (legChain lg (.identity e0) U.length V))[jl]? = some none ∧
      m = nVars (legChain lg (.identity e0) 0 U) + 1 + jl := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  have hV' := hV
  obtain ⟨-, ⟨E, ps, hE⟩, -, -⟩ := hV'
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  have hne1 : CExpr.comp R₁ (.comp (.occ k) R₂) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hne2 : CExpr.comp (.occ k) R₂ ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  rw [pairSites_comp_ne hne1 hs1, pairSites_eq, pairSites_comp_ne hne2 hs2, pairSites_eq,
    pairSites_of_not (legChain_ne_select lg e0 _ V _ ∘ fun h => h) (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
      (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)] at h
  obtain ⟨h1, h23⟩ := srcIn_cat h
  obtain ⟨h2, h3⟩ := srcIn_cat h23
  have hl1 := length_vars_of_expandVars hE₁
  have hlo' := length_vars_of_expandVars hEo
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hl1, hlo'] at h1 h2 h3
  have hno : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have hns : nVars (CExpr.select (S := R₀.signature) (V.map X.letterOf)) = V.length := by
    simp [nVars, CExpr.varKinds]
  have hnc : nVars (CExpr.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) = nVars R₁ + (1 + V.length) := by
    rw [nVars_comp_sites, nVars_comp_sites, hno, hns]
  rw [hnc] at hm
  rcases Nat.lt_or_ge m (nVars R₁) with hlt | hge
  · have := h1 m (some m) (by simp [List.getElem?_range hlt])
    rw [hnone] at this
    simp at this
  rcases Nat.eq_or_lt_of_le hge with heq | hgt
  · subst heq
    have := h2 0 (some 0) (by rw [hno]; simp)
    rw [Nat.add_zero, hnone] at this
    simp at this
  · refine ⟨m - nVars R₁ - 1, by omega, ?_, by omega⟩
    have hlen : m - nVars R₁ - 1 < (chainSrc R₂).length := by rw [hR₂, length_chainSrc]; omega
    obtain ⟨o, ho⟩ : ∃ o, (chainSrc R₂)[m - nVars R₁ - 1]? = some o :=
      ⟨_, List.getElem?_eq_getElem hlen⟩
    have := h3 _ o ho
    rw [hno] at this
    rw [show vb' + nVars R₁ + 1 + (m - nVars R₁ - 1) = vb' + m by omega, hnone] at this
    rw [ho]
    cases o with
    | none => rfl
    | some _ => simp at this

end Fixed

end SymPlGH.Paper.Section14Record
