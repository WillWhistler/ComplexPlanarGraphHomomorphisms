module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSources

/-!
# The sites of the comparison at a hole of the context (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

Over a context whose holes are sites without a private table outside `L`, filled by a good pair whose public
expression expands with its tables in `L`, the sites of the comparison (`pairSites` with the special pairs `SpecL L`)
follow the context down to every hole: from the first variables of the hole on, the sources of the whole are the
sources of the sites of the hole, shifted to its first public variable, and the forced values of the whole are those of
the sites of the hole (`sitesSlice_ctxHole`). The variables of a hole lie among the variables of the fillings
(`CtxHole.vars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open PlanarCounting.Statement (ExactFieldPresentation)

section Slices

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {L : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

variable (X ws L special) in
/-- **The sites of a subpair placed in the sites of the whole**: the sources `srcs` hold, from the private variable
`vb'` on, the sources of the sites of the pair shifted to the public variable `vb`, and the forced values `forced`
hold, from the public variable `vb` on, the forced values of the sites of the pair. -/
def SitesSlice (srcs : List (Option ℕ)) (forced : List (Option (Fin d))) (c c' : CExpr S) (vb vb' : ℕ) : Prop :=
  LenGood X ws (SpecL L) special c c' ∧ (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧ c.TablesIn L ∧
    (∀ j, j < nVars c' → srcs[vb' + j]? = ((pairSites X ws (SpecL L) special c c').1[j]?).map (Option.map (· + vb))) ∧
    ∀ i, i < nVars c → forced[vb + i]? = (pairSites X ws (SpecL L) special c c').2[i]?

theorem getElem?_reflForced {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) {i : ℕ} (hi : i < nVars c) :
    (reflForced (d := d) X ws c)[i]? = some none := by
  have hl := length_vars_of_expandVars hE
  simp [reflForced, hl, hi]

/-- The sites of the arms of an equal pair, from those of the whole. -/
theorem sitesSlice_refl_arms {srcs : List (Option ℕ)} {forced : List (Option (Fin d))} {f g c : CExpr S} {vb vb' : ℕ}
    (hc : nVars c = nVars f + nVars g) {Ec : Σ u v, OExpr S u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X ws c = some (Ec, pc)) {Ef : Σ u v, OExpr S u v} {pf : List ℕ}
    (hEf : CExpr.expandVars X ws f = some (Ef, pf)) {Eg : Σ u v, OExpr S u v} {pg : List ℕ}
    (hEg : CExpr.expandVars X ws g = some (Eg, pg)) (hTf : f.TablesIn L) (hTg : g.TablesIn L)
    (h4 : ∀ j, j < nVars c → srcs[vb' + j]? = ((reflSrc X ws c)[j]?).map (Option.map (· + vb)))
    (h5 : ∀ i, i < nVars c → forced[vb + i]? = (reflForced X ws c)[i]?) :
    SitesSlice X ws L special srcs forced f f vb vb' ∧
      SitesSlice X ws L special srcs forced g g (vb + nVars f) (vb' + nVars f) := by
  have hrefl : ∀ j, j < nVars c → srcs[vb' + j]? = some (some (j + vb)) := by
    intro j hj
    rw [h4 j hj, getElem?_reflSrc hEc hj]
    rfl
  have hfor : ∀ i, i < nVars c → forced[vb + i]? = some none := fun i hi => by
    rw [h5 i hi, getElem?_reflForced hEc hi]
  refine ⟨⟨lenGood_self f, ⟨_, _, hEf⟩, hTf, fun j hj => ?_, fun i hi => ?_⟩,
    ⟨lenGood_self g, ⟨_, _, hEg⟩, hTg, fun j hj => ?_, fun i hi => ?_⟩⟩
  · rw [pairSites_eq, getElem?_reflSrc hEf hj, hrefl j (by omega)]
    rfl
  · rw [pairSites_eq, getElem?_reflForced hEf hi, hfor i (by omega)]
  · rw [pairSites_eq, getElem?_reflSrc hEg hj, show vb' + nVars f + j = vb' + (nVars f + j) by omega,
      hrefl _ (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · rw [pairSites_eq, getElem?_reflForced hEg hi, show vb + nVars f + i = vb + (nVars f + i) by omega,
      hfor _ (by omega)]

/-- The sites of the arms of a pair which is not equal and not special, from those of the whole. -/
theorem sitesSlice_cat_arms {srcs : List (Option ℕ)} {forced : List (Option (Fin d))} {f g f' g' c c' : CExpr S}
    {vb vb' : ℕ} (hc : nVars c = nVars f + nVars g) (hc' : nVars c' = nVars f' + nVars g')
    (hcat : pairSites X ws (SpecL L) special c c' =
      catSites (pairSites X ws (SpecL L) special f f') (pairSites X ws (SpecL L) special g g'))
    (h1 : LenGood X ws (SpecL L) special f f') (h2 : LenGood X ws (SpecL L) special g g')
    {Ef : Σ u v, OExpr S u v} {pf : List ℕ} (hEf : CExpr.expandVars X ws f = some (Ef, pf))
    {Eg : Σ u v, OExpr S u v} {pg : List ℕ} (hEg : CExpr.expandVars X ws g = some (Eg, pg))
    (hTf : f.TablesIn L) (hTg : g.TablesIn L)
    (h4 : ∀ j, j < nVars c' → srcs[vb' + j]? =
      ((pairSites X ws (SpecL L) special c c').1[j]?).map (Option.map (· + vb)))
    (h5 : ∀ i, i < nVars c → forced[vb + i]? = (pairSites X ws (SpecL L) special c c').2[i]?) :
    SitesSlice X ws L special srcs forced f f' vb vb' ∧
      SitesSlice X ws L special srcs forced g g' (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨a1, a2, -⟩ := pairSites_ok f f' h1 hEf
  rw [hcat] at h4 h5
  refine ⟨⟨h1, ⟨_, _, hEf⟩, hTf, fun j hj => ?_, fun i hi => ?_⟩,
    ⟨h2, ⟨_, _, hEg⟩, hTg, fun j hj => ?_, fun i hi => ?_⟩⟩
  · rw [h4 j (by omega)]
    simp only [catSites]
    rw [List.getElem?_append_left (by omega)]
  · rw [h5 i (by omega)]
    simp only [catSites]
    rw [List.getElem?_append_left (by omega)]
  · rw [show vb' + nVars f' + j = vb' + (nVars f' + j) by omega, h4 _ (by omega)]
    simp only [catSites, shiftSrc]
    rw [List.getElem?_append_right (by omega), a2, Nat.add_sub_cancel_left, List.getElem?_map, a1]
    cases (pairSites X ws (SpecL L) special g g').1[j]? with
    | none => rfl
    | some o =>
        cases o with
        | none => rfl
        | some i => simp only [Option.map_some, Option.some.injEq]; omega
  · rw [show vb + nVars f + i = vb + (nVars f + i) by omega, h5 _ (by omega)]
    simp only [catSites]
    rw [List.getElem?_append_right (by omega), a1, Nat.add_sub_cancel_left]

variable {Site : CExpr S → CExpr S → Prop}

/-- The sites of the arms of a composite of a context, from those of the whole. -/
theorem sitesSlice_comp_arms (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l)
    {srcs : List (Option ℕ)} {forced : List (Option (Fin d))} (f g : SiteCtx S) (hH : f.HolesOK Site) {vb vb' : ℕ}
    (hS : SitesSlice X ws L special srcs forced (.comp f.fillL g.fillL) (.comp f.fillR g.fillR) vb vb') :
    SitesSlice X ws L special srcs forced f.fillL f.fillR vb vb' ∧
      SitesSlice X ws L special srcs forced g.fillL g.fillR (vb + nVars f.fillL) (vb' + nVars f.fillR) := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, h4, h5⟩ := hS
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
  have hnv := nVars_comp_sites f.fillL g.fillL
  have hnv' := nVars_comp_sites f.fillR g.fillR
  by_cases he : CExpr.comp f.fillL g.fillL = .comp f.fillR g.fillR
  · obtain ⟨e1, e2⟩ := CExpr.comp.inj he
    have h4' := h4
    have h5' := h5
    rw [← e1, ← e2, pairSites_eq] at h4' h5'
    have := sitesSlice_refl_arms (special := special) (L := L) hnv hE hEf hEg hT.1 hT.2 h4' h5'
    rw [← e1, ← e2]
    exact this
  · have hs : ¬ SpecL L (CExpr.comp f.fillL g.fillL) (.comp f.fillR g.fillR) := by
      rintro ⟨l, s, t, e, hb, hl⟩
      obtain ⟨hft, -⟩ := CExpr.comp.inj hb
      cases f with
      | leaf c =>
          simp only [SiteCtx.fillL, SiteCtx.fillR] at hft hT
          subst hft
          exact hl hT.1
      | hole e₁ e₁' => exact hl (hSiteT e₁ e₁' l s t hH hft)
      | comp _ _ => simp [SiteCtx.fillR] at hft
      | tensor _ _ => simp [SiteCtx.fillR] at hft
    obtain ⟨g1, g2⟩ := lenGood_comp_ne he hs hg
    exact sitesSlice_cat_arms hnv hnv' (pairSites_comp_ne he hs) g1 g2 hEf hEg hT.1 hT.2 h4 h5

/-- The sites of the arms of a tensor product of a context, from those of the whole. -/
theorem sitesSlice_tensor_arms {srcs : List (Option ℕ)} {forced : List (Option (Fin d))} (f g : SiteCtx S)
    {vb vb' : ℕ}
    (hS : SitesSlice X ws L special srcs forced (.tensor f.fillL g.fillL) (.tensor f.fillR g.fillR) vb vb') :
    SitesSlice X ws L special srcs forced f.fillL f.fillR vb vb' ∧
      SitesSlice X ws L special srcs forced g.fillL g.fillR (vb + nVars f.fillL) (vb' + nVars f.fillR) := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, h4, h5⟩ := hS
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
  have hnv := nVars_tensor_sites f.fillL g.fillL
  have hnv' := nVars_tensor_sites f.fillR g.fillR
  by_cases he : CExpr.tensor f.fillL g.fillL = .tensor f.fillR g.fillR
  · obtain ⟨e1, e2⟩ := CExpr.tensor.inj he
    have h4' := h4
    have h5' := h5
    rw [← e1, ← e2, pairSites_eq] at h4' h5'
    have := sitesSlice_refl_arms (special := special) (L := L) hnv hE hEf hEg hT.1 hT.2 h4' h5'
    rw [← e1, ← e2]
    exact this
  · have hs : ¬ SpecL L (CExpr.tensor f.fillL g.fillL) (.tensor f.fillR g.fillR) := by
      rintro ⟨l, s, t, e, hb, -⟩
      cases hb
    obtain ⟨g1, g2⟩ := lenGood_tensor_ne he hs hg
    exact sitesSlice_cat_arms hnv hnv' (pairSites_tensor_ne he hs) g1 g2 hEf hEg hT.1 hT.2 h4 h5

end Slices

section Holes

variable {L' : ExactFieldPresentation} {R₀ RT : RecordDatum L'} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {Xh : CompressedExpansion R₀.signature} {wsh : WordProgram} {d : ℕ}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {L : ℕ → Prop}
  {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
  {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The sites of the comparison follow the context down to its holes**: at a hole of a context whose holes are
sites without a private table outside `L`, the sites of the whole restrict to the sites of the hole at its first
variables. -/
theorem sitesSlice_ctxHole (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l)
    {srcs : List (Option ℕ)} {forced : List (Option (Fin d))} {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H}
    {o o' : ℕ} {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (h : CtxHole T Xh wsh K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    K.HolesOK Site → SitesSlice X ws L special srcs forced K.fillL K.fillR vb vb' →
      SitesSlice X ws L special srcs forced e e' vbE vbE' := by
  induction h with
  | here => exact fun _ hS => hS
  | compL _ ih => exact fun hH hS => ih hH.1 (sitesSlice_comp_arms hSiteT _ _ hH.1 hS).1
  | @compR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hH hS => ih hH.2 (sitesSlice_comp_arms hSiteT f g hH.1 hS).2
  | tensorL _ ih => exact fun hH hS => ih hH.1 (sitesSlice_tensor_arms _ _ hS).1
  | @tensorR f g _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact fun hH hS => ih hH.2 (sitesSlice_tensor_arms f g hS).2

/-- **The variables of a hole lie among the variables of the fillings.** -/
theorem CtxHole.vars {K : SiteCtx R₀.signature} {vb vb' : ℕ} {ρ : H} {o o' : ℕ} {e e' : CExpr R₀.signature}
    {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ} (h : CtxHole T Xh wsh K vb vb' ρ o o' e e' vbE vbE' ρE oE oE') :
    vb ≤ vbE ∧ vbE + nVars e ≤ vb + nVars K.fillL ∧ vb' ≤ vbE' ∧ vbE' + nVars e' ≤ vb' + nVars K.fillR := by
  induction h with
  | here => simp [SiteCtx.fillL, SiteCtx.fillR]
  | compL _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, nVars_comp_sites]; omega
  | compR _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, nVars_comp_sites]; omega
  | tensorL _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, nVars_tensor_sites]; omega
  | tensorR _ ih => simp only [SiteCtx.fillL, SiteCtx.fillR, nVars_tensor_sites]; omega

end Holes

end SymPlGH.Paper.Section14Record
