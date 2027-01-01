module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSiteMap
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordZstarGateNames

/-!
# The sources of the sites along the context of the sites (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

Over a context whose holes are sites without a private table outside `L`, filled by a good pair whose public
expression expands with its tables in `L`, the sources of the sites of the comparison (`pairSites` with the special
pairs `SpecL L`) follow the context: at a composite of the context the pair is equal or not special (a first arm that
is a table outside `L` would be a public table outside `L` or a site with such a private table), so the sources
split as the context does, and at a common subterm every private variable has the public variable at its place as its
source. A public variable of a common subterm is therefore the source of its variable in the second filling
(`varMap`) and of no other private variable (`ctxSites_src`), and it is kept there (`privVarOf_ctxSites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {L : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}
  {Site : CExpr S → CExpr S → Prop}

variable (X ws L special) in
/-- **The sources of a subpair placed in the sources of the whole**: the sources `srcs` hold, from the private
variable `vb'` on, the sources of the sites of the pair shifted to the public variable `vb`, and every private
variable of `srcs` whose source is a public variable of the pair is a private variable of the pair. -/
def SrcsAt (srcs : List (Option ℕ)) (c c' : CExpr S) (vb vb' : ℕ) : Prop :=
  LenGood X ws (SpecL L) special c c' ∧ (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧ c.TablesIn L ∧
    (∀ j, j < nVars c' → srcs[vb' + j]? = ((pairSites X ws (SpecL L) special c c').1[j]?).map (Option.map (· + vb))) ∧
    ∀ i w, srcs[i]? = some (some w) → vb ≤ w → w < vb + nVars c → vb' ≤ i ∧ i < vb' + nVars c'

theorem getElem?_reflSrc {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) {j : ℕ} (hj : j < nVars c) :
    (reflSrc X ws c)[j]? = some (some j) := by
  have hl := length_vars_of_expandVars hE
  simp [reflSrc, hl, hj]

theorem mem_reflSrc {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) {j w : ℕ} (h : (reflSrc X ws c)[j]? = some (some w)) :
    w = j ∧ j < nVars c := by
  have hl := length_vars_of_expandVars hE
  simp only [reflSrc, List.getElem?_map, hl] at h
  by_cases hj : j < nVars c
  · rw [List.getElem?_range hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨h.symm, hj⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h

/-- The sources of the arms of an equal composite or tensor product, from those of the whole. -/
theorem srcsAt_refl_arms {srcs : List (Option ℕ)} {f g c : CExpr S} {vb vb' : ℕ}
    (hc : nVars c = nVars f + nVars g) {Ec : Σ u v, OExpr S u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X ws c = some (Ec, pc)) {Ef : Σ u v, OExpr S u v} {pf : List ℕ}
    (hEf : CExpr.expandVars X ws f = some (Ef, pf)) {Eg : Σ u v, OExpr S u v} {pg : List ℕ}
    (hEg : CExpr.expandVars X ws g = some (Eg, pg)) (hTf : f.TablesIn L) (hTg : g.TablesIn L)
    (h4 : ∀ j, j < nVars c → srcs[vb' + j]? = ((reflSrc X ws c)[j]?).map (Option.map (· + vb)))
    (h5 : ∀ i w, srcs[i]? = some (some w) → vb ≤ w → w < vb + nVars c → vb' ≤ i ∧ i < vb' + nVars c) :
    SrcsAt X ws L special srcs f f vb vb' ∧ SrcsAt X ws L special srcs g g (vb + nVars f) (vb' + nVars f) := by
  have hrefl : ∀ j, j < nVars c → srcs[vb' + j]? = some (some (j + vb)) := by
    intro j hj
    rw [h4 j hj, getElem?_reflSrc hEc hj]
    rfl
  refine ⟨⟨lenGood_self f, ⟨_, _, hEf⟩, hTf, fun j hj => ?_, fun i w hi h1 h2 => ?_⟩,
    ⟨lenGood_self g, ⟨_, _, hEg⟩, hTg, fun j hj => ?_, fun i w hi h1 h2 => ?_⟩⟩
  · rw [pairSites_eq, getElem?_reflSrc hEf hj, hrefl j (by omega)]
    rfl
  · obtain ⟨i1, i2⟩ := h5 i w hi h1 (by omega)
    have := hrefl (i - vb') (by omega)
    rw [show vb' + (i - vb') = i by omega, hi] at this
    simp only [Option.some.injEq] at this
    omega
  · rw [pairSites_eq, getElem?_reflSrc hEg hj, show vb' + nVars f + j = vb' + (nVars f + j) by omega,
      hrefl _ (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    omega
  · obtain ⟨i1, i2⟩ := h5 i w hi (by omega) (by omega)
    have := hrefl (i - vb') (by omega)
    rw [show vb' + (i - vb') = i by omega, hi] at this
    simp only [Option.some.injEq] at this
    omega

/-- The sources of the arms of a composite or tensor product which is not equal and not special, from those of the
whole. -/
theorem srcsAt_cat_arms {srcs : List (Option ℕ)} {f g f' g' c c' : CExpr S} {vb vb' : ℕ}
    (hc : nVars c = nVars f + nVars g) (hc' : nVars c' = nVars f' + nVars g')
    (hcat : pairSites X ws (SpecL L) special c c' =
      catSites (pairSites X ws (SpecL L) special f f') (pairSites X ws (SpecL L) special g g'))
    (h1 : LenGood X ws (SpecL L) special f f') (h2 : LenGood X ws (SpecL L) special g g')
    {Ef : Σ u v, OExpr S u v} {pf : List ℕ} (hEf : CExpr.expandVars X ws f = some (Ef, pf))
    {Eg : Σ u v, OExpr S u v} {pg : List ℕ} (hEg : CExpr.expandVars X ws g = some (Eg, pg))
    (hTf : f.TablesIn L) (hTg : g.TablesIn L)
    (h4 : ∀ j, j < nVars c' → srcs[vb' + j]? =
      ((pairSites X ws (SpecL L) special c c').1[j]?).map (Option.map (· + vb)))
    (h5 : ∀ i w, srcs[i]? = some (some w) → vb ≤ w → w < vb + nVars c → vb' ≤ i ∧ i < vb' + nVars c') :
    SrcsAt X ws L special srcs f f' vb vb' ∧ SrcsAt X ws L special srcs g g' (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨a1, a2, a3⟩ := pairSites_ok f f' h1 hEf
  obtain ⟨b1, b2, b3⟩ := pairSites_ok g g' h2 hEg
  rw [hcat] at h4
  have hF : ∀ j, j < nVars f' → srcs[vb' + j]? =
      ((pairSites X ws (SpecL L) special f f').1[j]?).map (Option.map (· + vb)) := by
    intro j hj
    rw [h4 j (by omega)]
    simp only [catSites]
    rw [List.getElem?_append_left (by omega)]
  have hG : ∀ j, j < nVars g' → srcs[vb' + nVars f' + j]? =
      ((pairSites X ws (SpecL L) special g g').1[j]?).map (Option.map (· + (vb + nVars f))) := by
    intro j hj
    rw [show vb' + nVars f' + j = vb' + (nVars f' + j) by omega, h4 _ (by omega)]
    simp only [catSites, shiftSrc]
    rw [List.getElem?_append_right (by omega), a2, Nat.add_sub_cancel_left, List.getElem?_map, a1]
    cases (pairSites X ws (SpecL L) special g g').1[j]? with
    | none => rfl
    | some o =>
        cases o with
        | none => rfl
        | some i => simp only [Option.map_some, Option.some.injEq]; omega
  refine ⟨⟨h1, ⟨_, _, hEf⟩, hTf, hF, fun i w hi hw1 hw2 => ?_⟩,
    ⟨h2, ⟨_, _, hEg⟩, hTg, hG, fun i w hi hw1 hw2 => ?_⟩⟩
  · obtain ⟨i1, i2⟩ := h5 i w hi hw1 (by omega)
    refine ⟨i1, ?_⟩
    by_contra hlt
    have := hG (i - vb' - nVars f') (by omega)
    rw [show vb' + nVars f' + (i - vb' - nVars f') = i by omega, hi] at this
    cases hb : (pairSites X ws (SpecL L) special g g').1[i - vb' - nVars f']? with
    | none => rw [hb] at this; cases this
    | some o =>
        rw [hb] at this
        cases o with
        | none => cases this
        | some k =>
            simp only [Option.map_some, Option.some.injEq] at this
            omega
  · obtain ⟨i1, i2⟩ := h5 i w hi (by omega) (by omega)
    refine ⟨?_, by omega⟩
    by_contra hlt
    have := hF (i - vb') (by omega)
    rw [show vb' + (i - vb') = i by omega, hi] at this
    cases ha : (pairSites X ws (SpecL L) special f f').1[i - vb']? with
    | none => rw [ha] at this; cases this
    | some o =>
        rw [ha] at this
        cases o with
        | none => cases this
        | some k =>
            simp only [Option.map_some, Option.some.injEq] at this
            have := a3 _ (List.mem_of_getElem? ha) k rfl
            omega

/-- **A public variable of a common subterm is the source of its variable in the second filling and of no other
private variable**, along a context whose holes are sites without a private table outside `L`. -/
theorem srcsAt_ctx (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l) {srcs : List (Option ℕ)} :
    ∀ (K : SiteCtx S) (vb vb' o : ℕ), K.HolesOK Site → SrcsAt X ws L special srcs K.fillL K.fillR vb vb' →
      ∀ (x : ℕ × ℕ) (v : ℕ), K.OffAt o x.1 → (x, v) ∈ varLetters K.fillL vb o →
        srcs[K.varMap vb vb' o x.1 v]? = some (some v) ∧
          ∀ i, srcs[i]? = some (some v) → i = K.varMap vb vb' o x.1 v
  | .leaf c, vb, vb', o, _, hS, x, v, _, hv => by
      obtain ⟨-, ⟨E, ps, hE⟩, -, h4, h5⟩ := hS
      simp only [SiteCtx.fillL, SiteCtx.fillR] at h4 h5 hv hE
      rw [pairSites_eq] at h4
      dsimp only at h4
      obtain ⟨b1, b2⟩ := varLetters_bound c vb o x v hv
      have hsrc : srcs[vb' + (v - vb)]? = some (some v) := by
        rw [h4 _ (by omega), getElem?_reflSrc hE (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        omega
      refine ⟨?_, fun i hi => ?_⟩
      · show srcs[v - vb + vb']? = some (some v)
        rw [show v - vb + vb' = vb' + (v - vb) by omega]
        exact hsrc
      · show i = v - vb + vb'
        obtain ⟨i1, i2⟩ := h5 i v hi b1 b2
        have := h4 (i - vb') (by omega)
        rw [show vb' + (i - vb') = i by omega, hi] at this
        cases hr : (reflSrc X ws c)[i - vb']? with
        | none => rw [hr] at this; cases this
        | some r =>
            rw [hr] at this
            cases r with
            | none => cases this
            | some k =>
                obtain ⟨hk, -⟩ := mem_reflSrc hE hr
                simp only [Option.map_some, Option.some.injEq] at this
                omega
  | .hole _ _, _, _, _, _, _, _, _, hp, _ => hp.elim
  | .comp f g, vb, vb', o, hH, hS, x, v, hp, hv => by
      obtain ⟨hg, ⟨E, ps, hE⟩, hT, h4, h5⟩ := hS
      simp only [SiteCtx.fillL, SiteCtx.fillR] at hg hE hT h4 h5 hv
      obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
      have hnv := nVars_comp_sites f.fillL g.fillL
      have hnv' := nVars_comp_sites f.fillR g.fillR
      have harms : SrcsAt X ws L special srcs f.fillL f.fillR vb vb' ∧
          SrcsAt X ws L special srcs g.fillL g.fillR (vb + nVars f.fillL) (vb' + nVars f.fillR) := by
        by_cases he : CExpr.comp f.fillL g.fillL = .comp f.fillR g.fillR
        · obtain ⟨e1, e2⟩ := CExpr.comp.inj he
          have h4' := h4
          have h5' := h5
          rw [← e1, ← e2, pairSites_eq] at h4'
          rw [← e1, ← e2] at h5'
          have := srcsAt_refl_arms (special := special) (L := L) hnv hE hEf hEg hT.1 hT.2 h4' h5'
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
            | hole e₁ e₁' => exact hl (hSiteT e₁ e₁' l s t hH.1 hft)
            | comp _ _ => simp [SiteCtx.fillR] at hft
            | tensor _ _ => simp [SiteCtx.fillR] at hft
          obtain ⟨g1, g2⟩ := lenGood_comp_ne he hs hg
          exact srcsAt_cat_arms hnv hnv' (pairSites_comp_ne he hs) g1 g2 hEf hEg hT.1 hT.2 h4 h5
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.varMap, if_pos hr.2]
        simp only [varLetters, List.mem_append] at hv
        rcases hv with hv | hv
        · exact srcsAt_ctx hSiteT f vb vb' o hH.1 harms.1 x v hp hv
        · have := varLetters_bounds_gen _ _ _ x v hv; omega
      · have hr := hp.range
        simp only [SiteCtx.varMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        simp only [varLetters, List.mem_append] at hv
        rcases hv with hv | hv
        · have := varLetters_bounds_gen _ _ _ x v hv; omega
        · exact srcsAt_ctx hSiteT g _ _ _ hH.2 harms.2 x v hp hv
  | .tensor f g, vb, vb', o, hH, hS, x, v, hp, hv => by
      obtain ⟨hg, ⟨E, ps, hE⟩, hT, h4, h5⟩ := hS
      simp only [SiteCtx.fillL, SiteCtx.fillR] at hg hE hT h4 h5 hv
      obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
      have hnv := nVars_tensor_sites f.fillL g.fillL
      have hnv' := nVars_tensor_sites f.fillR g.fillR
      have harms : SrcsAt X ws L special srcs f.fillL f.fillR vb vb' ∧
          SrcsAt X ws L special srcs g.fillL g.fillR (vb + nVars f.fillL) (vb' + nVars f.fillR) := by
        by_cases he : CExpr.tensor f.fillL g.fillL = .tensor f.fillR g.fillR
        · obtain ⟨e1, e2⟩ := CExpr.tensor.inj he
          have h4' := h4
          have h5' := h5
          rw [← e1, ← e2, pairSites_eq] at h4'
          rw [← e1, ← e2] at h5'
          have := srcsAt_refl_arms (special := special) (L := L) hnv hE hEf hEg hT.1 hT.2 h4' h5'
          rw [← e1, ← e2]
          exact this
        · have hs : ¬ SpecL L (CExpr.tensor f.fillL g.fillL) (.tensor f.fillR g.fillR) := by
            rintro ⟨l, s, t, e, hb, -⟩
            cases hb
          obtain ⟨g1, g2⟩ := lenGood_tensor_ne he hs hg
          exact srcsAt_cat_arms hnv hnv' (pairSites_tensor_ne he hs) g1 g2 hEf hEg hT.1 hT.2 h4 h5
      rcases hp with hp | hp
      · have hr := hp.range
        simp only [SiteCtx.varMap, if_pos hr.2]
        simp only [varLetters, List.mem_append] at hv
        rcases hv with hv | hv
        · exact srcsAt_ctx hSiteT f vb vb' o hH.1 harms.1 x v hp hv
        · have := varLetters_bounds_gen _ _ _ x v hv; omega
      · have hr := hp.range
        simp only [SiteCtx.varMap, if_neg (show ¬ x.1 < o + leafCount f.fillL by omega)]
        simp only [varLetters, List.mem_append] at hv
        rcases hv with hv | hv
        · have := varLetters_bounds_gen _ _ _ x v hv; omega
        · exact srcsAt_ctx hSiteT g _ _ _ hH.2 harms.2 x v hp hv

/-- **The sources of the sites of the comparison at the root of a context**: every public variable of a common
subterm is the source of its variable in the second filling and of no other private variable, when the holes are
sites without a private table outside `L` and the fillings are a good pair whose public expression expands with its
tables in `L`. -/
theorem ctxSites_src (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l) (K : SiteCtx S)
    (hH : K.HolesOK Site) (hg : LenGood X ws (SpecL L) special K.fillL K.fillR) {E : Σ u v, OExpr S u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws K.fillL = some (E, ps)) (hT : K.fillL.TablesIn L)
    (x : ℕ × ℕ) (v : ℕ) (hx : K.OffAt 0 x.1) (hv : (x, v) ∈ varLetters K.fillL 0 0) :
    (pairSites X ws (SpecL L) special K.fillL K.fillR).1[K.varMap 0 0 0 x.1 v]? = some (some v) ∧
      ∀ i, (pairSites X ws (SpecL L) special K.fillL K.fillR).1[i]? = some (some v) → i = K.varMap 0 0 0 x.1 v := by
  obtain ⟨-, l2, l3⟩ := pairSites_ok K.fillL K.fillR hg hE
  refine srcsAt_ctx hSiteT K 0 0 0 hH ⟨hg, ⟨_, _, hE⟩, hT, fun j _ => ?_, fun i w hi _ _ => ?_⟩ x v hx hv
  · rw [Nat.zero_add]
    cases (pairSites X ws (SpecL L) special K.fillL K.fillR).1[j]? with
    | none => rfl
    | some o => cases o <;> rfl
  · refine ⟨Nat.zero_le _, ?_⟩
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega

/-- **The private variable of a public variable of a common subterm is its variable in the second filling**
(`privVarOf_ctx` at the sources of the sites of the comparison), along a context whose holes are sites without a
private table outside `L`, at a good pair whose public expression expands with its tables in `L`. -/
theorem privVarOf_ctxSites (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l) (K : SiteCtx S)
    (hH : K.HolesOK Site) (hg : LenGood X ws (SpecL L) special K.fillL K.fillR) {E : Σ u v, OExpr S u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws K.fillL = some (E, ps)) (hT : K.fillL.TablesIn L)
    (x : ℕ × ℕ) (v : ℕ) (hx : K.OffAt 0 x.1) (hv : (x, v) ∈ varLetters K.fillL 0 0) :
    Record.privVarOf (pairSites X ws (SpecL L) special K.fillL K.fillR).1 v = K.varMap 0 0 0 x.1 v := by
  obtain ⟨h1, h2⟩ := ctxSites_src hSiteT K hH hg hE hT x v hx hv
  exact privVarOf_ctx K 0 0 0 x.1 v h1 h2

end SymPlGH.Paper.Section14Record
