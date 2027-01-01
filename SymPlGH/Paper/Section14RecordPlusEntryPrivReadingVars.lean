module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteStream
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeFixed
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPrivSites
public import SymPlGH.Paper.Section14RecordPlusEntryConversion
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoVarOf

/-!
# The variables of the private reading (Section 14.10; proof of Lemma 14.37)

The private tuple is the public tuple converted on the sites of the comparison (`fillTuple` at the sources `src` of
`siteFrom`): a kept private position carries the value of its public variable. Along two related expressions
(`Sited`), the sites split as the expressions do: at a composite or a tensor product of related arms which is not an
island core, into the sites of the arms, the second shifted past the public variables of the first (`catSites`); at an
equal subterm, every variable kept in place (`reflSrc`).

The lengths of the sites (`SitesOK`: one forced entry per public variable, one source per private variable, every
source a public variable) hold for a good pair (`LenGood`, implied by `PairGood`): `pairSites_ok`. The **variable
invariant** (`VarsInv`) records at a pair of related subterms read from the public variable `vb` and the private
variable `vb'` that every kept private position carries its public value there (`KeptAt`). It passes to the arms of
composites and tensor products along `Sited` (`varsInv_comp`, `varsInv_tensor`), gives the equal variable slices of
an equal subterm (`varsInv_refl`), and holds at the root of the converted tuple (`varsInv_fillTuple`). A public
variable kept by the sites has its value at its private copy (`getElem?_fillTuple_privVarOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (X : CompressedExpansion S) (ws : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

/-- **Sites of the right lengths** for a public expression `c` and a private one `c'`: one forced entry per public
variable, one source per private variable, every source a public variable. -/
def SitesOK (p : List (Option ℕ) × List (Option (Fin d))) (c c' : CExpr S) : Prop :=
  p.2.length = nVars c ∧ p.1.length = nVars c' ∧ ∀ o ∈ p.1, ∀ i ∈ o, i < nVars c

/-- **Special sites of the right lengths** wherever the public expression expands. -/
def SpecOK (c c' : CExpr S) : Prop :=
  ∀ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) → SitesOK (special c c') c c'

open Classical in
/-- **A pair with sites of the right lengths**, following the recursion of `pairSites`. -/
def LenGood (c c' : CExpr S) : Prop :=
  if c = c' then True
  else if isSpecial c c' then SpecOK X ws special c c'
  else match c, c' with
    | .comp f g, .comp f' g' => LenGood f f' ∧ LenGood g g'
    | .tensor f g, .tensor f' g' => LenGood f f' ∧ LenGood g g'
    | c, c' => SpecOK X ws special c c'

variable {X ws isSpecial special}

theorem lenGood_self (c : CExpr S) : LenGood X ws isSpecial special c c := by
  rw [LenGood.eq_def, if_pos rfl]; trivial

theorem nVars_comp_sites (f g : CExpr S) : nVars (CExpr.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem nVars_tensor_sites (f g : CExpr S) : nVars (CExpr.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem expandVars_comp_arms {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    (∃ Ef pf, CExpr.expandVars X ws f = some (Ef, pf)) ∧ ∃ Eg pg, CExpr.expandVars X ws g = some (Eg, pg) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf v' w e' pg hf hg
    exact ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩
  · cases h

theorem expandVars_tensor_arms {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    (∃ Ef pf, CExpr.expandVars X ws f = some (Ef, pf)) ∧ ∃ Eg pg, CExpr.expandVars X ws g = some (Eg, pg) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    exact ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩
  · cases h

theorem vars_eq_of_expandVars {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) : CExpr.vars X ws c = ps := by
  simp [CExpr.vars, h]

theorem length_vars_of_expandVars {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) : (CExpr.vars X ws c).length = nVars c := by
  rw [vars_eq_of_expandVars h]; exact (CExpr.length_varKinds X ws c h).symm

theorem sitesOK_refl {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) :
    SitesOK ((reflSrc X ws c, reflForced X ws c) : List (Option ℕ) × List (Option (Fin d))) c c := by
  have hl := length_vars_of_expandVars h
  refine ⟨by simp [reflForced, hl], by simp [reflSrc, hl], ?_⟩
  intro o ho i hi
  simp only [reflSrc, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  simp only [Option.mem_def, Option.some.injEq] at hi
  omega

theorem sitesOK_cat {a b : List (Option ℕ) × List (Option (Fin d))} {f g f' g' c c' : CExpr S}
    (ha : SitesOK a f f') (hb : SitesOK b g g') (hc : nVars c = nVars f + nVars g)
    (hc' : nVars c' = nVars f' + nVars g') : SitesOK (catSites a b) c c' := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨by simp [catSites, a1, b1, hc], by simp [catSites, shiftSrc, a2, b2, hc'], ?_⟩
  intro o ho i hi
  simp only [catSites, List.mem_append, shiftSrc, List.mem_map] at ho
  rcases ho with ho | ⟨o', ho', rfl⟩
  · have := a3 o ho i hi; omega
  · obtain ⟨i', hi', rfl⟩ := Option.mem_map.mp hi
    have := b3 o' ho' i' hi'
    rw [a1]; omega

/-- The sites of a pair which is neither equal nor special, nor two composites nor two tensor products, are its
special sites. -/
theorem pairSites_of_not {c c' : CExpr S} (he : c ≠ c') (hs : ¬ isSpecial c c')
    (hc : ∀ f g f' g', c = .comp f g → c' = .comp f' g' → False)
    (ht : ∀ f g f' g', c = .tensor f g → c' = .tensor f' g' → False) :
    pairSites X ws isSpecial special c c' = special c c' := by
  rw [pairSites.eq_def, if_neg he, if_neg hs]
  split
  · exact (hc _ _ _ _ rfl rfl).elim
  · exact (ht _ _ _ _ rfl rfl).elim
  · rfl

theorem lenGood_of_not {c c' : CExpr S} (he : c ≠ c') (hs : ¬ isSpecial c c')
    (hc : ∀ f g f' g', c = .comp f g → c' = .comp f' g' → False)
    (ht : ∀ f g f' g', c = .tensor f g → c' = .tensor f' g' → False)
    (h : LenGood X ws isSpecial special c c') : SpecOK X ws special c c' := by
  rw [LenGood.eq_def, if_neg he, if_neg hs] at h
  split at h
  · exact (hc _ _ _ _ rfl rfl).elim
  · exact (ht _ _ _ _ rfl rfl).elim
  · exact h

theorem pairSites_comp_ne {f g f' g' : CExpr S} (he : CExpr.comp f g ≠ .comp f' g')
    (hs : ¬ isSpecial (.comp f g) (.comp f' g')) :
    pairSites X ws isSpecial special (.comp f g) (.comp f' g') =
      catSites (pairSites X ws isSpecial special f f') (pairSites X ws isSpecial special g g') := by
  rw [pairSites.eq_def, if_neg he, if_neg hs]

theorem pairSites_tensor_ne {f g f' g' : CExpr S} (he : CExpr.tensor f g ≠ .tensor f' g')
    (hs : ¬ isSpecial (.tensor f g) (.tensor f' g')) :
    pairSites X ws isSpecial special (.tensor f g) (.tensor f' g') =
      catSites (pairSites X ws isSpecial special f f') (pairSites X ws isSpecial special g g') := by
  rw [pairSites.eq_def, if_neg he, if_neg hs]

theorem lenGood_comp_ne {f g f' g' : CExpr S} (he : CExpr.comp f g ≠ .comp f' g')
    (hs : ¬ isSpecial (.comp f g) (.comp f' g')) (h : LenGood X ws isSpecial special (.comp f g) (.comp f' g')) :
    LenGood X ws isSpecial special f f' ∧ LenGood X ws isSpecial special g g' := by
  rw [LenGood.eq_def, if_neg he, if_neg hs] at h
  exact h

theorem lenGood_tensor_ne {f g f' g' : CExpr S} (he : CExpr.tensor f g ≠ .tensor f' g')
    (hs : ¬ isSpecial (.tensor f g) (.tensor f' g'))
    (h : LenGood X ws isSpecial special (.tensor f g) (.tensor f' g')) :
    LenGood X ws isSpecial special f f' ∧ LenGood X ws isSpecial special g g' := by
  rw [LenGood.eq_def, if_neg he, if_neg hs] at h
  exact h

/-- The equal and the special pairs have sites of the right lengths. -/
theorem pairSites_ok_step {c c' : CExpr S} (hg : LenGood X ws isSpecial special c c') {E : Σ u v, OExpr S u v}
    {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hrec : c ≠ c' → ¬ isSpecial c c' → SitesOK (pairSites X ws isSpecial special c c') c c') :
    SitesOK (pairSites X ws isSpecial special c c') c c' := by
  by_cases he : c = c'
  · subst he; rw [pairSites_eq]; exact sitesOK_refl hE
  by_cases hs : isSpecial c c'
  · rw [pairSites.eq_def, if_neg he, if_pos hs]
    rw [LenGood.eq_def, if_neg he, if_pos hs] at hg
    exact hg E ps hE
  exact hrec he hs

/-- **A good pair has sites of the right lengths**, wherever the public expression expands. -/
theorem pairSites_ok : ∀ (c c' : CExpr S), LenGood X ws isSpecial special c c' →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      SitesOK (pairSites X ws isSpecial special c c') c c' := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro c' hg E ps hE
      refine pairSites_ok_step hg hE fun he hs => ?_
      obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
      cases c' with
      | comp f' g' =>
          obtain ⟨h1, h2⟩ := lenGood_comp_ne he hs hg
          rw [pairSites_comp_ne he hs]
          exact sitesOK_cat (ihf f' h1 hEf) (ihg g' h2 hEg) (nVars_comp_sites f g) (nVars_comp_sites f' g')
      | _ =>
          rw [pairSites_of_not he hs (by simp) (by simp)]
          exact lenGood_of_not he hs (by simp) (by simp) hg _ _ hE
  | tensor f g ihf ihg =>
      intro c' hg E ps hE
      refine pairSites_ok_step hg hE fun he hs => ?_
      obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
      cases c' with
      | tensor f' g' =>
          obtain ⟨h1, h2⟩ := lenGood_tensor_ne he hs hg
          rw [pairSites_tensor_ne he hs]
          exact sitesOK_cat (ihf f' h1 hEf) (ihg g' h2 hEg) (nVars_tensor_sites f g) (nVars_tensor_sites f' g')
      | _ =>
          rw [pairSites_of_not he hs (by simp) (by simp)]
          exact lenGood_of_not he hs (by simp) (by simp) hg _ _ hE
  | _ =>
      intro c' hg E ps hE
      refine pairSites_ok_step hg hE fun he hs => ?_
      rw [pairSites_of_not he hs (by simp) (by simp)]
      exact lenGood_of_not he hs (by simp) (by simp) hg _ _ hE

/-! ## Kept positions -/

/-- **Every kept private position carries its public value**, the private variables read from `vb'` and the public
ones from `vb`. -/
def KeptAt {α : Type} (src : List (Option ℕ)) (y y' : List α) (vb vb' : ℕ) : Prop :=
  ∀ j i, src[j]? = some (some i) → y'[vb' + j]? = y[vb + i]?

theorem keptAt_cat {α : Type} {a b : List (Option ℕ) × List (Option (Fin d))} {y y' : List α} {vb vb' : ℕ}
    (h : KeptAt (catSites a b).1 y y' vb vb') :
    KeptAt a.1 y y' vb vb' ∧ KeptAt b.1 y y' (vb + a.2.length) (vb' + a.1.length) := by
  refine ⟨fun j i hj => ?_, fun j i hj => ?_⟩
  · have hlt : j < a.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj
    apply h j i
    simp only [catSites]
    rw [List.getElem?_append_left hlt]
    exact hj
  · have h1 := h (a.1.length + j) (i + a.2.length) (by
      simp only [catSites, shiftSrc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, hj]
      rfl)
    rw [show vb' + a.1.length + j = vb' + (a.1.length + j) by omega,
      show vb + a.2.length + i = vb + (i + a.2.length) by omega]
    exact h1

theorem keptAt_reflSrc_slice {α : Type} {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) {y y' : List α} {vb vb' : ℕ}
    (h : KeptAt (reflSrc X ws c) y y' vb vb') :
    (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) := by
  have hl := length_vars_of_expandVars hE
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split_ifs with hj
  · symm
    apply h j j
    simp [reflSrc, hl, hj]
  · rfl

theorem keptAt_reflSrc_comp {α : Type} {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp f g) = some (E, ps)) {y y' : List α} {vb vb' : ℕ}
    (h : KeptAt (reflSrc X ws (.comp f g)) y y' vb vb') :
    KeptAt (reflSrc X ws f) y y' vb vb' ∧ KeptAt (reflSrc X ws g) y y' (vb + nVars f) (vb' + nVars f) := by
  obtain ⟨⟨Ef, pf, hEf⟩, -⟩ := expandVars_comp_arms hE
  have hr := refl_catSites (d := 0) (CExpr.vars X ws f).length (CExpr.vars X ws g).length
  rw [← length_vars_comp X ws hE] at hr
  have h' : KeptAt (catSites ((List.range (CExpr.vars X ws f).length).map some,
      (List.replicate (CExpr.vars X ws f).length none : List (Option (Fin 0))))
      ((List.range (CExpr.vars X ws g).length).map some, List.replicate (CExpr.vars X ws g).length none)).1
      y y' vb vb' := by
    rw [hr]; exact h
  obtain ⟨k1, k2⟩ := keptAt_cat h'
  simp only [List.length_replicate, List.length_map, List.length_range, length_vars_of_expandVars hEf] at k2
  exact ⟨k1, k2⟩

theorem keptAt_reflSrc_tensor {α : Type} {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) {y y' : List α} {vb vb' : ℕ}
    (h : KeptAt (reflSrc X ws (.tensor f g)) y y' vb vb') :
    KeptAt (reflSrc X ws f) y y' vb vb' ∧ KeptAt (reflSrc X ws g) y y' (vb + nVars f) (vb' + nVars f) := by
  obtain ⟨⟨Ef, pf, hEf⟩, -⟩ := expandVars_tensor_arms hE
  have hr := refl_catSites (d := 0) (CExpr.vars X ws f).length (CExpr.vars X ws g).length
  rw [← length_vars_tensor X ws hE] at hr
  have h' : KeptAt (catSites ((List.range (CExpr.vars X ws f).length).map some,
      (List.replicate (CExpr.vars X ws f).length none : List (Option (Fin 0))))
      ((List.range (CExpr.vars X ws g).length).map some, List.replicate (CExpr.vars X ws g).length none)).1
      y y' vb vb' := by
    rw [hr]; exact h
  obtain ⟨k1, k2⟩ := keptAt_cat h'
  simp only [List.length_replicate, List.length_map, List.length_range, length_vars_of_expandVars hEf] at k2
  exact ⟨k1, k2⟩

end Generic

/-! ## The variable invariant along related expressions -/

section Inv

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {L : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

/-- **The special pairs of the comparison**: a private composite whose first arm is a table outside `L` (an island
core). -/
def SpecL (L : ℕ → Prop) (_c c' : CExpr S) : Prop := ∃ l s t e, c' = .comp (.table l s t) e ∧ ¬ L l

theorem siteFrom_eq_pairSites (isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))) (c c' : CExpr S) :
    siteFrom X ws L isl c c' = pairSites X ws (SpecL L) (chainOrIsland isl) c c' := rfl

variable (X ws L special) in
/-- **The variable invariant** at a pair of related subterms, read from the public variable `vb` and the private
variable `vb'`: a good pair, the public subterm expanding with its tables in `L`, every kept private position carrying
its public value. -/
def VarsInv {α : Type} (y y' : List α) (c c' : CExpr S) (vb vb' : ℕ) : Prop :=
  LenGood X ws (SpecL L) special c c' ∧ (∃ E ps, CExpr.expandVars X ws c = some (E, ps)) ∧ c.TablesIn L ∧
    KeptAt (pairSites X ws (SpecL L) special c c').1 y y' vb vb'

variable {α : Type} {y y' : List α} {Site : CExpr S → CExpr S → Prop}

/-- **The variable invariant passes to the arms of related composites**, when no site has a private table outside
`L`. -/
theorem varsInv_comp (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → L l) {f g f' g' : CExpr S}
    (hf : Sited Site f f') {vb vb' : ℕ} (h : VarsInv X ws L special y y' (.comp f g) (.comp f' g') vb vb') :
    VarsInv X ws L special y y' f f' vb vb' ∧
      VarsInv X ws L special y y' g g' (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, hK⟩ := h
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
  by_cases he : CExpr.comp f g = .comp f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
    rw [pairSites_eq] at hK
    obtain ⟨k1, k2⟩ := keptAt_reflSrc_comp hE hK
    refine ⟨⟨lenGood_self f, ⟨_, _, hEf⟩, hT.1, ?_⟩, ⟨lenGood_self g, ⟨_, _, hEg⟩, hT.2, ?_⟩⟩
    · rw [pairSites_eq]; exact k1
    · rw [pairSites_eq]; exact k2
  have hs : ¬ SpecL L (CExpr.comp f g) (.comp f' g') := by
    rintro ⟨l, s, t, e, hb, hl⟩
    obtain ⟨rfl, rfl⟩ := CExpr.comp.inj hb
    cases hf with
    | refl => exact hl hT.1
    | site hS => exact hl (hSiteT _ _ l s t hS rfl)
  obtain ⟨h1, h2⟩ := lenGood_comp_ne he hs hg
  rw [pairSites_comp_ne he hs] at hK
  obtain ⟨k1, k2⟩ := keptAt_cat hK
  obtain ⟨l1, l2, -⟩ := pairSites_ok f f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨⟨h1, ⟨_, _, hEf⟩, hT.1, k1⟩, ⟨h2, ⟨_, _, hEg⟩, hT.2, k2⟩⟩

/-- **The variable invariant passes to the arms of related tensor products.** -/
theorem varsInv_tensor {f g f' g' : CExpr S} {vb vb' : ℕ}
    (h : VarsInv X ws L special y y' (.tensor f g) (.tensor f' g') vb vb') :
    VarsInv X ws L special y y' f f' vb vb' ∧
      VarsInv X ws L special y y' g g' (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, hK⟩ := h
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
  by_cases he : CExpr.tensor f g = .tensor f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj he
    rw [pairSites_eq] at hK
    obtain ⟨k1, k2⟩ := keptAt_reflSrc_tensor hE hK
    refine ⟨⟨lenGood_self f, ⟨_, _, hEf⟩, hT.1, ?_⟩, ⟨lenGood_self g, ⟨_, _, hEg⟩, hT.2, ?_⟩⟩
    · rw [pairSites_eq]; exact k1
    · rw [pairSites_eq]; exact k2
  have hs : ¬ SpecL L (CExpr.tensor f g) (.tensor f' g') := by
    rintro ⟨l, s, t, e, hb, -⟩
    cases hb
  obtain ⟨h1, h2⟩ := lenGood_tensor_ne he hs hg
  rw [pairSites_tensor_ne he hs] at hK
  obtain ⟨k1, k2⟩ := keptAt_cat hK
  obtain ⟨l1, l2, -⟩ := pairSites_ok f f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨⟨h1, ⟨_, _, hEf⟩, hT.1, k1⟩, ⟨h2, ⟨_, _, hEg⟩, hT.2, k2⟩⟩

/-- **At an equal subterm the variable invariant gives equal variable slices.** -/
theorem varsInv_refl {c : CExpr S} {vb vb' : ℕ} (h : VarsInv X ws L special y y' c c vb vb') :
    (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) := by
  obtain ⟨-, ⟨E, ps, hE⟩, -, hK⟩ := h
  rw [pairSites_eq] at hK
  exact keptAt_reflSrc_slice hE hK

end Inv

/-! ## The converted tuple -/

section Fill

variable {d : ℕ}

/-- **The converted tuple carries the public value at every kept position**, every source a public variable. -/
theorem keptAt_fillTuple (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d))
    (hsrc : ∀ o ∈ src, ∀ i ∈ o, i < y.length) : KeptAt src y (fillTuple dflt src y w) 0 0 := by
  intro j i hj
  have hlt : j < src.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  have hi : i < y.length := hsrc _ (List.mem_of_getElem? hj) i rfl
  simp only [Nat.zero_add, fillTuple, List.getElem?_mapIdx, hj, Option.map_some, if_pos hi]
  rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **A public variable kept by the sites has its value at its private copy** in the converted tuple. -/
theorem getElem?_fillTuple_privVarOf (dflt : Fin d) (src : List (Option ℕ)) (y w : List (Fin d)) {v : ℕ}
    (hv : some v ∈ src) (hy : v < y.length) :
    (fillTuple dflt src y w)[Record.privVarOf src v]? = y[v]? := by
  have h := privVarOf_spec hv
  have hlt : Record.privVarOf src v < src.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  simp only [fillTuple, List.getElem?_mapIdx, h, Option.map_some, if_pos hy]
  rw [List.getElem?_eq_getElem hy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {L : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

/-- **The variable invariant holds at the root of the converted tuple**: a good pair whose public expression expands
with its tables in `L`, read at a public tuple with one value per public variable. -/
theorem varsInv_fillTuple (dflt : Fin d) {c c' : CExpr S} (hg : LenGood X ws (SpecL L) special c c')
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (hT : c.TablesIn L)
    (y w : List (Fin d)) (hy : y.length = nVars c) :
    VarsInv X ws L special y (fillTuple dflt (pairSites X ws (SpecL L) special c c').1 y w) c c' 0 0 := by
  obtain ⟨-, -, hsrc⟩ := pairSites_ok c c' hg hE
  exact ⟨hg, ⟨_, _, hE⟩, hT, keptAt_fillTuple dflt _ y w fun o ho i hi => hy ▸ hsrc o ho i hi⟩

end Fill

/-! ## Good pairs have sites of the right lengths -/

section Good

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)
  (isSpecial : CExpr S → CExpr S → Prop)
  (special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))

theorem specOK_of_matchAt {c c' : CExpr S}
    (h : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (special c c').1 (special c c').2) :
    SpecOK X ws special c c' := by
  intro E ps hE
  obtain ⟨u, v, E⟩ := E
  obtain ⟨E', ps', hE', hl1, hl2, hsrc, -⟩ := h E ps hE
  have hn := CExpr.length_varKinds X ws c hE
  have hn' := CExpr.length_varKinds Xe ws' c' hE'
  refine ⟨by rw [hl2, ← hn], by rw [hl1, ← hn'], fun o ho i hi => ?_⟩
  have := hsrc o ho i hi
  rw [← hn] at this
  exact this

theorem lenGood_of_pairGood_other (c c' : CExpr S) (hc : ∀ f g, c ≠ .comp f g) (ht : ∀ f g, c ≠ .tensor f g)
    (h : PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c') :
    LenGood X ws isSpecial special c c' := by
  by_cases he : c = c'
  · subst he; exact lenGood_self _
  rw [LenGood.eq_def, if_neg he]
  rw [PairGood.eq_def, if_neg he] at h
  by_cases hs : isSpecial c c'
  · rw [if_pos hs] at h ⊢
    exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h
  rw [if_neg hs] at h ⊢
  split
  · exact (hc _ _ rfl).elim
  · exact (ht _ _ rfl).elim
  · split at h
    · exact (hc _ _ rfl).elim
    · exact (ht _ _ rfl).elim
    · exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h

/-- **A good pair has the lengths of its sites**: `PairGood` gives `LenGood`. -/
theorem lenGood_of_pairGood : ∀ (c c' : CExpr S),
    PairGood A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special c c' →
      LenGood X ws isSpecial special c c' := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro c' h
      by_cases he : CExpr.comp f g = c'
      · subst he; exact lenGood_self _
      by_cases hs : isSpecial (.comp f g) c'
      · rw [LenGood.eq_def, if_neg he, if_pos hs]
        rw [PairGood.eq_def, if_neg he, if_pos hs] at h
        exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h
      cases c' with
      | comp f' g' =>
          rw [PairGood.eq_def, if_neg he, if_neg hs] at h
          rw [LenGood.eq_def, if_neg he, if_neg hs]
          exact ⟨ihf f' h.1, ihg g' h.2⟩
      | _ =>
          rw [LenGood.eq_def, if_neg he, if_neg hs]
          rw [PairGood.eq_def, if_neg he, if_neg hs] at h
          exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h
  | tensor f g ihf ihg =>
      intro c' h
      by_cases he : CExpr.tensor f g = c'
      · subst he; exact lenGood_self _
      by_cases hs : isSpecial (.tensor f g) c'
      · rw [LenGood.eq_def, if_neg he, if_pos hs]
        rw [PairGood.eq_def, if_neg he, if_pos hs] at h
        exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h
      cases c' with
      | tensor f' g' =>
          rw [PairGood.eq_def, if_neg he, if_neg hs] at h
          rw [LenGood.eq_def, if_neg he, if_neg hs]
          exact ⟨ihf f' h.1, ihg g' h.2⟩
      | _ =>
          rw [LenGood.eq_def, if_neg he, if_neg hs]
          rw [PairGood.eq_def, if_neg he, if_neg hs] at h
          exact specOK_of_matchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' special h
  | _ =>
      intro c' h
      exact lenGood_of_pairGood_other A dim σ P mat Pi readers Θ code hr X Xe ws ws' isSpecial special _ c'
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) h

end Good

end SymPlGH.Paper.Section14Record
