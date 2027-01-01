module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopPath
public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads
public import SymPlGH.Paper.Section14PlusKeyTop

/-!
# Labels whose lists are all `1` (proof of Lemma 14.36, Rule 2)

Labels of an expression whose lists are all `1` (`LabOne`) are determined by the values at their readers
(`labOne_eq_of_readSlots`). A completion whose prescriptions at the coupons are empty has all lists `1`
(`fillL_labOne`), when the twists fix the unit. Along a compressed path the completion of the root restricts to a
completion of the expansion of the subexpression reached, with the data of its prescriptions carried along
(`fillTopData_path`); at a subexpression expanding without variables the restricted labels have all lists `1`
(`fill_labOne_of_noVars`).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record EvenProg
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Labels with all lists `1` -/

section LabOne

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ}

/-- **The lists of labels are all `1`.** -/
def LabOne : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → Prop
  | _, _, .coupon _, g => g = 1
  | _, _, .id _, g => g = 1
  | _, _, .read _, ℓ => ℓ.1 = 1
  | _, _, .comp f g, ℓ => ℓ.1 = 1 ∧ LabOne f ℓ.2.1 ∧ LabOne g ℓ.2.2
  | _, _, .tensor f g, ℓ => ℓ.1 = 1 ∧ LabOne f ℓ.2.1 ∧ LabOne g ℓ.2.2

theorem LabOne.top : ∀ {u v : List (Fin n)} {e : Expr S u v} {ℓ : Expr.Labels G readers e},
    LabOne e ℓ → Expr.top e ℓ = 1
  | _, _, .coupon _, _, h => h
  | _, _, .id _, _, h => h
  | _, _, .read _, _, h => h
  | _, _, .comp _ _, _, h => h.1
  | _, _, .tensor _ _, _, h => h.1

omit [One G] in
theorem labOne_valsAt_compL {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) {i : ℕ} (hi : i < Expr.arity f) :
    valsAt (Expr.comp f g) ℓ (i + 1) = valsAt f ℓ.2.1 i := by
  unfold valsAt
  change (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD i 0 = _
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hi)]

omit [One G] in
theorem labOne_valsAt_compR {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) (i : ℕ) :
    valsAt (Expr.comp f g) ℓ (i + (1 + Expr.arity f)) = valsAt g ℓ.2.2 i := by
  unfold valsAt
  rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega]
  change (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD (i + Expr.arity f) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

omit [One G] in
theorem labOne_valsAt_tensL {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) {i : ℕ} (hi : i < Expr.arity f) :
    valsAt (Expr.tensor f g) ℓ (i + 1) = valsAt f ℓ.2.1 i := by
  unfold valsAt
  change (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD i 0 = _
  rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hi)]

omit [One G] in
theorem labOne_valsAt_tensR {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) (i : ℕ) :
    valsAt (Expr.tensor f g) ℓ (i + (1 + Expr.arity f)) = valsAt g ℓ.2.2 i := by
  unfold valsAt
  rw [show i + (1 + Expr.arity f) = (i + Expr.arity f) + 1 by omega]
  change (labelVals f ℓ.2.1 ++ labelVals g ℓ.2.2).getD (i + Expr.arity f) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals, Nat.add_sub_cancel]

/-- **Labels with all lists `1` are determined by the values at their readers.** -/
theorem labOne_eq_of_readSlots : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ ℓ' : Expr.Labels G readers e),
    LabOne e ℓ → LabOne e ℓ' → (∀ i ∈ readSlots e, valsAt e ℓ i = valsAt e ℓ' i) → ℓ = ℓ'
  | _, _, .coupon _, ℓ, ℓ', h, h', _ => by
      change ℓ = 1 at h; change ℓ' = 1 at h'; rw [h, h']
  | _, _, .id _, ℓ, ℓ', h, h', _ => by
      change ℓ = 1 at h; change ℓ' = 1 at h'; rw [h, h']
  | _, _, .read _, ℓ, ℓ', h, h', hv => by
      obtain ⟨g, i⟩ := ℓ
      obtain ⟨g', i'⟩ := ℓ'
      change g = 1 at h; change g' = 1 at h'
      have := hv 1 (by simp [readSlots])
      simp only [valsAt, labelVals, List.getD_cons_succ, List.getD_cons_zero] at this
      rw [h, h', Fin.ext this]
  | _, _, .comp f g, ℓ, ℓ', h, h', hv => by
      obtain ⟨a, lf, lg⟩ := ℓ
      obtain ⟨a', lf', lg'⟩ := ℓ'
      obtain ⟨ha, hf, hg⟩ := h
      obtain ⟨ha', hf', hg'⟩ := h'
      have ef := labOne_eq_of_readSlots f lf lf' hf hf' fun i hi => by
        have := hv (i + 1) (by simp only [readSlots]; exact List.mem_append_left _ (List.mem_map_of_mem hi))
        have hlt : i < Expr.arity f := readSlots_lt f i hi
        rwa [labOne_valsAt_compL f g _ hlt, labOne_valsAt_compL f g _ hlt] at this
      have eg := labOne_eq_of_readSlots g lg lg' hg hg' fun i hi => by
        have := hv (i + (1 + Expr.arity f)) (by
          simp only [readSlots]
          exact List.mem_append_right _ (List.mem_map_of_mem (f := (· + (1 + Expr.arity f))) hi))
        rwa [labOne_valsAt_compR f g, labOne_valsAt_compR f g] at this
      change a = 1 at ha; change a' = 1 at ha'
      rw [ha, ha', ef, eg]
  | _, _, .tensor f g, ℓ, ℓ', h, h', hv => by
      obtain ⟨a, lf, lg⟩ := ℓ
      obtain ⟨a', lf', lg'⟩ := ℓ'
      obtain ⟨ha, hf, hg⟩ := h
      obtain ⟨ha', hf', hg'⟩ := h'
      have ef := labOne_eq_of_readSlots f lf lf' hf hf' fun i hi => by
        have := hv (i + 1) (by simp only [readSlots]; exact List.mem_append_left _ (List.mem_map_of_mem hi))
        have hlt : i < Expr.arity f := readSlots_lt f i hi
        rwa [labOne_valsAt_tensL f g _ hlt, labOne_valsAt_tensL f g _ hlt] at this
      have eg := labOne_eq_of_readSlots g lg lg' hg hg' fun i hi => by
        have := hv (i + (1 + Expr.arity f)) (by
          simp only [readSlots]
          exact List.mem_append_right _ (List.mem_map_of_mem (f := (· + (1 + Expr.arity f))) hi))
        rwa [labOne_valsAt_tensR f g, labOne_valsAt_tensR f g] at this
      change a = 1 at ha; change a' = 1 at ha'
      rw [ha, ha', ef, eg]

end LabOne

/-! ## Completions with empty prescriptions at the coupons -/

section Fill

variable {n d : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Group G]
  (code : G ↪ Fin d) {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → G → G)

/-- **A completion with empty prescriptions at its coupons has all lists `1`**, when the twists fix the unit. -/
theorem fillL_labOne (hone : ∀ l, act l 1 = 1) :
    ∀ (pres : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
      (∀ t ∈ Expr.couponLifts σ ρ e, pres t.1 = none) → LabOne e (fillL σ code hpos act pres ρ e)
  | pres, ρ, _, _, .coupon k, h => by
      have h0 := h (0, k, ρ) (by simp [Expr.couponLifts])
      change ((pres 0).map (decMember code)).getD 1 = 1
      rw [h0]; rfl
  | _, _, _, _, .id _, _ => rfl
  | _, _, _, _, .read _, _ => rfl
  | pres, ρ, _, _, .comp f g, h => by
      have hf := fillL_labOne hone (fun i => pres (i + 1)) ρ f fun t ht =>
        h (t.1 + 1, t.2) (by simp only [Expr.couponLifts]; exact List.mem_append_left _ (List.mem_map_of_mem ht))
      have hg := fillL_labOne hone (fun i => pres (i + (1 + Expr.arity f))) ρ g fun t ht =>
        h (t.1 + (1 + Expr.arity f), t.2) (by
          simp only [Expr.couponLifts]
          exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity f), t.2)) ht))
      refine ⟨?_, hf, hg⟩
      change Expr.top g _ * act _ (Expr.top f _) = 1
      rw [hf.top, hg.top, hone, one_mul]
  | pres, ρ, _, _, .tensor (v' := v') f g, h => by
      have hf := fillL_labOne hone (fun i => pres (i + 1)) (leftLift σ v' ρ) f fun t ht =>
        h (t.1 + 1, t.2) (by simp only [Expr.couponLifts]; exact List.mem_append_left _ (List.mem_map_of_mem ht))
      have hg := fillL_labOne hone (fun i => pres (i + (1 + Expr.arity f))) ρ g fun t ht =>
        h (t.1 + (1 + Expr.arity f), t.2) (by
          simp only [Expr.couponLifts]
          exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity f), t.2)) ht))
      refine ⟨?_, hf, hg⟩
      change Expr.top f _ * act _ (Expr.top g _) = 1
      rw [hf.top, hg.top, hone, one_mul]

end Fill

/-! ## The completion along a compressed path -/

section Path

variable {n d : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {L : ExactFieldPresentation} {R : RecordDatum L}
  (σ : Fin n → H) (code : R.Perms ↪ Fin d) (hpos : ∀ a, 0 < readers a) (act : H → R.Perms → R.Perms)
  (X : CompressedExpansion S) (ws : WordProgram)

/-- **The completion of the root restricts along a compressed path** to a completion of the expansion of the
subexpression reached, with the data of its prescriptions carried along. -/
theorem fillTopData_path {Z : Type} (z : Z) (y : List (Fin d)) :
    ∀ {p : List Step} {c g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ} {ρ : H}
      {lab : Z → Expr.Labels R.Perms readers E.2.2} (vb : ℕ) (pres : ℕ → Option (Fin d)),
      CExpr.expandVars X ws c = some (E, ps) → compressedSub c p = some g →
      lab z = fillL σ code hpos act pres ρ E.2.2 →
      WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres (yseg y vb c) →
      ∃ (E' : Σ u v, OExpr S u v) (ps' : List ℕ) (pres' : ℕ → Option (Fin d)) (l : H) (vb' : ℕ)
        (lab' : Z → Expr.Labels R.Perms readers E'.2.2),
        CExpr.expandVars X ws g = some (E', ps') ∧ subAt E.2.2 lab p = some ⟨_, _, E'.2.2, lab'⟩ ∧
        lab' z = fillL σ code hpos act pres' l E'.2.2 ∧
        WrapTopData ps' (Expr.couponLifts σ l E'.2.2) pres' (yseg y vb' g)
  | [], c, g, E, ps, ρ, lab, vb, pres, hE, hp, hlab, hy => by
      simp only [compressedSub, Option.some.injEq] at hp
      subst g
      exact ⟨E, ps, pres, ρ, vb, lab, hE, subAt_nil _ _, hlab, hy⟩
  | s :: p, c, g, E, ps, ρ, lab, vb, pres, hE, hp, hlab, hy => by
    cases c <;> cases s <;> simp only [compressedSub, reduceCtorEq] at hp
    · rename_i f k
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v₀ e pf v w e' pg hf hk
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hd := (wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
          (fun t ht => (Expr.couponLifts_spec σ ρ e t ht).1) (cg := Expr.couponLifts σ ρ e') hy).1
        rw [← nf, yseg_comp_left] at hd
        have hh := congrArg (fun m : Expr.Labels R.Perms readers (Expr.comp e e') => m.2.1) hlab
        exact fillTopData_path z y (lab := fun z => (lab z).2.1) _ _ hf hp hh hd
      · exact absurd hE (by simp)
    · rename_i f k
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v₀ e pf v w e' pg hf hk
        split_ifs at hE with hv
        subst hv
        have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hd := (wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
          (fun t ht => (Expr.couponLifts_spec σ ρ e t ht).1) (cg := Expr.couponLifts σ ρ e') hy).2
        rw [← nf, yseg_comp_right] at hd
        have hh := congrArg (fun m : Expr.Labels R.Perms readers (Expr.comp e e') => m.2.2) hlab
        exact fillTopData_path z y (lab := fun z => (lab z).2.2) _ _ hk hp hh hd
      · exact absurd hE (by simp)
    · rename_i f k
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hd := (wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
          (fun t ht => (Expr.couponLifts_spec σ (leftLift σ v' ρ) e t ht).1) (cg := Expr.couponLifts σ ρ e') hy).1
        rw [← nf, yseg_tensor_left] at hd
        have hh := congrArg (fun m : Expr.Labels R.Perms readers (Expr.tensor e e') => m.2.1) hlab
        exact fillTopData_path z y (lab := fun z => (lab z).2.1) _ _ hf hp hh hd
      · exact absurd hE (by simp)
    · rename_i f k
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hd := (wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
          (fun t ht => (Expr.couponLifts_spec σ (leftLift σ v' ρ) e t ht).1) (cg := Expr.couponLifts σ ρ e') hy).2
        rw [← nf, yseg_tensor_right] at hd
        have hh := congrArg (fun m : Expr.Labels R.Perms readers (Expr.tensor e e') => m.2.2) hlab
        exact fillTopData_path z y (lab := fun z => (lab z).2.2) _ _ hk hp hh hd
      · exact absurd hE (by simp)

/-- **At a subexpression expanding without variables the restricted completion has all lists `1`**, when the twists
fix the unit. -/
theorem fill_labOne_of_noVars (hone : ∀ l, act l 1 = 1) {Z : Type} (z : Z) (y : List (Fin d))
    {p : List Step} {c g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ} {ρ : H}
    {lab : Z → Expr.Labels R.Perms readers E.2.2} (vb : ℕ) (pres : ℕ → Option (Fin d))
    (hE : CExpr.expandVars X ws c = some (E, ps)) (hp : compressedSub c p = some g)
    (hlab : lab z = fillL σ code hpos act pres ρ E.2.2)
    (hy : WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres (yseg y vb c))
    (hg : ∀ E' ps', CExpr.expandVars X ws g = some (E', ps') → ps' = [])
    {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab₁ : Z → Expr.Labels R.Perms readers e'}
    (hsub : subAt E.2.2 lab p = some ⟨_, _, e', lab₁⟩) :
    LabOne e' (lab₁ z) := by
  obtain ⟨E', ps', pres', l, vb', lab', hE', hs, hl, hy'⟩ :=
    fillTopData_path σ code hpos act X ws z y vb pres hE hp hlab hy
  have h0 := hg _ _ hE'
  subst h0
  have hone' := fillL_labOne σ code hpos act hone pres' l E'.2.2 fun t ht => hy'.2 t ht List.not_mem_nil
  rw [← hl] at hone'
  obtain ⟨u₂, v₂, e₂⟩ := E'
  rw [hs] at hsub
  simp only [Option.some.injEq] at hsub
  cases hsub
  exact hone'

end Path

end SymPlGH.Paper.Section14Record
