module

public import SymPlGH.Paper.Section14PlusLiftRoot
public import SymPlGH.Paper.Section14PlusRotOneCodes

/-!
# The lifts at the keyed local tensors of the two closed texts (proof of Lemma 14.36)

At the root the closed text of the expansion and the closed text of the disc of the root of the family with seams have
their keyed local tensors at corresponding lifts (`liftParts_below`). Read through the lifts of the expansions
(`expandVars_lift`, `expandVars_ctx`), at a keyed pair whose variable of the disc carries a coupon, either the two lifts
at the root lift agree, or both variables carry coupons with the property `Nt` (natural at every lift: the equality
tensor of two legs of a detached tree).

* `coordLift_of_ctxLiftRel`: the lifts at the root from the relation of two closed expressions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram} {H : Type} [Group H]
  {σ : Fin n → H} {Nt : Fin S.coupons → Prop}

theorem coordCoupon_of_natLeaf {c : CExpr S} {E : Expr S [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], E⟩, ps)) {m : ℕ} (hm : m < ps.length) (h : NatLeaf Nt c m) :
    ∃ k, Expr.coordCoupon E ps[m] = some k ∧ Nt k := by
  obtain ⟨k, hk, hn⟩ := h
  obtain ⟨hm', hc⟩ := coordCoupon_of_leaf X ws c hE m k hk
  exact ⟨k, hc, hn⟩

/-- **The variable leaf at a coordinate carrying a coupon is the local tensor of the coupon.** -/
theorem leaf_of_coordCoupon : ∀ (c : CExpr S) {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ},
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → ∀ (m : ℕ) (hm : m < ps.length) (k : Fin S.coupons),
      Expr.coordCoupon e ps[m] = some k → (plusVarLeaves c)[m]? = some (.occ k)
  | .occ k', u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp only [List.getElem_cons_zero, Expr.coordCoupon, Option.some.injEq] at hc
      subst hc
      rfl
  | .read a, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      simp [Expr.coordCoupon] at hc
  | .table l s t, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .identity w, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .cup w, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .cap w, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e', -, h1, rfl⟩ := h
      exact absurd hm (by simp)
  | .select ls, u, v, e, ps, h, m, hm, k, hc => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      rw [coordCoupon_readsOn] at hc
      cases hc
  | .comp f g, u, w, e, ps, h, m, hm, k, hc => by
      obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := cexpand_comp_inv h
      have hlf : (plusVarLeaves f).length = pf.length := by
        rw [← plusVarCount_eq_length, plusVarCount_expandVars X ws f hf]
      simp only [plusVarLeaves]
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        rw [getElem_armCoords_left hmf hm, coordCoupon_comp_left ef eg hlt] at hc
        rw [List.getElem?_append_left (by omega)]
        exact leaf_of_coordCoupon f hf m hmf k hc
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm, coordCoupon_comp_right ef eg] at hc
        rw [List.getElem?_append_right (by omega), hlf]
        exact leaf_of_coordCoupon g hg _ hm' k hc
  | .tensor f g, u, v, e, ps, h, m, hm, k, hc => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hf, hg, he, rfl⟩ := cexpand_tensor_inv h
      cases he
      have hlf : (plusVarLeaves f).length = pf.length := by
        rw [← plusVarCount_eq_length, plusVarCount_expandVars X ws f hf]
      simp only [plusVarLeaves]
      by_cases hmf : m < pf.length
      · have hlt := lt_of_expand hf pf[m] (List.getElem_mem hmf)
        rw [getElem_armCoords_left hmf hm, coordCoupon_tensor_left ef eg hlt] at hc
        rw [List.getElem?_append_left (by omega)]
        exact leaf_of_coordCoupon f hf m hmf k hc
      · push Not at hmf
        have hm' : m - pf.length < pg.length := by simp [armCoords] at hm; omega
        rw [getElem_armCoords_right hmf hm, coordCoupon_tensor_right ef eg] at hc
        rw [List.getElem?_append_right (by omega), hlf]
        exact leaf_of_coordCoupon g hg _ hm' k hc

/-- **The coupons and lifts at the root of two closed expressions related at `h = 1`**: at a pair of variables with
the same key, the variable of the second carrying the coupon `k`, the variable of the first carries `k` too, and the
lifts at the root lift agree or `k` has the property `Nt`. -/
theorem coupon_of_ctxLiftRel {x y : CExpr S} {kT kD : List PlusVarKey} {ET ED : Expr S [] []} {psT psD : List ℕ}
    (hx : CExpr.expandVars X ws x = some (⟨[], [], ET⟩, psT)) (hy : CExpr.expandVars X ws y = some (⟨[], [], ED⟩, psD))
    (R : CtxLiftRel X ws σ (fun _ => False) Nt 1 x kT y kD) (v : Fin psD.length) (v' : Fin psT.length)
    (key : PlusVarKey) (hkv : kD[v.val]? = some key) (hkv' : kT[v'.val]? = some key) (k : Fin S.coupons)
    (hc : Expr.coordCoupon ED (psD.get v) = some k) :
    Expr.coordCoupon ET (psT.get v') = some k ∧
      (coordLift σ 1 ED (psD.get v) = coordLift σ 1 ET (psT.get v') ∨ Nt k) := by
  have hly := plusVarCount_expandVars X ws y hy
  have hlx := plusVarCount_expandVars X ws x hx
  have ho := ((expandVars_ctx X ws σ y hy).2 v.val v.isLt (by rw [List.get_eq_getElem] at hc; rw [hc]; rfl)).1
  have hleaf := leaf_of_coordCoupon y hy v.val v.isLt k hc
  obtain ⟨hl, hr⟩ := R v.val v'.val key (by rw [← hly]; exact v.isLt) (by rw [← hlx]; exact v'.isLt) hkv hkv' id ho
  rw [hleaf] at hl
  obtain ⟨hmT, hcT⟩ := coordCoupon_of_leaf X ws x hx v'.val k hl.symm
  refine ⟨hcT, ?_⟩
  rcases hr with e | hn
  · left
    have hD := expandVars_lift X ws σ y hy v.val v.isLt 1
    have hT := expandVars_lift X ws σ x hx v'.val v'.isLt 1
    simp only [List.get_eq_getElem]
    rw [hD, hT, leftLift, leftLift, e, one_mul]
  · right
    obtain ⟨k', hk', hn'⟩ := hn.1
    rw [hleaf] at hk'
    cases hk'
    exact hn'

end Generic

end SymPlGH.Paper.Section14Record
