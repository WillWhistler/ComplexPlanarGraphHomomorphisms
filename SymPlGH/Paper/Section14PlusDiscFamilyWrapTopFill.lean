module

public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkModel

/-!
# The compressed top of a completed labelling

Only the occurrence variables prescribe nontrivial coupon labels. All other coupons
are completed by the identity. Thus the compressed top follows directly from the
prescription, without assuming that the root labelling has nonzero value.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n d : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H}
  {G : Type} [Group G] {readers : Fin n → ℕ}

/-- The coordinates of variables carry their tuple, and coupons outside those coordinates are unset. -/
def WrapTopData {A : Type} (ps : List ℕ) (cp : List (ℕ × A))
    (pres : ℕ → Option (Fin d)) (y : List (Fin d)) : Prop :=
  ps.map pres = y.map some ∧ ∀ t ∈ cp, t.1 ∉ ps → pres t.1 = none

theorem wrapTopData_split {A : Type} {pf pg : List ℕ} {cf cg : List (ℕ × A)} {a : ℕ}
    {pres : ℕ → Option (Fin d)} {y : List (Fin d)}
    (hp : ∀ i ∈ pf, i < a) (hc : ∀ t ∈ cf, t.1 < a)
    (h : WrapTopData (pf.map (· + 1) ++ pg.map (· + (1 + a)))
      (cf.map (fun t => (t.1 + 1, t.2)) ++ cg.map (fun t => (t.1 + (1 + a), t.2))) pres y) :
    WrapTopData pf cf (fun i => pres (i + 1)) (y.take pf.length) ∧
      WrapTopData pg cg (fun i => pres (i + (1 + a))) (y.drop pf.length) := by
  obtain ⟨hy, ho⟩ := h
  rw [List.map_append, List.map_map, List.map_map] at hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [List.map_take, ← hy, List.take_left' (by simp)]
    rfl
  · intro t ht hn
    apply ho (t.1 + 1, t.2) (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    intro hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp h₁
      exact hn ((Nat.add_right_cancel he : i = t.1) ▸ hi)
    · obtain ⟨i, _, he⟩ := List.mem_map.mp h₂
      have := hc t ht
      change i + (1 + a) = t.1 + 1 at he
      omega
  · rw [List.map_drop, ← hy, List.drop_left' (by simp)]
    rfl
  · intro t ht hn
    apply ho (t.1 + (1 + a), t.2) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    intro hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp h₁
      have := hp i hi
      change i + 1 = t.1 + (1 + a) at he
      omega
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp h₂
      exact hn ((Nat.add_right_cancel he : i = t.1) ▸ hi)

section Trivial

variable (σ) (code : G ↪ Fin d) (hpos : ∀ a, 0 < readers a) (act : H → G → G)
  (hone : ∀ l, act l 1 = 1)

include hone in
/-- A completed expression with no prescribed coupon carries the identity at its top. -/
theorem wrapTop_empty : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (pres : ℕ → Option (Fin d)),
    (∀ t ∈ Expr.couponLifts σ ρ e, pres t.1 = none) →
      Expr.top e (fillL σ code hpos act pres ρ e) = 1
  | ρ, _, _, .coupon k, pres, h => by
    have hp : pres 0 = none := h (0, k, ρ) List.mem_cons_self
    simp [fillL, Expr.top, hp]
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | ρ, _, _, .comp f g, pres, h => by
    have hf := wrapTop_empty ρ f (fun i => pres (i + 1)) (fun t ht =>
      h (t.1 + 1, t.2) (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    have hg := wrapTop_empty ρ g (fun i => pres (i + (1 + Expr.arity f))) (fun t ht =>
      h (t.1 + (1 + Expr.arity f), t.2) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    rw [Expr.top]
    simp only [fillL, hf, hg, hone, mul_one]
  | ρ, _, _, .tensor (v' := v') f g, pres, h => by
    have hf := wrapTop_empty (leftLift σ v' ρ) f (fun i => pres (i + 1)) (fun t ht =>
      h (t.1 + 1, t.2) (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    have hg := wrapTop_empty ρ g (fun i => pres (i + (1 + Expr.arity f))) (fun t ht =>
      h (t.1 + (1 + Expr.arity f), t.2) (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    rw [Expr.top]
    simp only [fillL, hf, hg, hone, mul_one]

theorem wrapTop_reads (w : List (Fin n)) (ρ : H) :
    Expr.couponLifts σ ρ (readsOn (S := S) w) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Expr.couponLifts σ ρ (Expr.tensor (Expr.read a) (readsOn (S := S) w)) = []
    simp only [Expr.couponLifts, ih, List.map_nil, List.nil_append]

end Trivial

section Fill

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (σ) (code : R.Perms ↪ Fin d) (hpos : ∀ a, 0 < readers a) (act : H → R.Perms → R.Perms)
  (inP outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram)
  (hone : ∀ l, act l 1 = 1)
  (hin : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inP c = wordPerm σ E.1)
  (hout : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm σ E.2.1)

include hone hin hout in
/-- The compressed and expanded top labels agree for a completed labelling. -/
theorem wrapTop_fill :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (pres : ℕ → Option (Fin d)) (y : List (Fin d)),
        WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres y →
          topCL code act inP outP c y ρ = Expr.top E.2.2 (fillL σ code hpos act pres ρ E.2.2)
  | .occ k, E, ps, hE, ρ, pres, y, hy => by
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    have h := hy.1
    cases y with
    | nil => simp at h
    | cons a y =>
      have hp : pres 0 = some a := (List.cons.inj h).1
      simp only [topCL, List.head?_cons, Option.bind_some, fillL, Expr.top, hp, Option.map_some,
        Option.getD_some, decMember]
  | .read a, _, _, hE, _, _, _, _ => by
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    rfl
  | .select ls, _, _, hE, ρ, pres, _, _ => by
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    exact (wrapTop_empty σ code hpos act hone ρ (readsOn (S := S) ls) pres
      (fun t ht => absurd ht (by rw [wrapTop_reads]; simp))).symm
  | .identity w, _, _, hE, _, _, _, _ => by
    simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
    obtain ⟨rfl, rfl⟩ := hE
    rfl
  | .cup w, _, _, hE, ρ, pres, _, hy => by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, _, rfl, rfl⟩ := hE
    exact (wrapTop_empty σ code hpos act hone ρ e pres (fun t ht => hy.2 t ht List.not_mem_nil)).symm
  | .cap w, _, _, hE, ρ, pres, _, hy => by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, _, rfl, rfl⟩ := hE
    exact (wrapTop_empty σ code hpos act hone ρ e pres (fun t ht => hy.2 t ht List.not_mem_nil)).symm
  | .table l s t, _, _, hE, ρ, pres, _, hy => by
    simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
    obtain ⟨e, _, rfl, rfl⟩ := hE
    exact (wrapTop_empty σ code hpos act hone ρ e pres (fun t ht => hy.2 t ht List.not_mem_nil)).symm
  | .comp f g, E, ps, hE, ρ, pres, y, hy => by
    simp only [CExpr.expandVars] at hE
    split at hE
    · rename_i u v₀ e pf v w e' pg hf hg
      split_ifs at hE with hv
      subst hv
      have hcs : SymPlGH.Record.Direct.castSource (rfl : v = v) e' = e' := rfl
      simp only [hcs, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
      obtain ⟨hyf, hyg⟩ := wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
        (fun t ht => (Expr.couponLifts_spec σ ρ e t ht).1) (cg := Expr.couponLifts σ ρ e') hy
      rw [topCL, nf, wrapTop_fill g hg ρ _ _ hyg, wrapTop_fill f hf ρ _ _ hyf, hout f hf, hout g hg]
      rfl
    · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, ρ, pres, y, hy => by
    simp only [CExpr.expandVars] at hE
    split at hE
    · rename_i u v e pf u' v' e' pg hf hg
      simp only [Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
      obtain ⟨hyf, hyg⟩ := wrapTopData_split (CExpr.expandVars_spec X ws f hf).2
        (fun t ht => (Expr.couponLifts_spec σ (leftLift σ v' ρ) e t ht).1) (cg := Expr.couponLifts σ ρ e') hy
      rw [topCL, nf, hout g hg, permLift_wordPerm, wrapTop_fill g hg ρ _ _ hyg,
        wrapTop_fill f hf (leftLift σ v' ρ) _ _ hyf, hin f hf, hout f hf]
      rfl
    · exact absurd hE (by simp)

end Fill


end SymPlGH.Paper.Section14Record
