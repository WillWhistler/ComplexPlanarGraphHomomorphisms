module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapTopFill
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt
public import SymPlGH.Paper.Section14PlusKeyInnerAt

/-! The compressed lift and tuple at the subexpression reached by a disc path. -/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record EvenProg
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n d : ℕ} {S : CouponSignature n} {H : Type} [Group H] {σ : Fin n → H}
  {readers : Fin n → ℕ} {L : ExactFieldPresentation} {R : RecordDatum L}
  (σ) (code : R.Perms ↪ Fin d) (hpos : ∀ a, 0 < readers a) (act : H → R.Perms → R.Perms)
  (inP outP : CExpr S → H) (X : CompressedExpansion S) (ws : WordProgram)
  (hone : ∀ l, act l 1 = 1)
  (hin : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    inP c = wordPerm σ E.1)
  (hout : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    outP c = wordPerm σ E.2.1)

include hone hin hout in
/-- Following a compressed path and reading the top agrees with restricting the expanded labelling. -/
theorem wrapTop_path {Z : Type} (z : Z) (y : List (Fin d))
    {g : CExpr S} {p : List Step} {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    {ρ : H} {lab : Z → Expr.Labels R.Perms readers E.2.2}
    (hE : CExpr.expandVars X ws c = some (E, ps)) (hp : compressedSub c p = some g)
    (vb : ℕ) (pres : ℕ → Option (Fin d))
    (hlab : lab z = fillL σ code hpos act pres ρ E.2.2)
    (hy : WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres (yseg y vb c)) :
    wireLift outP c p ρ = leftLift σ (pathWO E.2.2 p).1 ρ ∧
    topCL code act inP outP g (yseg y (wireBaseV c p vb) g) (wireLift outP c p ρ) =
      optTop (subAt E.2.2 lab p) z := by
  induction p generalizing c E ps ρ vb pres with
  | nil =>
    simp only [compressedSub, Option.some.injEq] at hp
    subst g
    obtain ⟨u, v, e⟩ := E
    have hw : pathWO e [] = ([], 0) := by cases e <;> rfl
    rw [hw, subAt_nil, leftLift_nil, wireLift, wireBaseV]
    refine ⟨rfl, ?_⟩
    change _ = Expr.top e (lab z)
    rw [hlab]
    exact wrapTop_fill σ code hpos act inP outP X ws hone hin hout c hE _ _ _ hy
  | cons s p ih =>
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
        simp only [wireLift, wireBaseV, pathWO, subAt]
        exact ih (lab := fun z => (lab z).2.1) hf hp _ _ hh hd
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
        simp only [wireLift, wireBaseV, pathWO, subAt]
        exact ih (lab := fun z => (lab z).2.2) hk hp _ _ hh hd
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
        simp only [wireLift, wireBaseV, pathWO, subAt, leftLift_append, hout k hk, permLift_wordPerm]
        exact ih (lab := fun z => (lab z).2.1) hf hp _ _ hh hd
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
        simp only [wireLift, wireBaseV, pathWO, subAt]
        exact ih (lab := fun z => (lab z).2.2) hk hp _ _ hh hd
      · exact absurd hE (by simp)

include hone hin hout in
/-- Following a compressed path and reading the top agrees with restricting the expanded labelling. -/
theorem wrapTop_discAt {Z : Type} {u' v' : List (Fin n)} {e' : Expr S u' v'}
    {lab' : Z → Expr.Labels R.Perms readers e'} (z : Z) (y : List (Fin d))
    {g : CExpr S} {l : H} {p : List Step} {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    {ρ : H} {lab : Z → Expr.Labels R.Perms readers E.2.2} {W : List (Fin n)} {o : ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) (hp : compressedSub c p = some g)
    (ha : DiscAt σ e' lab' ρ E.2.2 lab p W o l)
    (vb : ℕ) (pres : ℕ → Option (Fin d))
    (hlab : lab z = fillL σ code hpos act pres ρ E.2.2)
    (hy : WrapTopData ps (Expr.couponLifts σ ρ E.2.2) pres (yseg y vb c)) :
    wireLift outP c p ρ = l ∧ topCL code act inP outP g (yseg y (wireBaseV c p vb) g) l =
      Expr.top e' (lab' z) := by
  obtain ⟨hl, ht⟩ := wrapTop_path σ code hpos act inP outP X ws hone hin hout z y
    (ρ := ρ) (lab := lab) hE hp vb pres hlab hy
  rw [ha.pathWO_eq, ← ha.lift] at hl
  rw [hl, ha.subAt_eq] at ht
  exact ⟨hl, ht⟩


end SymPlGH.Paper.Section14Record
