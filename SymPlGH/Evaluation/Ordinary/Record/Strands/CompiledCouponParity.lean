module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledAbsorb

/-!
# The coupons of the compiled expression have roles of correct parity

See Section 17. The coupons of the
compiled expression of a list of groups are the root, the counit and the roles of the groups
(`couponsIn_compiledExpr`). When the roles of the groups have correct parity, every coupon of the
expression is the coupon of a role of correct parity: the coupons the record identity reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity)

namespace Ribbon

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)

/-- Casting an expression does not change its coupons. -/
theorem couponsIn_castExpr {okC : Fin T.signature.coupons → Prop} {u u' v v' : List (Fin T.letters)}
    (hu : u = u') (hv : v = v') (e : Expr T.signature u v) :
    CouponsIn okC (TypedRecord.castExpr hu hv e) ↔ CouponsIn okC e := by
  subst hu; subst hv; rfl

include hinj in
/-- A layer expression contains only coupons of roles of correct parity. -/
theorem couponsIn_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W)
    (hop : ∀ k, op = .role k → RoleParity k) :
    CouponsIn (fun c => RoleParity (roleOf c)) (layerExpr ρ l r op) := by
  unfold layerExpr
  refine (couponsIn_castExpr _ _ _).mpr ?_
  refine ⟨⟨trivial, ?_⟩, trivial⟩
  cases op with
  | read a => trivial
  | role k =>
    show CouponsIn _ (TypedRecord.castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k)))
    refine (couponsIn_castExpr _ _ _).mpr ?_
    show RoleParity (roleOf (ρ.coupon k))
    rw [hinj]
    exact hop k rfl

include hinj in
/-- The built expression contains only coupons of roles of correct parity. -/
theorem couponsIn_fold (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)), (∀ ℓ ∈ Ls, ∀ k, ℓ.op = .role k → RoleParity k) →
      ∀ (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
        (w' : List (CompiledLetter N)) (e' : Expr T.signature (w₀.map ρ.letter) (w'.map ρ.letter)),
      CouponsIn (fun c => RoleParity (roleOf c)) e → Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩ →
        CouponsIn (fun c => RoleParity (roleOf c)) e'
  | [], _, w, e, w', e', he, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    cases h
    exact he
  | ℓ :: Ls, hLs, w, e, w', e', he, h => by
    simp only [List.foldl_cons] at h
    by_cases hfit : ℓ.Fits w
    · simp only [buildStep, hfit, ↓reduceDIte] at h
      refine couponsIn_fold w₀ Ls (fun ℓ' hℓ' => hLs ℓ' (List.mem_cons_of_mem _ hℓ')) _ _ w' e' ?_ h
      refine ⟨he, ?_⟩
      refine (couponsIn_castExpr _ _ _).mpr ?_
      exact couponsIn_layerExpr ρ roleOf hinj _ _ _ (hLs ℓ List.mem_cons_self)
    · have hstep : buildStep ρ w₀ (some ⟨w, e⟩) ℓ = none := by simp [buildStep, hfit]
      simp [hstep, foldl_none] at h

/-- Every role layer of the compiled groups comes from a compiled role. -/
theorem role_of_mem_layers (groups : List (Group N W)) (ℓ : Layer N W)
    (hℓ : ℓ ∈ groups.flatMap (Group.layers ρ.words)) (k : CompiledRole N W) (hk : ℓ.op = .role k) :
    ∃ g ∈ groups, g.role = k := by
  obtain ⟨g, hg, hℓg⟩ := List.mem_flatMap.mp hℓ
  refine ⟨g, hg, ?_⟩
  cases g with
  | guarded pos k' =>
    simp only [Group.layers, List.mem_append, List.mem_map, List.mem_singleton] at hℓg
    rcases hℓg with (⟨p, -, rfl⟩ | rfl) | ⟨p, -, rfl⟩
    · cases hk
    · cases hk; rfl
    · cases hk
  | plain pos k' =>
    simp only [Group.layers, List.mem_singleton] at hℓg
    subst hℓg
    cases hk
    rfl

include hinj in
/-- **The coupons of the compiled expression have roles of correct parity** when the roles of its
groups do. -/
theorem couponsIn_compiledExpr (groups : List (Group N W)) (hpar : ∀ g ∈ groups, RoleParity g.role) :
    CouponsIn (fun c => RoleParity (roleOf c)) (compiledExpr ρ groups) := by
  refine ⟨?_, ?_⟩
  · show CouponsIn _ (TypedRecord.castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root)))
    refine (couponsIn_castExpr _ _ _).mpr ?_
    show RoleParity (roleOf (ρ.coupon .root))
    rw [hinj]
    trivial
  · unfold compiledRest
    split
    · rename_i e heq
      refine (couponsIn_castExpr _ _ _).mpr ?_
      refine couponsIn_fold ρ roleOf hinj [.even] _ (fun ℓ hℓ k hk => ?_) [.even] (Expr.id _) [] e trivial heq
      obtain ⟨g, hg, rfl⟩ := role_of_mem_layers ρ groups ℓ hℓ k hk
      exact hpar g hg
    · refine (couponsIn_castExpr _ _ _).mpr ?_
      show CouponsIn _ (TypedRecord.castExpr (ρ.input_eq .counit) (ρ.output_eq .counit) (Expr.coupon (ρ.coupon .counit)))
      refine (couponsIn_castExpr _ _ _).mpr ?_
      show RoleParity (roleOf (ρ.coupon .counit))
      rw [hinj]
      trivial

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
