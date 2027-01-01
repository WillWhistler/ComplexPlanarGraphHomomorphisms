module

public import SymPlGH.Paper.Section14PlusDetachedCodes
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The summed terms of the expansions of composites and tensor products, with keys (proof of Lemma 14.36)

Where a composite or a tensor product of compressed expressions expands, its expansion is the composite or the tensor
product of the expansions of its arms, the coordinates of its variables those of the arms shifted
(`cexpand_comp_inv`, `cexpand_tensor_inv`). With the keys of the first arm as many as its variables, the summed term at
the unit of the expansion with the codes read from a valuation is read arm by arm: a composite is the product of its
arms (`den_comp_keys`), and the codes of a tensor product are those of a node with two arms (`den_tensor_keys`), so that
the interchange laws apply.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The expansion of a composite**, arm by arm. -/
theorem cexpand_comp_inv {f g : CExpr S} {u w : List (Fin n)} {e : Expr S u w} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (⟨u, w, e⟩, ps)) :
    ∃ (v : List (Fin n)) (ef : Expr S u v) (eg : Expr S v w) (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg) ∧
      e = Expr.comp ef eg ∧ ps = armCoords (Expr.arity ef) pf pg := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u₀ v₀ e₀ pf v₁ w₁ e₁ pg hf hg
    split_ifs at h with hv
    subst hv
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, rfl⟩ := h
    obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
    obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
    exact ⟨_, _, _, pf, pg, hf, hg, (eq_of_heq hE).symm, rfl⟩
  · simp at h

/-- **The expansion of a tensor product**, arm by arm. -/
theorem cexpand_tensor_inv {f g : CExpr S} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (⟨u, v, e⟩, ps)) :
    ∃ (u₁ v₁ u₂ v₂ : List (Fin n)) (ef : Expr S u₁ v₁) (eg : Expr S u₂ v₂) (pf pg : List ℕ)
      (hu : u = u₁ ++ u₂) (hv : v = v₁ ++ v₂),
      CExpr.expandVars X ws f = some (⟨u₁, v₁, ef⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨u₂, v₂, eg⟩, pg) ∧
      HEq e (Expr.tensor ef eg) ∧ ps = armCoords (Expr.arity ef) pf pg := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u₁ v₁ e₁ pf u₂ v₂ e₂ pg hf hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hE, rfl⟩ := h
    obtain ⟨hu, hE⟩ := Sigma.mk.inj_iff.mp hE
    subst hu
    obtain ⟨hv, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
    subst hv
    exact ⟨u₁, v₁, u₂, v₂, e₁, e₂, pf, pg, rfl, rfl, hf, hg, hE.symm, rfl⟩
  · simp at h

/-- The coordinates of the variables of an expansion have no repetition. -/
theorem nodup_of_expand {c : CExpr S} {E : Σ u v, Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) : ps.Nodup :=
  (CExpr.expandVars_spec X ws c h).1.imp (fun h => Nat.ne_of_lt h)

/-- The coordinates of the variables of an expansion are below its arity. -/
theorem lt_of_expand {c : CExpr S} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) : ∀ p ∈ ps, p < Expr.arity e :=
  (CExpr.expandVars_spec X ws c h).2

/-- An expansion of an expression without variables has no coordinates of variables. -/
theorem ps_nil_of_expand {c : CExpr S} {E : Σ u v, Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) (h0 : plusVarCount c = 0) : ps = [] :=
  List.eq_nil_of_length_eq_zero ((plusVarCount_expandVars X ws c h).trans h0)

variable (Dt : PTData S d)

/-- **The summed term of the expansion of a composite with keys**: the product of those of its arms, the keys of the
first arm as many as its variables. -/
theorem den_comp_keys {f g : CExpr S} {u w : List (Fin n)} {e : Expr S u w} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (⟨u, w, e⟩, ps)) (kf kg : List PlusVarKey)
    (hk : plusVarCount f = kf.length) :
    ∃ (v : List (Fin n)) (ef : Expr S u v) (eg : Expr S v w) (pf pg : List ℕ),
      CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf) ∧ CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg) ∧
      e = Expr.comp ef eg ∧ ps = armCoords (Expr.arity ef) pf pg ∧
      ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
        Dt.den ρ e (Dt.keyCodesL ρ e α (kf ++ kg) ps) =
          Dt.den ρ eg (Dt.keyCodesL ρ eg α kg pg) * Dt.den ρ ef (Dt.keyCodesL ρ ef α kf pf) := by
  obtain ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := cexpand_comp_inv h
  refine ⟨v, ef, eg, pf, pg, hf, hg, rfl, rfl, fun ρ α => ?_⟩
  have hlen : kf.length = pf.length := by rw [← hk, plusVarCount_expandVars X ws f hf]
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ ef eg _
    (keyCodesL_comp_zero Dt ρ ef eg α _ pf pg),
    keyCodesL_comp_armL Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf),
    keyCodesL_comp_armR Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf)]

/-- **The codes of the expansion of a composite with keys** as the codes of a node with two arms. -/
theorem keys_comp_nodeCodes {f g : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg)) (kf kg : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.keyCodesL ρ (Expr.comp ef eg) α (kf ++ kg) (armCoords (Expr.arity ef) pf pg) =
      nodeCodes (Expr.arity ef) (Dt.keyCodesL ρ ef α kf pf) (Dt.keyCodesL ρ eg α kg pg) := by
  have hlen : kf.length = pf.length := by rw [← hk, plusVarCount_expandVars X ws f hf]
  exact keyCodesL_comp_nodeCodes Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf)

/-- **The codes of the expansion of a tensor product with keys** as the codes of a node with two arms, the first arm
read at the left lift past the output of the second. -/
theorem keys_tensor_nodeCodes {f g : CExpr S} {u₁ v₁ u₂ v₂ : List (Fin n)} {ef : Expr S u₁ v₁}
    {eg : Expr S u₂ v₂} {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u₁, v₁, ef⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨u₂, v₂, eg⟩, pg)) (kf kg : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.keyCodesL ρ (Expr.tensor ef eg) α (kf ++ kg) (armCoords (Expr.arity ef) pf pg) =
      nodeCodes (Expr.arity ef) (Dt.keyCodesL (@leftLift n Dt.H Dt.grp Dt.σ v₂ ρ) ef α kf pf)
        (Dt.keyCodesL ρ eg α kg pg) := by
  have hlen : kf.length = pf.length := by rw [← hk, plusVarCount_expandVars X ws f hf]
  exact keyCodesL_tensor_nodeCodes Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf)

/-- **The summed term of a composite of expansions with keys**, from the expansions of its arms. -/
theorem den_comp_of_expand {f g : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg)) (kf kg : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.den ρ (Expr.comp ef eg) (Dt.keyCodesL ρ (Expr.comp ef eg) α (kf ++ kg) (armCoords (Expr.arity ef) pf pg)) =
      Dt.den ρ eg (Dt.keyCodesL ρ eg α kg pg) * Dt.den ρ ef (Dt.keyCodesL ρ ef α kf pf) := by
  have hlen : kf.length = pf.length := by rw [← hk, plusVarCount_expandVars X ws f hf]
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ ef eg _
    (keyCodesL_comp_zero Dt ρ ef eg α _ pf pg),
    keyCodesL_comp_armL Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf),
    keyCodesL_comp_armR Dt ρ ef eg α hlen (nodup_of_expand hf) (nodup_of_expand hg) (lt_of_expand hf)]

end SymPlGH.Paper.Section14Record
