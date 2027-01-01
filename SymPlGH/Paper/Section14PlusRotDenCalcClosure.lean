module

public import SymPlGH.Paper.Section14PlusRotDenCalcLaws

/-!
# Right-linear parts and parts commuting with the left action, on compressed expressions (Lemma 14.36, Lemma 14.43)

The expansion of a composite or of a tensor product is built from those of its arms (`expandVars_comp_split`,
`expandVars_tensor_split`), so right-linearity (`RLc`), the commutation with the left action (`LCc`), keeping the
permutation of the words (`UTc`) and being a unit (`UnitOn`) pass from the arms to the node, under the product law of the
passages (Lemma 13.19) for tensor products, and for the commutation with the left action when the second arm keeps the
permutation of its words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- The parts of an equality of expansions with their coordinates. -/
theorem expandPair_eq {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {p p' : List ℕ}
    (h : ((⟨u, v, e⟩ : Σ u v, Expr S u v), p) = (⟨u', v', e'⟩, p')) : u = u' ∧ v = v' ∧ HEq e e' ∧ p = p' := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl, rfl⟩

/-- **The expansion of a composite is built from those of its arms.** -/
theorem expandVars_comp_split {c₁ c₂ : CExpr S} {u w : List (Fin n)} {x : Expr S u w} {p : List ℕ}
    (h : CExpr.expandVars X ws (.comp c₁ c₂) = some (⟨u, w, x⟩, p)) :
    ∃ (v : List (Fin n)) (x₁ : Expr S u v) (x₂ : Expr S v w) (p₁ p₂ : List ℕ),
      CExpr.expandVars X ws c₁ = some (⟨u, v, x₁⟩, p₁) ∧ CExpr.expandVars X ws c₂ = some (⟨v, w, x₂⟩, p₂) ∧
        x = Expr.comp x₁ x₂ ∧ p = armCoords (Expr.arity x₁) p₁ p₂ := by
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u₁, v, x₁⟩, p₁⟩
  · rw [expandVars_comp_none_left e1] at h; cases h
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨v₂, w₂, x₂⟩, p₂⟩
  · rw [expandVars_comp_none_right e2] at h; cases h
  by_cases hv : v₂ = v
  · subst hv
    rw [expandVars_comp_eqSome e1 e2, Option.some.injEq] at h
    obtain ⟨rfl, rfl, hx, hp⟩ := expandPair_eq h
    exact ⟨_, x₁, x₂, p₁, p₂, rfl, rfl, (eq_of_heq hx).symm, hp.symm⟩
  · rw [expandVars_comp_ne e1 e2 hv] at h; cases h

/-- **The expansion of a tensor product is built from those of its arms.** -/
theorem expandVars_tensor_split {c₁ c₂ : CExpr S} {u v : List (Fin n)} {x : Expr S u v} {p : List ℕ}
    (h : CExpr.expandVars X ws (.tensor c₁ c₂) = some (⟨u, v, x⟩, p)) :
    ∃ (u₁ v₁ u₂ v₂ : List (Fin n)) (x₁ : Expr S u₁ v₁) (x₂ : Expr S u₂ v₂) (p₁ p₂ : List ℕ) (hu : u₁ ++ u₂ = u)
      (hv : v₁ ++ v₂ = v),
      CExpr.expandVars X ws c₁ = some (⟨u₁, v₁, x₁⟩, p₁) ∧ CExpr.expandVars X ws c₂ = some (⟨u₂, v₂, x₂⟩, p₂) ∧
        HEq x (Expr.tensor x₁ x₂) ∧ p = armCoords (Expr.arity x₁) p₁ p₂ := by
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u₁, v₁, x₁⟩, p₁⟩
  · rw [expandVars_tensor_none_left e1] at h; cases h
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨u₂, v₂, x₂⟩, p₂⟩
  · rw [expandVars_tensor_none_right e2] at h; cases h
  rw [expandVars_tensor_eqSome e1 e2, Option.some.injEq] at h
  obtain ⟨hu, hv, hx, hp⟩ := expandPair_eq h
  exact ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, hu, hv, rfl, rfl, hx.symm, hp.symm⟩

/-- The keys of an expansion with fitting keys, after the inversion of a composite. -/
theorem KOk.left_of_comp {c₁ c₂ : CExpr S} {k₁ : List PlusVarKey} (h : KOk X ws c₁ k₁) {u v : List (Fin n)}
    {x₁ : Expr S u v} {p₁ : List ℕ} (e : CExpr.expandVars X ws c₁ = some (⟨u, v, x₁⟩, p₁)) : k₁.length = p₁.length :=
  h _ _ e

/-! ## Closure -/

/-- **Right-linearity passes to composites.** -/
theorem RLc.comp {c₁ c₂ : CExpr S} {k₁ k₂ : List PlusVarKey} (h₁ : RLc Dt X ws c₁ k₁) (h₂ : RLc Dt X ws c₂ k₂)
    (hk : KOk X ws c₁ k₁) : RLc Dt X ws (.comp c₁ c₂) (k₁ ++ k₂) := by
  intro ρ α u w x p h
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, rfl, rfl⟩ := expandVars_comp_split h
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt e1
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt e2
  rw [keyCodesL_comp_nodeCodes Dt ρ x₁ x₂ α (hk _ _ e1) n₁ n₂ b₁]
  refine denRightLin_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ x₁ x₂ _ rfl
    ?_ ?_
  · rw [cArmL_nodeCodes x₁ rfl, keyCodesL_cut Dt ρ x₁ α k₁ b₁]
    exact h₁ ρ α _ _ _ _ e1
  · rw [cArmR_nodeCodes x₁ rfl]
    exact h₂ ρ α _ _ _ _ e2

/-- **The commutation with the left action passes to composites.** -/
theorem LCc.comp {c₁ c₂ : CExpr S} {k₁ k₂ : List PlusVarKey} (h₁ : LCc Dt X ws c₁ k₁) (h₂ : LCc Dt X ws c₂ k₂)
    (hk : KOk X ws c₁ k₁) : LCc Dt X ws (.comp c₁ c₂) (k₁ ++ k₂) := by
  intro ρ α u w x p h
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, rfl, rfl⟩ := expandVars_comp_split h
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt e1
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt e2
  rw [keyCodesL_comp_nodeCodes Dt ρ x₁ x₂ α (hk _ _ e1) n₁ n₂ b₁]
  refine denLeftComm_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ x₁ x₂ _ rfl
    ?_ ?_
  · rw [cArmL_nodeCodes x₁ rfl, keyCodesL_cut Dt ρ x₁ α k₁ b₁]
    exact h₁ ρ α _ _ _ _ e1
  · rw [cArmR_nodeCodes x₁ rfl]
    exact h₂ ρ α _ _ _ _ e2

/-- **Keeping the permutation passes to composites.** -/
theorem UTc.comp {c₁ c₂ : CExpr S} (h₁ : UTc Dt X ws c₁) (h₂ : UTc Dt X ws c₂) : UTc Dt X ws (.comp c₁ c₂) := by
  intro u w x p h
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, -, -⟩ := expandVars_comp_split h
  exact (h₁ _ _ _ _ e1).trans (h₂ _ _ _ _ e2)

/-- **Keeping the permutation passes to tensor products.** -/
theorem UTc.tensor {c₁ c₂ : CExpr S} (h₁ : UTc Dt X ws c₁) (h₂ : UTc Dt X ws c₂) : UTc Dt X ws (.tensor c₁ c₂) := by
  intro u v x p h
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, -, -⟩ := expandVars_tensor_split h
  rw [wordPerm_append, wordPerm_append, h₁ _ _ _ _ e1, h₂ _ _ _ _ e2]

/-- **Right-linearity passes to tensor products**, under the product law of the passages. -/
theorem RLc.tensor (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) {c₁ c₂ : CExpr S}
    {k₁ k₂ : List PlusVarKey} (h₁ : RLc Dt X ws c₁ k₁) (h₂ : RLc Dt X ws c₂ k₂) (hk : KOk X ws c₁ k₁) :
    RLc Dt X ws (.tensor c₁ c₂) (k₁ ++ k₂) := by
  intro ρ α u v x p h
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, hx, rfl⟩ := expandVars_tensor_split h
  cases hx
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt e1
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt e2
  rw [keyCodesL_tensor_nodeCodes Dt ρ x₁ x₂ α (hk _ _ e1) n₁ n₂ b₁]
  refine denRightLin_tensor Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete hP ρ x₁ x₂ _
    rfl ?_ ?_
  · rw [cArmL_nodeCodes x₁ rfl, keyCodesL_cut Dt _ x₁ α k₁ b₁]
    exact h₁ _ α _ _ _ _ e1
  · rw [cArmR_nodeCodes x₁ rfl]
    exact h₂ ρ α _ _ _ _ e2

/-- **The commutation with the left action passes to tensor products whose second arm keeps the permutation of its
words**, under the product law of the passages. -/
theorem LCc.tensor (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) {c₁ c₂ : CExpr S}
    {k₁ k₂ : List PlusVarKey} (h₁ : LCc Dt X ws c₁ k₁) (h₂ : LCc Dt X ws c₂ k₂) (hu : UTc Dt X ws c₂)
    (hk : KOk X ws c₁ k₁) : LCc Dt X ws (.tensor c₁ c₂) (k₁ ++ k₂) := by
  intro ρ α u v x p h
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, hx, rfl⟩ := expandVars_tensor_split h
  cases hx
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt e1
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt e2
  rw [keyCodesL_tensor_nodeCodes Dt ρ x₁ x₂ α (hk _ _ e1) n₁ n₂ b₁]
  refine denLeftComm_tensor Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete hP ρ x₁ x₂ _
    rfl (hu _ _ _ _ e2) ?_ ?_
  · rw [cArmL_nodeCodes x₁ rfl, keyCodesL_cut Dt _ x₁ α k₁ b₁]
    exact h₁ _ α _ _ _ _ e1
  · rw [cArmR_nodeCodes x₁ rfl]
    exact h₂ ρ α _ _ _ _ e2

/-! ## Units and parts with no keys -/

/-- **Units of tensor products.** -/
theorem UnitOn.tensor {c₁ c₂ : CExpr S} {w₁ w₂ : List (Fin n)} (h₁ : UnitOn Dt X ws c₁ w₁)
    (h₂ : UnitOn Dt X ws c₂ w₂) : UnitOn Dt X ws (.tensor c₁ c₂) (w₁ ++ w₂) := by
  obtain ⟨e₁, he₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂⟩ := h₂
  refine ⟨Expr.tensor e₁ e₂, expandVars_tensor_eqSome he₁ he₂, ?_⟩
  simp only [Expr.value, hv₁, hv₂, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- No keys fit a unit. -/
theorem UnitOn.kOk {c : CExpr S} {w : List (Fin n)} (h : UnitOn Dt X ws c w) : KOk X ws c [] := by
  obtain ⟨e, he, -⟩ := h
  intro E ps h'
  rw [he, Option.some.injEq, Prod.mk.injEq] at h'
  rw [← h'.2]
  rfl

/-- A unit keeps the permutation of its word. -/
theorem UnitOn.utc {c : CExpr S} {w : List (Fin n)} (h : UnitOn Dt X ws c w) : UTc Dt X ws c := by
  obtain ⟨e, he, -⟩ := h
  intro u v x p h'
  rw [he, Option.some.injEq] at h'
  obtain ⟨rfl, rfl, -, -⟩ := expandPair_eq h'
  rfl

/-- A unit commutes with the left action. -/
theorem UnitOn.lcc {c : CExpr S} {w : List (Fin n)} (h : UnitOn Dt X ws c w) : LCc Dt X ws c [] := by
  obtain ⟨e, he, hv⟩ := h
  intro ρ α u v x p h'
  rw [he, Option.some.injEq] at h'
  obtain ⟨rfl, rfl, hx, rfl⟩ := expandPair_eq h'
  cases hx
  rw [keyCodesL_nil, den_unit Dt hv]
  exact denLeftComm_one Dt.R Dt.laws

/-- **An expression with no keys is right-linear** (Lemma 13.25: completed coupons are right-linear). -/
theorem rLc_nil (c : CExpr S) : RLc Dt X ws c [] := by
  intro ρ α u v x p _
  rw [keyCodesL_nil]
  exact denRightLin_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ x

end SymPlGH.Paper.Section14Record
