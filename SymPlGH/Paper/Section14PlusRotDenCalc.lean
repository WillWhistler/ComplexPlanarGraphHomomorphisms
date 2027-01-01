module

public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws
public import SymPlGH.Paper.Section14PlusDenBimodule

/-!
# Compressed expressions with keys agreeing at the unit (proof of Lemma 14.36, with Lemma 14.43)

Two compressed expressions with lists of keys **agree at the unit** (`DEq`) when their summed terms at the unit with
their words (`PTData.denC`) agree at every lift and every valuation of the keys. The keys of an expression fit it
(`KOk`) when there is one per variable of its expansion. Agreement is an equivalence and a congruence for composites
and tensor products of expressions whose first arms have fitting keys (`deq_comp`, `deq_tensor`): the codes of a
valuation at a node split along its arms (`keyCodesL_comp_nodeCodes`, `keyCodesL_tensor_nodeCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- **The keys fit an expression**: one key per variable of its expansion. -/
def KOk (c : CExpr S) (k : List PlusVarKey) : Prop :=
  ∀ E ps, CExpr.expandVars X ws c = some (E, ps) → k.length = ps.length

/-- **Two expressions with keys agree at the unit**: at every lift and valuation. -/
def DEq (c : CExpr S) (k : List PlusVarKey) (c' : CExpr S) (k' : List PlusVarKey) : Prop :=
  ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)), Dt.denC X ws ρ c α k = Dt.denC X ws ρ c' α k'

variable {Dt X ws}

theorem DEq.refl (c : CExpr S) (k : List PlusVarKey) : DEq Dt X ws c k c k := fun _ _ => rfl

theorem DEq.symm {c c' : CExpr S} {k k' : List PlusVarKey} (h : DEq Dt X ws c k c' k') : DEq Dt X ws c' k' c k :=
  fun ρ α => (h ρ α).symm

theorem DEq.trans {c c' c'' : CExpr S} {k k' k'' : List PlusVarKey} (h : DEq Dt X ws c k c' k')
    (h' : DEq Dt X ws c' k' c'' k'') : DEq Dt X ws c k c'' k'' :=
  fun ρ α => (h ρ α).trans (h' ρ α)

variable (Dt) in
/-- The codes of an expansion vanish from the arity on. -/
theorem keyCodesL_cut (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (α : PlusVarKey → Option (Fin d))
    (k : List PlusVarKey) {ps : List ℕ} (hb : ∀ p ∈ ps, p < Expr.arity e) :
    cutCodes (Expr.arity e) (Dt.keyCodesL ρ e α k ps) = Dt.keyCodesL ρ e α k ps := by
  apply cutCodes_of_ge
  intro j hj
  rw [keyCodesL_eq, coordKey_of_ge hb hj]
  rfl

variable (Dt) in
/-- A retyped source does not change the codes. -/
theorem keyCodesL_castSource (ρ : Dt.H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (α : PlusVarKey → Option (Fin d)) (k : List PlusVarKey) (ps : List ℕ) :
    Dt.keyCodesL ρ (castSource h e) α k ps = Dt.keyCodesL ρ e α k ps := by
  subst h
  rfl

/-- The coordinates of an expansion have no repetition and lie below its arity. -/
theorem expandVars_nodup_lt {c : CExpr S} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) : ps.Nodup ∧ ∀ p ∈ ps, p < Expr.arity e := by
  obtain ⟨hp, hb⟩ := CExpr.expandVars_spec X ws c h
  exact ⟨hp.imp ne_of_lt, hb⟩

/-- The summed term at the unit with its words of an expression that expands. -/
theorem denC_some {ρ : Dt.H} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {k : List PlusVarKey}
    {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) :
    Dt.denC X ws ρ c α k = some (Dt.denS ρ e (Dt.keyCodesL ρ e α k ps)) :=
  denC_of_expand Dt X ws h

/-- An expression that does not expand has no summed term. -/
theorem denC_of_expand_none {ρ : Dt.H} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {k : List PlusVarKey}
    (h : CExpr.expandVars X ws c = none) : Dt.denC X ws ρ c α k = none := by
  unfold PTData.denC
  rw [h]

/-- Agreeing expressions expand together. -/
theorem DEq.none_iff {c c' : CExpr S} {k k' : List PlusVarKey} (h : DEq Dt X ws c k c' k') (ρ : Dt.H)
    (α : PlusVarKey → Option (Fin d)) :
    CExpr.expandVars X ws c = none ↔ CExpr.expandVars X ws c' = none := by
  have e := h ρ α
  constructor
  · intro hc
    rw [denC_of_expand_none hc] at e
    rcases hc' : CExpr.expandVars X ws c' with _ | ⟨⟨u, v, x⟩, ps⟩
    · rfl
    · rw [denC_some hc'] at e
      exact absurd e (by simp)
  · intro hc'
    rw [denC_of_expand_none hc'] at e
    rcases hc : CExpr.expandVars X ws c with _ | ⟨⟨u, v, x⟩, ps⟩
    · rfl
    · rw [denC_some hc] at e
      exact absurd e (by simp)

/-- The parts of agreeing expressions that expand. -/
theorem DEq.parts {c c' : CExpr S} {k k' : List PlusVarKey} (h : DEq Dt X ws c k c' k') {u v u' v' : List (Fin n)}
    {e : Expr S u v} {e' : Expr S u' v'} {ps ps' : List ℕ} (hc : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps))
    (hc' : CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, ps')) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.denS ρ e (Dt.keyCodesL ρ e α k ps) = Dt.denS ρ e' (Dt.keyCodesL ρ e' α k' ps') := by
  have e₀ := h ρ α
  rw [denC_some hc, denC_some hc', Option.some.injEq] at e₀
  exact e₀

/-- The words of agreeing expressions that expand. -/
theorem DEq.words {c c' : CExpr S} {k k' : List PlusVarKey} (h : DEq Dt X ws c k c' k') {u v u' v' : List (Fin n)}
    {e : Expr S u v} {e' : Expr S u' v'} {ps ps' : List ℕ} (hc : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps))
    (hc' : CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, ps')) (ρ : Dt.H) : u = u' ∧ v = v' := by
  have e₀ := DEq.parts h hc hc' ρ (fun _ => none)
  obtain ⟨hu, hv, -⟩ := denMat_eq Dt e₀
  exact ⟨hu, hv⟩

/-! ## The expansion of a composite and of a tensor product -/

theorem expandVars_comp_eqSome {c₁ c₂ : CExpr S} {u v w : List (Fin n)} {e₁ : Expr S u v} {e₂ : Expr S v w}
    {p₁ p₂ : List ℕ} (h₁ : CExpr.expandVars X ws c₁ = some (⟨u, v, e₁⟩, p₁))
    (h₂ : CExpr.expandVars X ws c₂ = some (⟨v, w, e₂⟩, p₂)) :
    CExpr.expandVars X ws (.comp c₁ c₂) = some (⟨u, w, Expr.comp e₁ e₂⟩, armCoords (Expr.arity e₁) p₁ p₂) := by
  simp only [CExpr.expandVars, h₁, h₂, ]
  rfl

theorem expandVars_comp_ne {c₁ c₂ : CExpr S} {u v v₂ w : List (Fin n)} {e₁ : Expr S u v} {e₂ : Expr S v₂ w}
    {p₁ p₂ : List ℕ} (h₁ : CExpr.expandVars X ws c₁ = some (⟨u, v, e₁⟩, p₁))
    (h₂ : CExpr.expandVars X ws c₂ = some (⟨v₂, w, e₂⟩, p₂)) (hne : v₂ ≠ v) :
    CExpr.expandVars X ws (.comp c₁ c₂) = none := by
  simp only [CExpr.expandVars, h₁, h₂, hne, dite_false]

theorem expandVars_comp_none_left {c₁ c₂ : CExpr S} (h₁ : CExpr.expandVars X ws c₁ = none) :
    CExpr.expandVars X ws (.comp c₁ c₂) = none := by
  simp only [CExpr.expandVars, h₁]

theorem expandVars_comp_none_right {c₁ c₂ : CExpr S} (h₂ : CExpr.expandVars X ws c₂ = none) :
    CExpr.expandVars X ws (.comp c₁ c₂) = none := by
  rcases h₁ : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, e⟩, p⟩ <;> simp only [CExpr.expandVars, h₁, h₂]

theorem expandVars_tensor_eqSome {c₁ c₂ : CExpr S} {u v u' v' : List (Fin n)} {e₁ : Expr S u v} {e₂ : Expr S u' v'}
    {p₁ p₂ : List ℕ} (h₁ : CExpr.expandVars X ws c₁ = some (⟨u, v, e₁⟩, p₁))
    (h₂ : CExpr.expandVars X ws c₂ = some (⟨u', v', e₂⟩, p₂)) :
    CExpr.expandVars X ws (.tensor c₁ c₂) =
      some (⟨u ++ u', v ++ v', Expr.tensor e₁ e₂⟩, armCoords (Expr.arity e₁) p₁ p₂) := by
  simp only [CExpr.expandVars, h₁, h₂]
  rfl

theorem expandVars_tensor_none_left {c₁ c₂ : CExpr S} (h₁ : CExpr.expandVars X ws c₁ = none) :
    CExpr.expandVars X ws (.tensor c₁ c₂) = none := by
  simp only [CExpr.expandVars, h₁]

theorem expandVars_tensor_none_right {c₁ c₂ : CExpr S} (h₂ : CExpr.expandVars X ws c₂ = none) :
    CExpr.expandVars X ws (.tensor c₁ c₂) = none := by
  rcases h₁ : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, e⟩, p⟩ <;> simp only [CExpr.expandVars, h₁, h₂]

variable (Dt) in
/-- **The summed term of a composite with its words**, from those of its arms. -/
theorem denC_comp_eq {c₁ c₂ : CExpr S} {u v w : List (Fin n)} {e₁ : Expr S u v} {e₂ : Expr S v w}
    {p₁ p₂ : List ℕ} (h₁ : CExpr.expandVars X ws c₁ = some (⟨u, v, e₁⟩, p₁))
    (h₂ : CExpr.expandVars X ws c₂ = some (⟨v, w, e₂⟩, p₂)) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d))
    {k₁ k₂ : List PlusVarKey} (hk : k₁.length = p₁.length) :
    Dt.denC X ws ρ (.comp c₁ c₂) α (k₁ ++ k₂) =
      some (Dt.denS ρ (Expr.comp e₁ e₂) (nodeCodes (Expr.arity e₁) (Dt.keyCodesL ρ e₁ α k₁ p₁)
        (Dt.keyCodesL ρ e₂ α k₂ p₂))) := by
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt h₁
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt h₂
  rw [denC_some (expandVars_comp_eqSome h₁ h₂), keyCodesL_comp_nodeCodes Dt ρ e₁ e₂ α hk n₁ n₂ b₁]

variable (Dt) in
/-- **The summed term of a tensor product with its words**, from those of its arms, the first at the left lift. -/
theorem denC_tensor_eq {c₁ c₂ : CExpr S} {u v u' v' : List (Fin n)} {e₁ : Expr S u v} {e₂ : Expr S u' v'}
    {p₁ p₂ : List ℕ} (h₁ : CExpr.expandVars X ws c₁ = some (⟨u, v, e₁⟩, p₁))
    (h₂ : CExpr.expandVars X ws c₂ = some (⟨u', v', e₂⟩, p₂)) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d))
    {k₁ k₂ : List PlusVarKey} (hk : k₁.length = p₁.length) :
    Dt.denC X ws ρ (.tensor c₁ c₂) α (k₁ ++ k₂) =
      some (Dt.denS ρ (Expr.tensor e₁ e₂) (nodeCodes (Expr.arity e₁)
        (Dt.keyCodesL (leftLift Dt.σ v' ρ) e₁ α k₁ p₁) (Dt.keyCodesL ρ e₂ α k₂ p₂))) := by
  obtain ⟨n₁, b₁⟩ := expandVars_nodup_lt h₁
  obtain ⟨n₂, -⟩ := expandVars_nodup_lt h₂
  rw [denC_some (expandVars_tensor_eqSome h₁ h₂), keyCodesL_tensor_nodeCodes Dt ρ e₁ e₂ α hk n₁ n₂ b₁]

/-! ## Congruence -/

/-- **Agreement is a congruence for composites** whose first arms have fitting keys. -/
theorem deq_comp {c₁ c₂ c₁' c₂' : CExpr S} {k₁ k₂ k₁' k₂' : List PlusVarKey} (h₁ : DEq Dt X ws c₁ k₁ c₁' k₁')
    (h₂ : DEq Dt X ws c₂ k₂ c₂' k₂') (hk : KOk X ws c₁ k₁) (hk' : KOk X ws c₁' k₁') :
    DEq Dt X ws (.comp c₁ c₂) (k₁ ++ k₂) (.comp c₁' c₂') (k₁' ++ k₂') := by
  intro ρ α
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x₁⟩, p₁⟩
  · rw [denC_of_expand_none (expandVars_comp_none_left e1),
      denC_of_expand_none (expandVars_comp_none_left ((h₁.none_iff ρ α).mp e1))]
  rcases e1' : CExpr.expandVars X ws c₁' with _ | ⟨⟨u', v', x₁'⟩, p₁'⟩
  · exact absurd ((h₁.none_iff ρ α).mpr e1') (by rw [e1]; simp)
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨v₂, w, x₂⟩, p₂⟩
  · rw [denC_of_expand_none (expandVars_comp_none_right e2),
      denC_of_expand_none (expandVars_comp_none_right ((h₂.none_iff ρ α).mp e2))]
  rcases e2' : CExpr.expandVars X ws c₂' with _ | ⟨⟨v₂', w', x₂'⟩, p₂'⟩
  · exact absurd ((h₂.none_iff ρ α).mpr e2') (by rw [e2]; simp)
  obtain ⟨rfl, rfl⟩ := h₁.words e1 e1' ρ
  obtain ⟨rfl, rfl⟩ := h₂.words e2 e2' ρ
  by_cases hv : v₂ = v
  · subst hv
    rw [denC_comp_eq Dt e1 e2 ρ α (hk _ _ e1), denC_comp_eq Dt e1' e2' ρ α (hk' _ _ e1'), Option.some.injEq]
    have hf := h₁.parts e1 e1' ρ α
    rw [← keyCodesL_cut Dt ρ x₁ α k₁ (expandVars_nodup_lt e1).2,
      ← keyCodesL_cut Dt ρ x₁' α k₁' (expandVars_nodup_lt e1').2] at hf
    rw [← nodeCodes_cutCodes, ← nodeCodes_cutCodes (Expr.arity x₁')]
    exact denS_comp_congr Dt ρ x₁ x₂ x₁' x₂' _ _ _ _ (by rw [cutCodes_cutCodes, cutCodes_cutCodes]; exact hf)
      (h₂.parts e2 e2' ρ α)
  · rw [denC_of_expand_none (expandVars_comp_ne e1 e2 hv), denC_of_expand_none (expandVars_comp_ne e1' e2' hv)]

/-- **Agreement is a congruence for tensor products** whose first arms have fitting keys. -/
theorem deq_tensor {c₁ c₂ c₁' c₂' : CExpr S} {k₁ k₂ k₁' k₂' : List PlusVarKey} (h₁ : DEq Dt X ws c₁ k₁ c₁' k₁')
    (h₂ : DEq Dt X ws c₂ k₂ c₂' k₂') (hk : KOk X ws c₁ k₁) (hk' : KOk X ws c₁' k₁') :
    DEq Dt X ws (.tensor c₁ c₂) (k₁ ++ k₂) (.tensor c₁' c₂') (k₁' ++ k₂') := by
  intro ρ α
  rcases e1 : CExpr.expandVars X ws c₁ with _ | ⟨⟨u, v, x₁⟩, p₁⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_left e1),
      denC_of_expand_none (expandVars_tensor_none_left ((h₁.none_iff ρ α).mp e1))]
  rcases e1' : CExpr.expandVars X ws c₁' with _ | ⟨⟨u', v', x₁'⟩, p₁'⟩
  · exact absurd ((h₁.none_iff ρ α).mpr e1') (by rw [e1]; simp)
  rcases e2 : CExpr.expandVars X ws c₂ with _ | ⟨⟨u₂, v₂, x₂⟩, p₂⟩
  · rw [denC_of_expand_none (expandVars_tensor_none_right e2),
      denC_of_expand_none (expandVars_tensor_none_right ((h₂.none_iff ρ α).mp e2))]
  rcases e2' : CExpr.expandVars X ws c₂' with _ | ⟨⟨u₂', v₂', x₂'⟩, p₂'⟩
  · exact absurd ((h₂.none_iff ρ α).mpr e2') (by rw [e2]; simp)
  obtain ⟨rfl, rfl⟩ := h₁.words e1 e1' ρ
  obtain ⟨rfl, rfl⟩ := h₂.words e2 e2' ρ
  rw [denC_tensor_eq Dt e1 e2 ρ α (hk _ _ e1), denC_tensor_eq Dt e1' e2' ρ α (hk' _ _ e1'), Option.some.injEq]
  have hf := h₁.parts e1 e1' (leftLift Dt.σ v₂ ρ) α
  rw [← keyCodesL_cut Dt _ x₁ α k₁ (expandVars_nodup_lt e1).2,
    ← keyCodesL_cut Dt _ x₁' α k₁' (expandVars_nodup_lt e1').2] at hf
  rw [← nodeCodes_cutCodes, ← nodeCodes_cutCodes (Expr.arity x₁')]
  exact denS_tensor_congr Dt ρ x₁ x₂ x₁' x₂' _ _ _ _ (by rw [cutCodes_cutCodes, cutCodes_cutCodes]; exact hf)
    (h₂.parts e2 e2' ρ α)

end SymPlGH.Paper.Section14Record
