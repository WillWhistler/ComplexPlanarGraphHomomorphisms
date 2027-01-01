module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeForcedTable
public import SymPlGH.Paper.Section14RecordPlusEntryIslandSites

/-!
# A forced local tensor with identity legs (Lemma 14.37, Section 14.10)

A local tensor whose legs are identities, `.comp r₁ (.comp (.occ k) r₂)`, has one variable, that of its coupon. When
the coupon has the zero term at every label but `g₀` at every lift, its partial sum vanishes at every other label and
at `code g₀` it is the partial sum without the mark (`forcedWrap_lift`). As a local tensor with its legs it is one unit
with one variable (`wrapUnits_forcedWrap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators

section Units

variable {n : ℕ} {S : CouponSignature n}

theorem isLegChain_of_isIdChain : ∀ c : CExpr S, isIdChain c = true → isLegChain c = true
  | .identity _, _ => rfl
  | .tensor (.identity _) rest, h => by
      simp only [isIdChain] at h
      simp only [isLegChain, legPiece, Bool.true_and]
      exact isLegChain_of_isIdChain rest h
  | .tensor (.occ _) _, h | .tensor (.read _) _, h | .tensor (.table _ _ _) _, h | .tensor (.cup _) _, h
  | .tensor (.cap _) _, h | .tensor (.select _) _, h | .tensor (.comp _ _) _, h | .tensor (.tensor _ _) _, h
  | .occ _, h | .read _, h | .table _ _ _, h | .cup _, h | .cap _, h | .select _, h | .comp _ _, h => by
      simp [isIdChain] at h

theorem count_chainFlags_of_isIdChain : ∀ c : CExpr S, isIdChain c = true → (chainFlags c).count true = 0
  | .identity _, _ => rfl
  | .tensor (.identity _) rest, h => by
      simp only [isIdChain] at h
      simp only [chainFlags, isReadLeg]
      simpa using count_chainFlags_of_isIdChain rest h
  | .tensor (.occ _) _, h | .tensor (.read _) _, h | .tensor (.table _ _ _) _, h | .tensor (.cup _) _, h
  | .tensor (.cap _) _, h | .tensor (.select _) _, h | .tensor (.comp _ _) _, h | .tensor (.tensor _ _) _, h
  | .occ _, h | .read _, h | .table _ _ _, h | .cup _, h | .cap _, h | .select _, h | .comp _ _, h => by
      simp [isIdChain] at h

/-- **A local tensor with identity legs is one unit with one variable.** -/
theorem wrapUnits_forcedWrap {r₁ r₂ : CExpr S} (h₁ : isIdChain r₁ = true) (h₂ : isIdChain r₂ = true)
    (k : Fin S.coupons) :
    wrapUnits (.comp r₁ (.comp (.occ k) r₂)) = [(k, chainFlags r₁, chainFlags r₂)] ∧
      WrapUnit.nVars (k, chainFlags r₁, chainFlags r₂) = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [wrapUnits, isLegChain_of_isIdChain r₁ h₁, isLegChain_of_isIdChain r₂ h₂, Bool.and_self,
      ↓reduceIte]
  · simp only [WrapUnit.nVars, count_chainFlags_of_isIdChain r₁ h₁, count_chainFlags_of_isIdChain r₂ h₂]

end Units

section Forced

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable {A : RegAlgebra Λ 𝕜} {dim : Fin n → ℕ} {σ : Fin n → H}
  {P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜}
  {Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜} {readers : Fin n → ℕ}
  {Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜}
  {code : G ↪ Fin d} {hr : ∀ a, readers a ≤ d}

/-- **A forced local tensor with identity legs** has one variable; its partial sum vanishes at every label but
`code g₀`, and there it is the partial sum without the mark. -/
theorem forcedWrap_lift (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {X : CompressedExpansion S} {ws : WordProgram} {r₁ r₂ : CExpr S} (h₁ : isIdChain r₁ = true)
    (h₂ : isIdChain r₂ = true) (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    {u w : List (Fin n)} (E : OExpr S u w) (ps : List ℕ)
    (hE : CExpr.expandVars X ws (.comp r₁ (.comp (.occ k) r₂)) = some (⟨u, w, E⟩, ps)) :
    ∃ p, ps = [p] ∧
      (∀ (ρ : H) (t : Fin d), t ≠ code g₀ → liftSum A dim σ P mat Pi readers Θ code hr ρ E [p] [t] = 0) ∧
      (∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ E [p] [code g₀] =
        liftSum A dim σ P mat Pi readers Θ code hr ρ E [] []) := by
  obtain ⟨u₀, v₀, w₀, e₁, e', p₁, p', he₁, he', hEq, rfl⟩ := expandVars_comp_inv hE
  obtain ⟨v₁, v₂, w₁, eo, e₂, po, p₂, heo, he₂, hEq', rfl⟩ := expandVars_comp_inv he'
  obtain ⟨rfl, rfl, -⟩ := idChain_expand dim mat X ws r₁ h₁ e₁ p₁ he₁
  obtain ⟨rfl, rfl, -⟩ := idChain_expand dim mat X ws r₂ h₂ e₂ p₂ he₂
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at heo
  obtain ⟨hh, rfl⟩ := heo
  cases hh
  cases hEq'
  cases hEq
  have har : Expr.arity (Expr.coupon (S := S) k) = 1 := rfl
  have bf0 : ∀ p ∈ ([0] : List ℕ), p < Expr.arity (Expr.coupon (S := S) k) := by simp [har]
  have bfn : ∀ {m : ℕ}, ∀ p ∈ ([] : List ℕ), p < m := by simp
  refine ⟨1 + (1 + Expr.arity e₁), by simp, fun ρ t ht => ?_, fun ρ => ?_⟩
  · have hz := LiftZero.comp_right (hr := hr) complete e₁ (pf := []) (yf := [])
      bfn rfl (LiftZero.comp_left (hr := hr) complete e₂ [] []
        bf0 rfl (liftZero_forced (hr := hr) k g₀ hzero t ht))
    simpa using hz ρ
  · have hin := LiftEq.comp (hr := hr) complete (pf := [0]) (pf' := []) (pg := [])
      (pg' := []) (yf := [code g₀]) (yf' := []) (yg := []) (yg' := []) bf0 bfn rfl rfl
      (liftEq_forced (hr := hr) complete readers_complete k g₀ hzero
        (Expr.coupon k) rfl)
      (LiftEq.refl (hr := hr) e₂ [] [])
    have hout := LiftEq.comp (hr := hr) complete (pf := []) (pf' := []) (yf := [])
      (yf' := []) bfn bfn rfl rfl (LiftEq.refl (hr := hr) e₁ [] []) hin
    simpa using hout ρ

/-- **A forced local tensor beside an expression without variables** has one variable, with the partial sums of the
forced local tensor. -/
theorem forcedTensor_lift (complete : ∀ t, ∑ g, Pi t g = 1) {X : CompressedExpansion S} {ws : WordProgram}
    {c c' : CExpr S} {u₁ v₁ : List (Fin n)} {E₁ : OExpr S u₁ v₁} {p : ℕ} (g₀ : Fin d)
    (h₁ : CExpr.expandVars X ws c = some (⟨u₁, v₁, E₁⟩, [p]))
    (hz : ∀ (ρ : H) (t : Fin d), t ≠ g₀ → liftSum A dim σ P mat Pi readers Θ code hr ρ E₁ [p] [t] = 0)
    (he : ∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ E₁ [p] [g₀] =
      liftSum A dim σ P mat Pi readers Θ code hr ρ E₁ [] [])
    (h₂ : ∀ {u v : List (Fin n)} (e : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c' = some (⟨u, v, e⟩, ps) →
      ps = [])
    {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ)
    (hE : CExpr.expandVars X ws (.tensor c c') = some (⟨u, v, E⟩, ps)) :
    ∃ pt, ps = [pt] ∧
      (∀ (ρ : H) (t : Fin d), t ≠ g₀ → liftSum A dim σ P mat Pi readers Θ code hr ρ E [pt] [t] = 0) ∧
      (∀ ρ : H, liftSum A dim σ P mat Pi readers Θ code hr ρ E [pt] [g₀] =
        liftSum A dim σ P mat Pi readers Θ code hr ρ E [] []) := by
  obtain ⟨u₂, v₂, u₃, v₃, e₂, e₃, p₂, p₃, he₂, he₃, hEq, rfl⟩ := expandVars_tensor_inv hE
  rw [h₁] at he₂
  simp only [Option.some.injEq, Prod.mk.injEq] at he₂
  obtain ⟨hs, rfl⟩ := he₂
  cases hs
  obtain rfl := h₂ e₃ p₃ he₃
  cases hEq
  have bp : ∀ q ∈ [p], q < Expr.arity E₁ := (CExpr.expandVars_spec X ws c h₁).2
  refine ⟨p + 1, by simp, fun ρ t ht => ?_, fun ρ => ?_⟩
  · have := LiftZero.tensor_left (hr := hr) complete e₃ [] [] bp rfl (fun ρ => hz ρ t ht)
    simpa using this ρ
  · have := LiftEq.tensor (hr := hr) complete (pf := [p]) (pf' := []) (pg := []) (pg' := []) (yf := [g₀]) (yf' := [])
      (yg := []) (yg' := []) bp (by simp) rfl rfl (fun ρ => he ρ) (LiftEq.refl (hr := hr) e₃ [] [])
    simpa using this ρ

end Forced

end SymPlGH.Paper.Section14Record
