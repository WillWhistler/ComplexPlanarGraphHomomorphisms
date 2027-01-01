module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch

/-!
# A forced local tensor against a table (Lemma 14.37)

A chain of identities (`isIdChain`) expands with no variables to an expression of value one (`idChain_expand`). A local
tensor with identity legs, `.comp r₁ (.comp (.occ k) r₂)`, whose coupon has the zero term at every label but `g₀` at
every lift, matches a private table of the same value on the sites with no private source and the forced label
`code g₀` at its one variable (`matchAt_forcedTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators Kronecker

section IdChain

variable {n : ℕ} {S : CouponSignature n}

/-- **A chain of identities**: the identity of a word, or the identity of a word beside a chain of identities. -/
def isIdChain : CExpr S → Bool
  | .identity _ => true
  | .tensor (.identity _) rest => isIdChain rest
  | _ => false

variable {𝕜 : Type} [CommRing 𝕜] (dim : Fin n → ℕ)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜) (X : CompressedExpansion S)
  (ws : WordProgram)

/-- **A chain of identities expands with no variables to an expression of value one.** -/
theorem idChain_expand : ∀ (c : CExpr S), isIdChain c = true → ∀ {u v : List (Fin n)} (e : OExpr S u v) (ps : List ℕ),
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → ps = [] ∧ ∃ h : u = v, HEq (Expr.value dim mat e)
      (1 : Matrix (WordIdx dim u) (WordIdx dim u) 𝕜)
  | .identity w, _, u, v, e, ps, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      exact ⟨rfl, rfl, HEq.rfl⟩
  | .tensor (.identity w) rest, hc, u, v, e, ps, h => by
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hE, rfl⟩ := expandVars_tensor_inv h
      obtain ⟨rfl, rfl, hv₁⟩ := idChain_expand (.identity w) rfl e₁ p₁ h₁
      obtain ⟨rfl, rfl, hv₂⟩ := idChain_expand rest hc e₂ p₂ h₂
      cases hE
      refine ⟨rfl, rfl, heq_of_eq ?_⟩
      simp only [Expr.value, eq_of_heq hv₁, eq_of_heq hv₂, Matrix.one_kronecker_one]
      exact Matrix.submatrix_one_equiv _
  | .tensor (.occ _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.read _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.table _ _ _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.cup _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.cap _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.select _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.comp _ _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .tensor (.tensor _ _) _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .occ _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .read _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .table _ _ _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .cup _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .cap _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .select _, hc, _, _, _, _, _ => by simp [isIdChain] at hc
  | .comp _ _, hc, _, _, _, _, _ => by simp [isIdChain] at hc

end IdChain

section Forced

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)

/-- **A forced local tensor with identity legs matches a table of the same value**: the local tensor
`.comp r₁ (.comp (.occ k) r₂)`, its coupon with the zero term at every label but `g₀` at every lift, against a private
table expanding to an expression of the same value, on the sites with no private source and the forced label
`code g₀`. -/
theorem matchAt_forcedTable (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    {r₁ r₂ : CExpr S} (h₁ : isIdChain r₁ = true) (h₂ : isIdChain r₂ = true) (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ ρ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0)
    (l : ℕ) (a b : ℕ × Bool)
    (htab : ∀ {u w : List (Fin n)} (E : OExpr S u w) (ps : List ℕ),
      CExpr.expandVars X ws (.comp r₁ (.comp (.occ k) r₂)) = some (⟨u, w, E⟩, ps) →
      ∃ E' : OExpr S u w, CExpr.expandVars Xe ws' (.table l a b) = some (⟨u, w, E'⟩, []) ∧
        Expr.value dim mat E' = Expr.value dim mat E) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp r₁ (.comp (.occ k) r₂)) (.table l a b) []
      [some (code g₀)] := by
  intro u w E ps hE
  obtain ⟨E', hE', hval⟩ := htab E ps hE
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
  refine ⟨E', [], hE', rfl, by simp, by simp, fun y hy => ?_⟩
  simp only [List.map_nil, List.map_cons, List.nil_append, List.append_nil, List.length_cons,
    List.length_nil] at hy
  match y, hy with
  | [t], _ =>
    have bf0 : ∀ p ∈ ([0] : List ℕ), p < Expr.arity (Expr.coupon (S := S) k) := by simp [har]
    have bfn : ∀ {m : ℕ}, ∀ p ∈ ([] : List ℕ), p < m := by simp
    constructor
    · intro hno
      have ht : t ≠ code g₀ := by
        rintro rfl
        exact hno fun i c hi => by
          cases i with
          | zero => simpa using hi
          | succ i => simp at hi
      have hz := LiftZero.comp_right (hr := hr) complete e₁ (pf := []) (yf := [])
        bfn rfl (LiftZero.comp_left (hr := hr) complete e₂ [] []
          bf0 rfl (liftZero_forced (hr := hr) k g₀ hzero t ht))
      simpa using hz
    · intro hok
      have ht : t = code g₀ := by simpa using hok 0 (code g₀) rfl
      subst ht
      have hin := LiftEq.comp (hr := hr) complete (pf := [0]) (pf' := []) (pg := [])
        (pg' := []) (yf := [code g₀]) (yf' := []) (yg := []) (yg' := []) bf0 bfn rfl rfl
        (liftEq_forced (hr := hr) complete readers_complete k g₀ hzero
          (Expr.coupon k) rfl)
        (LiftEq.refl (hr := hr) e₂ [] [])
      have hout := LiftEq.comp (hr := hr) complete (pf := []) (pf' := []) (yf := [])
        (yf' := []) bfn bfn rfl rfl (LiftEq.refl (hr := hr) e₁ [] []) hin
      simp only [List.map_nil, List.map_cons, List.nil_append, List.append_nil] at hout
      refine hout.trans (liftEq_nil (hr := hr) complete readers_complete _ _ hval.symm)

end Forced

end SymPlGH.Paper.Section14Record
