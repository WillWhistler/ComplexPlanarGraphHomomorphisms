module

public import SymPlGH.Paper.Section14PlusDetachedReadout

/-!
# The equality tensor of two legs of a detached tree in the summed terms (proof of Lemma 14.36, with Lemma 14.43)

The equality tensor of two legs `A^∨ A → []` carries no reader on its colour legs, so its only variable is its local
tensor. It is natural at every lift, and the move of the codes to a lift fixes the code of `1` and is injective: read
with the code of a valuation moved to its lift, its summed term at the unit is its free summed term when the valuation
gives it no code or the code of `1`, and zero otherwise (`den_wrapOcc_natural`), whatever the lift. So the expansion
and the disc, which read it at different lifts, read it alike.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped Kronecker

attribute [local instance] Classical.propDecidable

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)

/-- **Identity legs expand to an expression of value one.** -/
theorem readsAt_identity_expand (ws' : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, lg o a = .identity (Cat.leafAddr ws a, false)) :
    ∀ (off : ℕ) (w : Word) {E : Σ u v, Expr P.R.signature u v} {p : List ℕ},
      CExpr.expandVars X ws' (Cat.readsAt ws lg off w) = some (E, p) →
        ∃ (w' : List (Fin P.R.letters)) (e : Expr P.R.signature w' w'), E = ⟨w', w', e⟩ ∧ p = [] ∧
          Expr.value Dt.dim Dt.mat e = 1
  | _, [], E, p, h => by
      simp only [PlusCatalogue.readsAt, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, _, rfl, rfl, rfl⟩
  | off, a :: w, E, p, h => by
      rw [show Cat.readsAt ws lg off (a :: w) = .tensor (lg off a) (Cat.readsAt ws lg (off + 1) w) from rfl,
        hlg] at h
      simp only [CExpr.expandVars] at h
      split at h
      · rename_i u₁ v₁ e₁ pf u₂ v₂ e₂ pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h hf
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hE, rfl⟩ := hf
        obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
        obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
        obtain ⟨w', e, hE', rfl, hv⟩ := readsAt_identity_expand ws' lg hlg (off + 1) w hg
        obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp hE'
        obtain ⟨rfl, hE'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE')
        have he₂ := eq_of_heq hE'
        subst he₂
        have he₁ := eq_of_heq hE
        subst he₁
        exact ⟨_, _, rfl, rfl, value_tensor_one Dt.dim Dt.mat _ _ rfl hv⟩
      · simp at h

/-- **A coupon read at a code outside the codes of the lists vanishes.** -/
theorem den_coupon_not_code (l : Dt.H) (k : Fin P.R.signature.coupons) (c : ℕ → Option (Fin d)) (y : Fin d)
    (h0 : c 0 = some y) (hy : ∀ g, Dt.code g ≠ y) : Dt.den l (Expr.coupon k) c = 0 := by
  unfold PTData.den partDen
  let _ := Dt.grp
  have : partTerm Dt.code Dt.hr (Dt.R.regAlgebra Dt.laws) Dt.dim Dt.σ Dt.P Dt.mat
      (fun t g => Dt.R.conjResolution (Dt.B t) g) Dt.Θ l (Expr.coupon k) c = 0 := by
    unfold partTerm
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [if_neg]
    intro ha
    have := ha 0 y h0
    simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at this
    exact hy g this
  rw [this]
  ext p q
  simp [atUnit]

/-- The codes of a coupon read from a valuation at a single key. -/
theorem keyCodesL_coupon (l : Dt.H) (k : Fin P.R.signature.coupons) (α : PlusVarKey → Option (Fin d))
    (key : PlusVarKey) :
    Dt.keyCodesL l (Expr.coupon k) α [key] [0] = fun j => if j = 0 then (α key).map (Dt.occMove l) else none := by
  funext j
  rw [keyCodesL_eq]
  by_cases hj : j = 0
  · subst hj
    rw [coordKey_of_get (List.nodup_singleton 0) (m := 0) rfl, if_pos rfl]
    simp [Expr.coordCoupon, coordLift]
  · rw [coordKey_of_not (fun m hm => by
      have := List.mem_of_getElem? hm
      simp at this
      exact hj this), if_neg hj]
    rfl

/-- **The natural local tensor with identity legs, read at a code moved to its lift**: its free summed term where the
valuation gives it no code or the code of `1`, and zero otherwise. -/
theorem den_wrapOcc_natural (hDH : ∀ t, Dt.B t * Dt.R.adj (Dt.B t) = 1) (ws' : WordProgram)
    (k : Fin P.R.signature.coupons) (u : Word) (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, lg o a = .identity (Cat.leafAddr ws a, false))
    (hnat : letI := Dt.grp; ∀ l, Dt.R.LiftNatural Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B l k)
    (hm1 : ∀ l, Dt.occMove l (Dt.code 1) = Dt.code 1) (hminj : ∀ l, Function.Injective (Dt.occMove l))
    {a b : List (Fin P.R.letters)} {e : Expr P.R.signature a b} {ps : List ℕ}
    (h : CExpr.expandVars X ws' (Cat.wrapOcc ws lg k u []) = some (⟨a, b, e⟩, ps))
    (key : PlusVarKey) (l : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.den l e (Dt.keyCodesL l e α [key] ps) =
      if (α key = none ∨ α key = some (Dt.code 1)) then Dt.den l e noCodes else 0 := by
  obtain ⟨v, eR₁, eM, p₁, pM, h₁, hM, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨w₁, f₁, hf₁, rfl, hv₁⟩ := readsAt_identity_expand Cat ws Dt X ws' lg hlg 0 u h₁
  obtain ⟨rfl, hf₁⟩ := Sigma.mk.inj_iff.mp hf₁
  obtain ⟨rfl, hf₁⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hf₁)
  cases eq_of_heq hf₁
  obtain ⟨v₂, eC, eR₂, pC, p₂, hC, h₂, rfl, rfl⟩ := cexpand_comp_inv hM
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hC
  obtain ⟨hCE, rfl⟩ := hC
  obtain ⟨hCE1, hCE⟩ := Sigma.mk.inj_iff.mp hCE
  subst hCE1
  obtain ⟨rfl, hCE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hCE)
  cases eq_of_heq hCE
  obtain ⟨w₂, f₂, hf₂, rfl, hv₂⟩ := readsAt_identity_expand Cat ws Dt X ws' lg hlg u.length [] h₂
  obtain ⟨rfl, hf₂⟩ := Sigma.mk.inj_iff.mp hf₂
  obtain ⟨rfl, hf₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hf₂)
  cases eq_of_heq hf₂
  have hR₁ : plusVarCount (Cat.readsAt ws lg 0 u) = ([] : List PlusVarKey).length := by
    rw [← plusVarCount_expandVars X ws' _ h₁]; rfl
  have hOcc : plusVarCount (CExpr.occ k : CExpr P.R.signature) = [key].length := rfl
  have hOcc0 : plusVarCount (CExpr.occ k : CExpr P.R.signature) = ([] : List PlusVarKey).length + 1 := rfl
  have hCex : CExpr.expandVars X ws' (CExpr.occ k : CExpr P.R.signature) =
      some (⟨_, _, Expr.coupon k⟩, [0]) := rfl
  have d₁ := den_comp_of_expand Dt h₁ hM [] [key] hR₁ l α
  have d₂ := den_comp_of_expand Dt hCex h₂ [key] [] hOcc l α
  have d₁' := den_comp_of_expand Dt h₁ hM [] [] hR₁ l α
  rw [show ([] : List PlusVarKey) ++ [key] = [key] from rfl] at d₁
  simp only [List.append_nil] at d₂
  rw [d₁, d₂]
  simp only [List.append_nil, keyCodesL_nil] at d₁' ⊢
  rw [d₁']
  have hc0 : Dt.den l (Expr.comp (Expr.coupon k) f₂) noCodes = Dt.den l f₂ noCodes * Dt.den l (Expr.coupon k) noCodes := by
    unfold PTData.den
    let _ := Dt.grp
    rw [partDen_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete l _ _ _ rfl,
      cArmL_noCodes, cArmR_noCodes]
  rw [hc0, den_one_of_value Dt _ hv₁ l, den_one_of_value Dt _ hv₂ l, keyCodesL_coupon]
  simp only [Matrix.one_mul, Matrix.mul_one]
  have hcs : Expr.arity (Expr.coupon (S := P.R.signature) k) = 1 := rfl
  -- the coupon
  have hnat' := hnat l
  rcases hα : α key with _ | x
  · simp only [Option.map_none, true_or, ↓reduceIte]
    congr 1
    funext j
    split_ifs <;> rfl
  · by_cases hx : x = Dt.code 1
    · subst hx
      simp only [Option.map_some, hm1, or_true, ↓reduceIte]
      unfold PTData.den
      let _ := Dt.grp
      rw [partDen_coupon_natural Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr hDH l k hnat' _ 1
        (by simp) (fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj]), if_pos rfl,
        show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
        partDen_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete]
      rfl
    · have hne : ¬ (some x = (none : Option (Fin d)) ∨ some x = some (Dt.code 1)) := by
        rintro (h | h)
        · cases h
        · exact hx (Option.some.inj h)
      rw [if_neg hne]
      have hy : Dt.occMove l x ≠ Dt.code 1 := fun h => hx (hminj l (h.trans (hm1 l).symm))
      simp only [Option.map_some]
      by_cases hr : ∃ g, Dt.code g = Dt.occMove l x
      · obtain ⟨g, hg⟩ := hr
        have hg1 : g ≠ 1 := fun h => hy (by rw [← hg, h])
        unfold PTData.den
        let _ := Dt.grp
        rw [partDen_coupon_natural_ne Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr hDH l k hnat' _ g
          (by simp [hg]) (fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj]) hg1]
      · simp only [not_exists] at hr
        exact den_coupon_not_code Dt l k _ _ (by simp) hr

/-! ## A condition carried up the arms -/

theorem denTensor_zero_left {Λ 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [CommRing 𝕜] {Y V Y' V' : Type}
    [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']
    (PF PB : RefPassage Λ Y 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    denTensor PF PB (0 : Matrix (Λ × V) (Λ × Y) 𝕜) x = 0 := by
  ext p q
  simp [denTensor]

/-- **A first arm whose summed term is its free one under a condition and zero otherwise, beside a free second arm,
gives a tensor product of the same kind.** -/
theorem den_tensor_cond (C : Prop) [Decidable C] {u v u' v' : List (Fin P.R.letters)} (f : Expr P.R.signature u v)
    (g : Expr P.R.signature u' v') (cf : Dt.H → ℕ → Option (Fin d))
    (hcf : ∀ l j, Expr.arity f ≤ j → cf l j = none)
    (hf : ∀ l, Dt.den l f (cf l) = if C then Dt.den l f noCodes else 0) (ρ : Dt.H) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) (cf (@leftLift _ Dt.H Dt.grp Dt.σ v' ρ)) noCodes) =
      if C then Dt.den ρ (Expr.tensor f g) noCodes else 0 := by
  have hcut : cutCodes (Expr.arity f) (cf (@leftLift _ Dt.H Dt.grp Dt.σ v' ρ)) = cf (@leftLift _ Dt.H Dt.grp Dt.σ v' ρ) := by
    funext j
    unfold cutCodes
    split_ifs with hj
    · rfl
    · exact (hcf _ j (not_lt.mp hj)).symm
  have hf' := hf (@leftLift _ Dt.H Dt.grp Dt.σ v' ρ)
  unfold PTData.den at hf' ⊢
  let _ := Dt.grp
  rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, hcut, hf']
  split_ifs
  · rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
      cArmL_noCodes, cArmR_noCodes]
  · rw [denTensor_zero_left, Matrix.submatrix_zero]
    rfl

/-- **A free first arm before a second arm of that kind gives a composite of the same kind.** -/
theorem den_comp_cond (C : Prop) [Decidable C] {u v w : List (Fin P.R.letters)} (f : Expr P.R.signature u v)
    (g : Expr P.R.signature v w) (cg : ℕ → Option (Fin d)) (ρ : Dt.H)
    (hg : Dt.den ρ g cg = if C then Dt.den ρ g noCodes else 0) :
    Dt.den ρ (Expr.comp f g) (nodeCodes (Expr.arity f) noCodes cg) =
      if C then Dt.den ρ (Expr.comp f g) noCodes else 0 := by
  unfold PTData.den at hg ⊢
  let _ := Dt.grp
  rw [partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, cutCodes_noCodes, hg]
  split_ifs
  · rw [partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
      cArmL_noCodes, cArmR_noCodes]
  · rw [Matrix.zero_mul]

end SymPlGH.Paper.Section14Record
