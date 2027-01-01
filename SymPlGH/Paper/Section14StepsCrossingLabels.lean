module

public import SymPlGH.Paper.Section14StepsCarriedThrough

/-!
# A crossing commutes with the passages of the labels (Lemma 14.42, the square classes)

Let a wire `𝔻` of the family pass a colour wire `B` by `S` (a passage between label wires), and let `f`, `g` be the
passages of `𝔻` and of the colour through a wire type `X`. The Yang–Baxter relation (14.ybfactor)
`F_{B𝔻} (S ⊗ 1) = (1 ⊗ S^X) F_{𝔻B}` with the colour wire in the place of the second wire of the family:

* holds for the carried passage `S^X` (Step D), which for the left colour defines `c^X`
  (`crossing_carried`);
* holds with `S^X = S` itself when `X` has a nonzero vector `ξ` transparent to `f` and `g`
  (`carried_eq_of_transparent`, `crossing_of_transparent`): both sides applied to `e_J ⊗ e_y ⊗ ξ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingLabels

open SymPlGH.CopyPartition Matrix SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsCarriedThrough
open scoped Matrix Kronecker

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
variable {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}

theorem cable_apply_transparent {ξ : X → ℂ} (tf : ∀ a' a, passageBlock f a' a *ᵥ ξ = if a' = a then ξ else 0)
    (tg : ∀ b' b, passageBlock g b' b *ᵥ ξ = if b' = b then ξ else 0) (a : A) (b : B) (x' : X) (a' : A) (b' : B) :
    ∑ x, successiveCablePassage f g (x', (a', b')) ((a, b), x) * ξ x =
      if a' = a ∧ b' = b then ξ x' else 0 := by
  have e : ∑ x, successiveCablePassage f g (x', (a', b')) ((a, b), x) * ξ x =
      (passageBlock f a' a *ᵥ (passageBlock g b' b *ᵥ ξ)) x' := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [e, tg]
  by_cases h2 : b' = b
  · rw [if_pos h2, tf]
    by_cases h1 : a' = a <;> simp [h1, h2]
  · simp [h2]

/-- **A transparent vector fixes the carried passage**: if `ξ ≠ 0` is transparent to `f` and to `g`, then
`F_BA (S ⊗ 1) = (1 ⊗ T) F_AB` forces `T = S`. -/
theorem carried_eq_of_transparent {S T : Matrix (B × A) (A × B) ℂ}
    (h : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T)
    {ξ : X → ℂ} (live : ξ ≠ 0) (tf : ∀ a' a, passageBlock f a' a *ᵥ ξ = if a' = a then ξ else 0)
    (tg : ∀ b' b, passageBlock g b' b *ᵥ ξ = if b' = b then ξ else 0) : T = S := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, ξ x ≠ 0 := by
    by_contra hne; exact live (funext fun x => by_contra fun hx => hne ⟨x, hx⟩)
  ext ⟨b₁, a₁⟩ ⟨a, b⟩
  unfold TypedReferenceNatural at h
  let v : (A × B) × X → ℂ := fun p => if p.1 = (a, b) then ξ p.2 else 0
  have e := congrFun (congrArg (· *ᵥ v) h) (x₀, (b₁, a₁))
  simp only [← Matrix.mulVec_mulVec] at e
  have lhs : (successiveCablePassage g f *ᵥ ((S ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v)) (x₀, (b₁, a₁)) = S (b₁, a₁) (a, b) * ξ x₀ := by
    have hv : (S ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ v = fun p => S p.1 (a, b) * ξ p.2 := by
      funext ⟨p, x⟩
      simp [v, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
    rw [hv]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have : ∀ (b₂ : B) (a₂ : A), ∑ x, successiveCablePassage g f (x₀, (b₁, a₁)) ((b₂, a₂), x) * (S (b₂, a₂) (a, b) * ξ x)
        = S (b₂, a₂) (a, b) * (if b₁ = b₂ ∧ a₁ = a₂ then ξ x₀ else 0) := fun b₂ a₂ => by
      rw [← cable_apply_transparent tg tf b₂ a₂ x₀ b₁ a₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, mul_ite, mul_zero]
    rw [Finset.sum_eq_single b₁ (fun b₂ _ hb => Finset.sum_eq_zero fun a₂ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single a₁ (fun a₂ _ ha => by simp [Ne.symm ha]) (by simp)]
    simp
  have rhs : ((1 : Matrix X X ℂ) ⊗ₖ T *ᵥ (successiveCablePassage f g *ᵥ v)) (x₀, (b₁, a₁)) =
      T (b₁, a₁) (a, b) * ξ x₀ := by
    have hv : successiveCablePassage f g *ᵥ v = fun p => if p.2 = (a, b) then ξ p.1 else 0 := by
      funext ⟨x', a', b'⟩
      have := cable_apply_transparent tf tg a b x' a' b'
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v]
      rw [Finset.sum_eq_single a (fun a₂ _ ha => Finset.sum_eq_zero fun b₂ _ => by simp [ha])
        (by simp), Finset.sum_eq_single b (fun b₂ _ hb => by simp [hb]) (by simp)]
      simp only [if_true, this, Prod.mk.injEq]
    rw [hv]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
    simp [Prod.mk.injEq, ite_and]
  rw [lhs, rhs] at e
  exact mul_right_cancel₀ hx₀ e.symm

/-- **The crossing for the square classes and the left colour** (Step E): at finite type of the five wires the
carried passage `c^X` is a passage between label wires with `F_{B𝔻} (c ⊗ 1) = (1 ⊗ c^X) F_{𝔻B}`, and it is the only
map with this relation. -/
theorem crossing_carried [Nonempty A] [Nonempty B] [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S : Matrix (B × A) (A × B) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite f g S) :
    IsLabelPassage (carriedPassage f g S) ∧
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S (carriedPassage f g S) ∧
      ∀ T, TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T →
        T = carriedPassage f g S := by
  obtain ⟨lab, slide⟩ := carried_exists hf hg hS finite
  exact ⟨lab, slide, fun T hT => carried_unique hf hg hT slide⟩

/-- **The crossing for the square classes and the right colour, at a transparent vector**: if `X` has a nonzero
vector transparent to the passages `f` of `𝔻` and `g` of the colour, the relation holds with `S^X = S`:
`F_{B𝔻} (S ⊗ 1) = (1 ⊗ S) F_{𝔻B}`. -/
theorem crossing_of_transparent [Nonempty A] [Nonempty B] [Nonempty X] (hf : CheckerboardBlockProjections f)
    (hg : CheckerboardBlockProjections g) {S : Matrix (B × A) (A × B) ℂ} (hS : IsLabelPassage S)
    (finite : CarriedFinite f g S) {ξ : X → ℂ} (live : ξ ≠ 0)
    (tf : ∀ a' a, passageBlock f a' a *ᵥ ξ = if a' = a then ξ else 0)
    (tg : ∀ b' b, passageBlock g b' b *ᵥ ξ = if b' = b then ξ else 0) :
    carriedPassage f g S = S ∧
      TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S S := by
  obtain ⟨-, slide⟩ := carried_exists hf hg hS finite
  have e := carried_eq_of_transparent slide live tf tg
  rw [e] at slide
  exact ⟨e, slide⟩

end SymPlGH.Paper.StepsCrossingLabels
