module

public import SymPlGH.Evaluation.Ordinary.Record.RolesOdd
public import SymPlGH.Evaluation.Ordinary.Record.LineStatesPresented
public import SymPlGH.Evaluation.Ordinary.Record.LineTransportCommute
public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The weights are passed by the code

See Lemmas 17.8 and 17.9. In physical coordinates the field state
`t` of a line of residue `r` (at the representative `d = r + N`) is the presented moment vector:
`W(d) / ‖W(d)‖` on the strand for even `d`, a multiple of `j W(d)` or of `jᵛ W(d)` on the pair for
odd `d`. So the even weight is `‖W‖ COPY* (|t⟩⟨t| ⊗ 1)` (`evenField_key`), the odd weight on an
odd strand `j_o` is `split_o* (|j_o W⟩⟨t| ⊗ 1)` with `j_o W` a multiple of `t`
(`oddField_key`), and the odd leaf is the nested cap applied to `|j_{!o} W⟩⟨t| ⊗ 1` with
`j_{!o} W` a multiple of `t` (`oddLeaf_key`); a vanishing moment vector gives the zero coupon. All
are passed by the code.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Frames
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Kronecker

section Generic

variable {n : ℕ}

/-- The code charge of a state is the charge of each of its multiples. -/
theorem StatePasses.smul' {D : TriangleData n} {C : CodeAtoms (Fin n)} {Y : Word Unit}
    {t : cI D (codePK C) Y → ℂ} {σ : Equiv.Perm C.A} (h : StatePasses D C t σ) (c : ℂ) :
    StatePasses D C (c • t) σ := by
  intro b y x'
  have := h b y x'
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
        cpair D (codePK C) Y (y, x') (k, y₀) * (C.P b)ᵀ k.1 k.2 * (c * t y₀)
      = c * ∑ k : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
          cpair D (codePK C) Y (y, x') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t y₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y₀ _ => by ring
    _ = _ := by rw [this]; ring

/-- The zero map is passed by every projection. -/
theorem projPasses_of_zero {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {X Y : Word Unit} : ProjPasses D PK E (X := X) (Y := Y) (Matrix.of fun _ _ => 0) := by
  intro y x' q x₀
  simp

/-- A matrix with vanishing weights is zero. -/
theorem weighted_zero {α β : Type} (w : Fin n → ℂ) (hw : ∀ C, w C = 0) (a : Fin n → α → ℂ)
    (b : Fin n → β → ℂ) : (Matrix.of fun z x => ∑ C, w C * a C z * star (b C x)) = Matrix.of fun _ _ => 0 := by
  ext z x
  simp [hw]

/-- A row with vanishing weights is zero. -/
theorem weighted_zero₂ {α β : Type} (w : Fin n → ℂ) (hw : ∀ C, w C = 0) (b : Fin n → β → ℂ) :
    (Matrix.of fun (_ : α) x => ∑ C, w C * star (b C x)) = Matrix.of fun _ _ => 0 := by
  ext z x
  simp [hw]

/-- The entries of the even weight `s COPY* (|t⟩⟨t| ⊗ 1)`. -/
theorem evenField_entry (t w : Fin n → ℂ) (s : ℂ) (hs : ∀ z, s * t z = w z) (z x₁ x₂ : Fin n) :
    ∑ C, w C * ((1 : Matrix (Fin n) (Fin n) ℂ) z C * 1) * star (t x₁ * ((1 : Matrix (Fin n) (Fin n) ℂ) x₂ C * 1)) =
      (s • ((copyMatrix (Fin n))ᴴ * ((Matrix.of fun y x => t y * star (t x)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℂ)))) z (x₁, x₂) := by
  have hL : ∑ C, w C * ((1 : Matrix (Fin n) (Fin n) ℂ) z C * 1) *
      star (t x₁ * ((1 : Matrix (Fin n) (Fin n) ℂ) x₂ C * 1)) =
      if x₂ = z then w z * star (t x₁) else 0 := by
    rw [Finset.sum_eq_single z]
    · by_cases h : x₂ = z <;> simp [h, Matrix.one_apply]
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · simp
  have hR : (s • ((copyMatrix (Fin n))ᴴ * ((Matrix.of fun y x => t y * star (t x)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℂ)))) z (x₁, x₂) = if x₂ = z then s * (t z * star (t x₁)) else 0 := by
    simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      copyMatrix, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, ite_and, apply_ite star,
      star_one, star_zero, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul]
  rw [hL, hR]
  by_cases h : x₂ = z
  · simp only [h, ite_true]; rw [← hs]; ring
  · simp [h]

/-- The entries of the odd weight `split* (|J W⟩⟨t| ⊗ 1)` for an isometry `J`. -/
theorem oddField_entry {β : Type} [Fintype β] (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (W : Fin n → ℂ) (u : Fin n × Fin n → ℂ) (hu : J *ᵥ W = u) (t : β → ℂ)
    (p : Fin n × Fin n) (x₁ : β) (x₂ : Fin n) :
    ∑ C, W C * (J p C * 1) * star (t x₁ * ((1 : Matrix (Fin n) (Fin n) ℂ) x₂ C * 1)) =
      (((J ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * Jᴴ)ᴴ *
        ((Matrix.of fun y x => u y * star (t x)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) p (x₁, x₂) := by
  have hK : Jᴴ * (Matrix.of fun y x => u y * star (t x)) = Matrix.of fun c x => W c * star (t x) := by
    ext c x
    have hv : (Jᴴ *ᵥ u) c = W c := by
      rw [← hu, Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
    rw [Matrix.mul_apply, Matrix.of_apply, ← hv]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, hK, Matrix.mul_one]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, classCopy, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, ite_and, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, mul_ite, mul_zero,
    star_mul']
  by_cases h : x₂ = C
  · subst h; simp; ring
  · simp [h, Ne.symm h]

/-- The entries of the odd leaf `cap (|u⟩⟨t| ⊗ 1)`. -/
theorem oddLeaf_entry {β : Type} [Fintype β] (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (W : Fin n → ℂ)
    (u : Fin n × Fin n → ℂ) (hrot : ∀ p : Fin n × Fin n, ∑ C, W C * star (J p C) = u (p.2, p.1))
    (t : β → ℂ) (v : Unit) (x₁ : β) (p : Fin n × Fin n) :
    ∑ C, W C * star (t x₁ * (J p C * 1)) =
      (capTilde (n := n) * ((Matrix.of fun y x => u y * star (t x)) ⊗ₖ
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) v (x₁, p) := by
  have e : ∑ C, W C * star (t x₁ * (J p C * 1)) = star (t x₁) * u (p.2, p.1) := by
    rw [← hrot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => by rw [mul_one, star_mul']; ring
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · rw [Finset.sum_eq_single p]
    · simp [capTilde, Matrix.kroneckerMap_apply]; ring
    · intro b _ hb; simp [Matrix.kroneckerMap_apply, hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun b' _ => ?_
    by_cases h : b' = p
    · subst h
      obtain ⟨b₁, b₂⟩ := b
      have : ¬ (b₁ = b'.2 ∧ b₂ = b'.1) := fun h' => hb (by rw [h'.1, h'.2])
      simp only [capTilde, Matrix.kroneckerMap_apply]
      simp only [this, ite_false, zero_mul]
    · simp [Matrix.kroneckerMap_apply, h]
  · simp

/-- Pairing a weight with the dual odd embedding is the odd embedding applied to the weight, with
    the pair swapped. -/
theorem oddDualIso_rot (D : TriangleData n) (φ W : Fin n → ℂ) (p : Fin n × Fin n) :
    ∑ C, W C * star (oddDualIso D φ p C) = (oddIso D φ *ᵥ W) (p.2, p.1) := by
  simp only [oddDualIso, oddIso, Matrix.mulVec, dotProduct, apply_ite star, star_zero, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul',
    star_star]
  ring

/-- Pairing a weight with the odd embedding is the dual odd embedding applied to the weight, with
    the pair swapped. -/
theorem oddIso_rot (D : TriangleData n) (φ W : Fin n → ℂ) (p : Fin n × Fin n) :
    ∑ C, W C * star (oddIso D φ p C) = (oddDualIso D φ *ᵥ W) (p.2, p.1) := by
  simp only [oddDualIso, oddIso, Matrix.mulVec, dotProduct, apply_ite star, star_zero, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_mul',
    star_star]
  ring

end Generic

variable {q : ℕ} (P : Presentation q)
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
  (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-! ## The weights -/

/-- The lift weight of a line at a class. -/
theorem liftWt_eq (ℓ : LineLetter N) (C : Fin Lf.order) :
    liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1) ℓ C =
      liftMoment Lf C ℓ.1 := by
  simp [liftWt]


/-- The odd matrices are isometries. -/
theorem oddMat_isometry (o : Bool) :
    (oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) o)ᴴ * oddMat P Lf hdiag scale frt hr₀ hrh₀ hW₀ (N := N) o = 1 := by
  cases o
  · rw [oddMat_false]; exact oddDualIso_isometry _ (liftPhi_unit Lf hW₀)
  · rw [oddMat_true]; exact oddIso_isometry _ (liftPhi_unit Lf hW₀)

/-- The lift weights of a line are represented in the class library. -/
theorem liftWt_rep (hper : ∀ x, Lf.rowPhase x ^ N = 1) (ℓ : LineLetter N) :
    (fun C => liftWt (N := N) P P.field.complexEmbedding P.field.complexEmbedding Lf (fun _ => 1) ℓ C) =
      momentVec Lf ((ℓ.1 : ℕ) + N) := by
  funext C
  rw [liftWt_eq, momentVec, liftMoment_add_period Lf hper ℓ.1.val ℓ.1.isLt]

end SymPlGH.Evaluation.Ordinary.TypedRecord
