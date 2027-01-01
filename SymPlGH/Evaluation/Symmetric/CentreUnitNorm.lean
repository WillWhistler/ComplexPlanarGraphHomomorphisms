module

public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# The norm of the unit of a special dagger Frobenius algebra from a unitary cup

See Lemmas 15.17 and 17.19 (the standard pairing is
unitary). In a `ℂ`-linear monoidal category with a
dagger, let `u_l : 1 → V` be orthonormal points, and let a product `μ` and a unit `η` have the scalar coordinates
`M₀_n(a, b) = ⟨u_n, μ (u_a ⊗ u_b)⟩` and `e₀_n = ⟨u_n, η⟩` on them, the products of two points lying in their span.
The cup `η μ^*` then has the coordinates `C_ab = Σ_n conj(M₀_n(a, b)) e₀_n` on the tensor points (`cup_coord_eq`).
If `C` is unitary and `s M₀` is special, `(s M₀)(s M₀)^* = 1`, then the unit `s⁻¹ e₀` has squared norm the number of
points (`unitNorm_of_cup_unitary`): `|C|² = tr(C C^*) = k`, while `|C|² = |M₀^* e₀|² = e₀^* M₀ M₀^* e₀ = |s|⁻² |e₀|²`.
This is the hypothesis of `frob_trace_of_unitNorm` under which the counit of the coordinate algebra is a trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition OpenedPoints
open scoped Kronecker

universe u v

/-! ## The unit norm from a unitary coordinate matrix of the cup -/

/-- **The coordinates of the cup of a product and a unit**: the vector `M₀^* e₀` on the pairs of points. -/
def cupCoord {k : ℕ} (M₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) (e₀ : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => ∑ n, star (M₀ n (a, b)) * e₀ n

/-- **A unitary cup with a special product gives the unit its standard norm**: for `C = M₀^* e₀` with `C C^* = 1` and
`(s M₀)(s M₀)^* = 1`, the vector `s⁻¹ e₀` has squared norm `k`. -/
theorem unitNorm_of_cup_unitary {k : ℕ} (M₀ : Matrix (Fin k) (Fin k × Fin k) ℂ) (e₀ : Fin k → ℂ) {s : ℂ}
    (hs : s ≠ 0) (hsp : (s • M₀) * (s • M₀)ᴴ = 1) (hC : cupCoord M₀ e₀ * (cupCoord M₀ e₀)ᴴ = 1) :
    star (s⁻¹ • e₀) ⬝ᵥ (s⁻¹ • e₀) = k := by
  have hss : s * star s ≠ 0 := mul_ne_zero hs (star_ne_zero.mpr hs)
  have hMM : M₀ * M₀ᴴ = (s * star s)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hsp
    rw [← hsp, smul_smul, inv_mul_cancel₀ hss, one_smul]
  -- the squared norm of the cup coordinates is the trace of `C C^*`
  have htr : ∑ a, ∑ b, cupCoord M₀ e₀ a b * star (cupCoord M₀ e₀ a b) = k := by
    have h := congrArg Matrix.trace hC
    rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- and it is `e₀^* M₀ M₀^* e₀`
  have hv : ∀ a b, cupCoord M₀ e₀ a b = (M₀ᴴ *ᵥ e₀) (a, b) := fun a b => by
    simp only [cupCoord, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  have h1 : ∑ a, ∑ b, cupCoord M₀ e₀ a b * star (cupCoord M₀ e₀ a b) =
      star (M₀ᴴ *ᵥ e₀) ⬝ᵥ (M₀ᴴ *ᵥ e₀) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hv, Pi.star_apply, mul_comm]
  rw [h1, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hMM, smul_mulVec,
    one_mulVec, dotProduct_smul] at htr
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← htr, smul_eq_mul, star_inv₀,
    mul_inv, mul_comm (star s)⁻¹]

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **The cup of a product and a unit has the coordinates `M₀^* e₀` on the tensor points** of points, when the
products of two points lie in their span. -/
theorem cup_coord_eq {d : MonoidalDagger Q} {V : Q} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)} {μ : V ⊗ V ⟶ V}
    {M₀ : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hμP : ∀ a b, tensorPt (u a) (u b) ≫ μ ≫ pointsProj d u = tensorPt (u a) (u b) ≫ μ)
    (hM₀ : ∀ n a b, tensorPt (u a) (u b) ≫ μ ≫ d.adjoint (u n) = M₀ n (a, b) • 𝟙 _)
    {η : 𝟙_ Q ⟶ V} {e₀ : Fin k → ℂ} (he₀ : ∀ n, η ≫ d.adjoint (u n) = e₀ n • 𝟙 _) (a b : Fin k) :
    (η ≫ d.adjoint μ) ≫ d.adjoint (tensorPt (u a) (u b)) = cupCoord M₀ e₀ a b • 𝟙 _ := by
  have hpt : tensorPt (u a) (u b) ≫ μ = coordPt u (fun n => M₀ n (a, b)) :=
    eq_coordPt d u _ _ (by rw [Category.assoc, hμP]) (fun n => by rw [Category.assoc, hM₀])
  rw [Category.assoc, ← d.adjoint_comp, hpt, coordPt_apply, adjoint_sum_smul, Preadditive.comp_sum]
  simp_rw [Linear.comp_smul, he₀, smul_smul]
  rw [← Finset.sum_smul]
  rfl

/-- **The cup of a neutral product and unit has the coordinates `M₀^* e₀`** (Lemma 17.19): for orthonormal points
resolving `P` with `(P ⊗ 1) μ P = (P ⊗ P) μ`, the products of two points lie in their span. -/
theorem neutral_cup_coord {d : MonoidalDagger Q} {V : Q} {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ V)}
    (horth : ∀ i j, u j ≫ d.adjoint (u i) = if i = j then 𝟙 _ else 0) {P : V ⟶ V} (hP : pointsProj d u = P)
    {μ : V ⊗ V ⟶ V} (hgr : (P ▷ V) ≫ μ ≫ P = (P ⊗ₘ P) ≫ μ) {M₀ : Matrix (Fin k) (Fin k × Fin k) ℂ}
    (hM₀ : ∀ n a b, tensorPt (u a) (u b) ≫ μ ≫ d.adjoint (u n) = M₀ n (a, b) • 𝟙 _)
    {η : 𝟙_ Q ⟶ V} {e₀ : Fin k → ℂ} (he₀ : ∀ n, η ≫ d.adjoint (u n) = e₀ n • 𝟙 _) (a b : Fin k) :
    (η ≫ d.adjoint μ) ≫ d.adjoint (tensorPt (u a) (u b)) = cupCoord M₀ e₀ a b • 𝟙 _ := by
  have hPP : P ≫ P = P := hP ▸ pointsProj_idem horth
  have huP : ∀ n, u n ≫ P = u n := fun n => hP ▸ point_comp_pointsProj horth n
  have hgr0 : (P ⊗ₘ P) ≫ μ ≫ P = (P ⊗ₘ P) ≫ μ :=
    calc (P ⊗ₘ P) ≫ μ ≫ P = ((P ⊗ₘ P) ≫ μ) ≫ P := (Category.assoc _ _ _).symm
      _ = ((P ▷ V) ≫ μ ≫ P) ≫ P := by rw [hgr]
      _ = (P ▷ V) ≫ μ ≫ P := by simp only [Category.assoc, hPP]
      _ = (P ⊗ₘ P) ≫ μ := hgr
  have hxP : ∀ a b, tensorPt (u a) (u b) ≫ μ ≫ pointsProj d u = tensorPt (u a) (u b) ≫ μ := fun a b =>
    calc tensorPt (u a) (u b) ≫ μ ≫ pointsProj d u = tensorPt (u a ≫ P) (u b ≫ P) ≫ μ ≫ P := by
          rw [huP, huP, hP]
      _ = tensorPt (u a) (u b) ≫ (P ⊗ₘ P) ≫ μ ≫ P := by rw [tensorPt_tensorHom_assoc]
      _ = tensorPt (u a) (u b) ≫ (P ⊗ₘ P) ≫ μ := by rw [hgr0]
      _ = tensorPt (u a) (u b) ≫ μ := by rw [tensorPt_tensorHom_assoc, huP, huP]
  exact cup_coord_eq hxP hM₀ he₀ a b

end SymPlGH.Evaluation.Symmetric
