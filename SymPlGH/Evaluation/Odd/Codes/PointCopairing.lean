module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodePointBasis

/-!
# The copairing of a commutative code in its points, and sums over the coordinates read in the points
# See Lemmas 13.19 and 15.17.

Lemmas 13.19 and 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre).

In a point basis `v_t = U(·, t)` of a code (`FrobCode.PointBasis`), the product is `m(v_t ⊗ v_t′) = [t = t′] v_t`,
so the coproduct of the unit is `m^* η = Σ_t v_t ⊗ v_t` (`FrobCode.PointBasis.copairing`): the copy of the centre is
a sum over the points. A sum `Σ_z R_z ⊗ S_zᴴ` over the coordinates, `R` linear and `Sᴴ` conjugate-linear in the
coordinate vector, is the same sum over the points (`sum_kron_conjTranspose_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

namespace FrobCode.PointBasis

variable {K : FrobCode} (B : K.PointBasis)

/-- **The copairing in the points**: `(m^* η)(h, h′) = Σ_t U(h, t) U(h′, t)`. -/
theorem copairing (h h' : K.H) : (K.mᴴ * K.η) (h, h') () = ∑ t, B.U h t * B.U h' t := by
  let D : Matrix (Fin B.k) (Fin B.k × Fin B.k) ℂ := Matrix.of fun s p => if s = p.1 ∧ p.1 = p.2 then 1 else 0
  have hU : (B.U ⊗ₖ B.U) * (B.U ⊗ₖ B.U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, B.coiso, Matrix.one_kronecker_one]
  have hmD : K.m * (B.U ⊗ₖ B.U) = B.U * D := by
    ext g p
    obtain ⟨t, t'⟩ := p
    have e := B.mul t t' g
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply]
    rw [e, Matrix.mul_apply]
    by_cases ht : t = t'
    · subst ht
      simp [D]
    · simp [D, ht]
  have hm : K.m = B.U * D * (B.U ⊗ₖ B.U)ᴴ := by
    rw [← hmD, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hη : K.η = B.U * Matrix.of fun (_ : Fin B.k) (_ : Unit) => (1 : ℂ) := by
    ext g u
    rw [Matrix.mul_apply, ← B.sum g]
    simp
  have hUη : B.Uᴴ * K.η = Matrix.of fun (_ : Fin B.k) (_ : Unit) => (1 : ℂ) := by
    rw [hη, ← Matrix.mul_assoc, B.iso, Matrix.one_mul]
  have e : K.mᴴ * K.η = (B.U ⊗ₖ B.U) * (Dᴴ * Matrix.of fun (_ : Fin B.k) (_ : Unit) => (1 : ℂ)) := by
    rw [hm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc, hUη]
  rw [e, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single t]
  · simp [D, Matrix.mul_apply]
  · intro t' _ ht'
    simp [D, Matrix.mul_apply, Ne.symm ht']
  · simp

/-- **A vector read by one point** (the form of `FrobCode.placeScalar_one_point`): if `Σ_h U(h, t) μ_h` is `1` at the
point `w` and `0` at every other point, then `μ_h = conj(U(h, w))`. -/
theorem coord_of_one_point (μ : K.H → ℂ) (w : Fin B.k) (hw1 : ∑ h, B.U h w * μ h = 1)
    (hw0 : ∀ t, t ≠ w → ∑ h, B.U h t * μ h = 0) (h : K.H) : μ h = star (B.U h w) := by
  have e : μ h = ∑ t, star (B.U h t) * ∑ h', B.U h' t * μ h' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ h', ∑ t, star (B.U h t) * (B.U h' t * μ h') = (if h = h' then 1 else 0) * μ h' := fun h' => by
      rw [← B.coord h h', Finset.sum_mul]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_congr rfl fun h' _ => this h']
    simp
  rw [e, Finset.sum_eq_single w (fun t _ ht => by rw [hw0 t ht, mul_zero]) (by simp), hw1, mul_one]

/-- **The copairing contracted with a vector read by one point**: `Σ_h′ (m^* η)(h, h′) μ_h′ = U(h, w)`. -/
theorem copairing_contract_of_one_point (μ : K.H → ℂ) (w : Fin B.k) (hw1 : ∑ h, B.U h w * μ h = 1)
    (hw0 : ∀ t, t ≠ w → ∑ h, B.U h t * μ h = 0) (h : K.H) :
    ∑ h', (K.mᴴ * K.η) (h, h') () * μ h' = B.U h w := by
  simp only [B.copairing, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ t, ∑ h', B.U h t * B.U h' t * μ h' = B.U h t * ∑ h', B.U h' t * μ h' := fun t => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h' _ => by ring
  rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_eq_single w
    (fun t _ ht => by rw [hw0 t ht, mul_zero]) (by simp), hw1, mul_one]

end FrobCode.PointBasis

/-- **A sum over the coordinates read in the points**: for a unitary change `U` (`U Uᴴ = 1`),
`Σ_z R_z ⊗ S_zᴴ = Σ_t (Σ_z U(z, t) R_z) ⊗ (Σ_z U(z, t) S_z)ᴴ`. -/
theorem sum_kron_conjTranspose_points {H A B C : Type} [Fintype H] [DecidableEq H] [Fintype A] [Fintype B]
    [Fintype C] {k : ℕ} (U : Matrix H (Fin k) ℂ) (coiso : U * Uᴴ = 1) (R : H → Matrix A A ℂ)
    (S : H → Matrix B C ℂ) :
    ∑ z, R z ⊗ₖ (S z)ᴴ = ∑ t, (∑ z, U z t • R z) ⊗ₖ (∑ z, U z t • S z)ᴴ := by
  have hres : ∀ a h, ∑ t, U a t * star (U h t) = if a = h then 1 else 0 := fun a h => by
    have e := congrFun (congrFun coiso a) h
    simpa [Matrix.mul_apply, Matrix.one_apply] using e
  ext p q
  obtain ⟨a, c⟩ := p
  obtain ⟨a', b⟩ := q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  symm
  calc ∑ t, ∑ z', ∑ z, U z t * R z a a' * (star (U z' t) * star (S z' b c))
      = ∑ z', ∑ z, ∑ t, U z t * R z a a' * (star (U z' t) * star (S z' b c)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z' _ => Finset.sum_comm
    _ = ∑ z, ∑ z', ∑ t, U z t * R z a a' * (star (U z' t) * star (S z' b c)) := Finset.sum_comm
    _ = ∑ z, ∑ z', (if z = z' then 1 else 0) * (R z a a' * star (S z' b c)) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
        rw [← hres z z', Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ z, R z a a' * star (S z b c) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp
