module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Codes.FrobCupSymm

/-!
# The dagger law of a unital multiplicative action from its norm (Lemmas 13.19 and 15.17)

Lemma 13.19 (natural dagger actions by slices), Lemma 15.17.

For a code on its whole space whose unit has squared norm its dimension, slices `θ_h` that multiply by the product of
the code and satisfy the unit law satisfy the dagger law `θ_hᴴ = Σ_c cup(h, c) θ_c` as soon as their squared
Hilbert-Schmidt norms add up to the trace of the identity (`FrobCode.dagger_of_trace`). Specialness gives
`Σ_h θ_h T_h = 1` for `T_h = Σ_c cup(h, c) θ_c` (`FrobCode.sum_cup_mul_m`), the cup is unitary, so
`Σ_h T_hᴴ T_h = Σ_c θ_cᴴ θ_c`, and the norms of the differences `θ_hᴴ - T_h` add up to zero. No copy basis is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker ComplexOrder

namespace FrobCode

variable (K : FrobCode)

/-- A triple finite sum may be rotated. -/
theorem sum_rot3 {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- **The product of the vectors of a code with their cups is the unit** (specialness `m mᴴ = P`):
`Σ_(h, c) cup(h, c) m(g | h, c) = η_g` for a code on its whole space. -/
theorem sum_cup_mul_m (hP : K.P = 1) (g : K.H) : ∑ h, ∑ c, K.cup h c * K.m g (h, c) = K.η g () := by
  have e : (K.m * K.mᴴ * K.η) g () = K.η g () := by rw [K.frob.special, hP, Matrix.one_mul]
  rw [← e]
  calc ∑ h, ∑ c, K.cup h c * K.m g (h, c)
      = ∑ h, ∑ c, ∑ g', (K.m g (h, c) * star (K.m g' (h, c))) * K.η g' () := by
        simp only [cup_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g' _ => by
          ring
    _ = ∑ g', (∑ h, ∑ c, K.m g (h, c) * star (K.m g' (h, c))) * K.η g' () := by
        rw [sum_rot3]
        simp only [Finset.sum_mul]
    _ = _ := by
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply]

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The dagger law of a unital multiplicative action from its norm** (Lemmas 13.19 and 15.17): for a code on its
whole space whose unit has squared norm its dimension, slices that multiply by the product of the code, satisfy the
unit law and whose squared Hilbert-Schmidt norms add up to the trace of the identity satisfy the dagger law. -/
theorem dagger_of_trace (hP : K.P = 1) (hη : (K.ηᴴ * K.η) () () = Fintype.card K.H) (θ : K.H → Matrix n n ℂ)
    (hmul : ∀ h h', θ h * θ h' = ∑ g, K.m g (h, h') • θ g) (hunit : ∑ h, K.η h () • θ h = 1)
    (htr : ∑ h, ((θ h)ᴴ * θ h).trace = (1 : Matrix n n ℂ).trace) (h : K.H) :
    (θ h)ᴴ = ∑ c, K.cup h c • θ c := by
  set T : K.H → Matrix n n ℂ := fun h => ∑ c, K.cup h c • θ c with hT
  have F1 : ∑ h, θ h * T h = 1 := by
    have e : ∀ h, θ h * T h = ∑ c, ∑ g, (K.cup h c * K.m g (h, c)) • θ g := fun h => by
      simp only [hT, Matrix.mul_sum, Matrix.mul_smul, hmul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun h _ => e h, sum_rot3]
    simp only [← Finset.sum_smul, K.sum_cup_mul_m hP]
    exact hunit
  have G : ∑ h, (T h)ᴴ * T h = ∑ c, (θ c)ᴴ * θ c := by
    have e : ∀ h, (T h)ᴴ * T h = ∑ c', ∑ c, (K.cup h c' * star (K.cup h c)) • ((θ c)ᴴ * θ c') := fun h => by
      simp only [hT, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun h _ => e h, sum_rot3, sum_rot3]
    simp only [← Finset.sum_smul, K.sum_cup_mul_star_cup_of_unit_norm hP hη, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  set Dg : Matrix (K.H × n) n ℂ := Matrix.of fun p j => ((θ p.1)ᴴ - T p.1) p.2 j with hDg
  have hDD : Dgᴴ * Dg = ∑ h, ((θ h)ᴴ - T h)ᴴ * ((θ h)ᴴ - T h) := by
    ext i k
    simp only [hDg, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, Matrix.of_apply, Matrix.sum_apply]
  have e2 : ∑ h, (T h)ᴴ * (θ h)ᴴ = 1 := by
    rw [← conjTranspose_one, ← F1, conjTranspose_sum]
    exact Finset.sum_congr rfl fun h _ => (conjTranspose_mul _ _).symm
  have t1 : ∑ h, (θ h * (θ h)ᴴ).trace = (1 : Matrix n n ℂ).trace := by
    rw [← htr]
    exact Finset.sum_congr rfl fun h _ => Matrix.trace_mul_comm _ _
  have t2 : ∑ h, (θ h * T h).trace = (1 : Matrix n n ℂ).trace := by rw [← Matrix.trace_sum, F1]
  have t3 : ∑ h, ((T h)ᴴ * (θ h)ᴴ).trace = (1 : Matrix n n ℂ).trace := by rw [← Matrix.trace_sum, e2]
  have t4 : ∑ h, ((T h)ᴴ * T h).trace = (1 : Matrix n n ℂ).trace := by
    rw [← Matrix.trace_sum, G, Matrix.trace_sum, htr]
  have hz : (Dgᴴ * Dg).trace = 0 := by
    rw [hDD, Matrix.trace_sum]
    have e : ∀ h, ((θ h)ᴴ - T h)ᴴ * ((θ h)ᴴ - T h) =
        θ h * (θ h)ᴴ - θ h * T h - (T h)ᴴ * (θ h)ᴴ + (T h)ᴴ * T h := fun h => by
      rw [conjTranspose_sub, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    simp only [e, Matrix.trace_add, Matrix.trace_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, t1, t2, t3, t4]
    ring
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  ext i j
  have := congrFun (congrFun h0 (h, i)) j
  simp only [hDg, Matrix.of_apply, Matrix.zero_apply, Matrix.sub_apply] at this
  rw [sub_eq_zero] at this
  exact this

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
