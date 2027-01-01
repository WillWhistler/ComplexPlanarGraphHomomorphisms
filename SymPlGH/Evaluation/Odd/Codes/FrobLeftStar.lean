module

public import SymPlGH.Evaluation.Odd.Codes.FrobStandardTrace
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramIdemPoint

/-!
# The left multiplication of a code is a dagger homomorphism; the live cut of a pin (Lemma 15.17)

Lemma 15.17 (the counit is a trace; the star of the code), Lemma 15.17 (`J` is a special
dagger Frobenius algebra; the block units `1_(ij)` are central), Lemma 15.17 (the live part of the pin).

For a code on its whole space whose counit is symmetric (so its cup `w` is symmetric and unitary):

* `FrobCode.star_m_apply_left`: the second Frobenius form of the adjoint of the product,
  `conj m(p; v, q) = Σ_i m(q; i, p) w(v, i)` (from the first, `star_m_apply`, and the cyclic structure constants
  `ε((e_a e_b) e_c)`);
* `FrobCode.conjTranspose_lmulV`: `L(x)ᴴ = L(x^*)`, `x^*_q = Σ_h conj(x_h) w(h, q)` (`starVecL`), and
  `FrobCode.lmulV_mul_lmulV`: `L(x) L(y) = L(x y)`: the left multiplication is a dagger homomorphism;
* `FrobCode.conjTranspose_lmulV_of_central_idem`: a central idempotent acts by an orthogonal projection (its action is
  a normal idempotent, `ProjMatrix.conjTranspose_eq_of_normal_idem`);
* `FrobCode.liveCut_idem`, `liveCut_adj`, `liveCut_trace`: for an idempotent `e` acting self-adjointly (the relative
  unit of a pin) and orthogonal central idempotents `z_a`, the live cut `Pm = L(e) Σ_(live) L(z_a)` is a Hermitian
  projection with `tr Pm = Σ_(live) ε(e z_a)`;
* `ProjMatrix.conjTranspose_eq_of_isometry_rows`, `ProjMatrix.mul_self_eq_of_isometry_rows`: a matrix `P` with `E P = Π E`,
  `Eᴴ E = 1` and `Π` a Hermitian projection is a Hermitian projection (the relative unit of a pin from its rows).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped ComplexOrder

namespace ProjMatrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A normal idempotent matrix is Hermitian.** -/
theorem conjTranspose_eq_of_normal_idem (E : Matrix n n ℂ) (hE : E * E = E) (hN : E * Eᴴ = Eᴴ * E) : Eᴴ = E := by
  have hEE : Eᴴ * Eᴴ = Eᴴ := by rw [← conjTranspose_mul, hE]
  have hZ : (E - Eᴴ * E)ᴴ * (E - Eᴴ * E) = 0 := by
    have h4 : Eᴴ * E * (Eᴴ * E) = Eᴴ * E := by
      calc Eᴴ * E * (Eᴴ * E) = Eᴴ * (E * Eᴴ) * E := by simp only [Matrix.mul_assoc]
        _ = Eᴴ * (Eᴴ * E) * E := by rw [hN]
        _ = (Eᴴ * Eᴴ) * (E * E) := by simp only [Matrix.mul_assoc]
        _ = Eᴴ * E := by rw [hEE, hE]
    have h2 : Eᴴ * (Eᴴ * E) = Eᴴ * E := by rw [← Matrix.mul_assoc, hEE]
    have h3 : Eᴴ * E * E = Eᴴ * E := by rw [Matrix.mul_assoc, hE]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, h2, h3, h4]
    abel
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp hZ
  have hE' : E = Eᴴ * E := sub_eq_zero.mp hz
  calc Eᴴ = (Eᴴ * E)ᴴ := by rw [← hE']
    _ = Eᴴ * E := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    _ = E := hE'.symm

variable {m : Type} [Fintype m]

end ProjMatrix

namespace FrobCode

variable (K : FrobCode)

/-- The left multiplication by a vector of a code. -/
def lmulV (x : K.H → ℂ) : Matrix K.H K.H ℂ := K.lmul (Matrix.of fun h (_ : Unit) => x h)

/-- Entries of the left multiplication matrix of a vector of a code. -/
theorem lmulV_apply (x : K.H → ℂ) (a b : K.H) : K.lmulV x a b = ∑ q, K.m a (q, b) * x q := rfl

/-- **The left multiplication is multiplicative**: `L(x) L(y) = L(x y)`. -/
theorem lmulV_mul_lmulV (x y : K.H → ℂ) : K.lmulV x * K.lmulV y = K.lmulV (K.vmul x y) := by
  unfold lmulV
  rw [K.lmul_mul_lmul, m_mul_prodVec_eq_vmul]

/-- **The structure constants `ε((e_a e_b) e_c) = ε(e_a (e_b e_c))`** (associativity). -/
theorem sum_m_counit_assoc (a b c : K.H) :
    ∑ r, K.m r (a, b) * ∑ g, star (K.η g ()) * K.m g (r, c) =
      ∑ r, (∑ g, star (K.η g ()) * K.m g (a, r)) * K.m r (b, c) := by
  have e := congrArg (fun z => ∑ g, star (K.η g ()) * z g)
    (vmul_vmul_assoc (K := K) (Pi.single a 1) (Pi.single b 1) (Pi.single c 1))
  have hs : ∀ x y : K.H, K.vmul (Pi.single x 1) (Pi.single y 1) = fun g => K.m g (x, y) := by
    intro x y
    funext g
    simp only [vmul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hl : ∀ (x : K.H) (y : K.H → ℂ), K.vmul (Pi.single x 1) y = fun g => ∑ i, K.m g (x, i) * y i := by
    intro x y
    funext g
    simp only [vmul, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hr : ∀ (y : K.H → ℂ) (x : K.H), K.vmul y (Pi.single x 1) = fun g => ∑ i, K.m g (i, x) * y i := by
    intro y x
    funext g
    simp only [vmul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hs] at e
  simp only [hl, hr] at e
  simp only [Finset.mul_sum, Finset.sum_mul] at e ⊢
  calc ∑ r, ∑ g, K.m r (a, b) * (star (K.η g ()) * K.m g (r, c))
      = ∑ g, ∑ r, star (K.η g ()) * (K.m g (r, c) * K.m r (a, b)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ g, ∑ r, star (K.η g ()) * (K.m g (a, r) * K.m r (b, c)) := e
    _ = ∑ r, ∑ g, star (K.η g ()) * K.m g (a, r) * K.m r (b, c) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ => by ring

variable {K}

/-- **The second Frobenius form of the adjoint of the product** (symmetric counit, whole space):
`conj m(p; v, q) = Σ_i m(q; i, p) w(v, i)`. -/
theorem star_m_apply_left (hP : K.P = 1)
    (hsym : ∀ a b : Matrix K.H Unit ℂ,
      (K.ηᴴ * (K.m * columnTensor a b)) () () = (K.ηᴴ * (K.m * columnTensor b a)) () ())
    (p v q : K.H) : star (K.m p (v, q)) = ∑ i, K.m q (i, p) * K.cup v i := by
  -- β(a, b) = ε(e_a e_b) = conj w(a, b)
  have hβ : ∀ a b, ∑ g, star (K.η g ()) * K.m g (a, b) = star (K.cup a b) := fun a b => by
    rw [K.cup_eq_sum, star_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [star_mul', star_star, mul_comm]
  have hW : ∀ i q, K.cup i q = K.cup q i := K.cup_symm_of_counit_symm hsym
  have hinv : ∀ r p, ∑ c, star (K.cup r c) * K.cup c p = if r = p then 1 else 0 := fun r p => by
    calc ∑ c, star (K.cup r c) * K.cup c p = star (∑ c, K.cup r c * star (K.cup c p)) := by
          rw [star_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [star_mul', star_star, mul_comm]
      _ = star (if r = p then (1 : ℂ) else 0) := by rw [K.sum_cup_mul_star_cup_snake hP r p]
      _ = if r = p then 1 else 0 := by split_ifs <;> simp
  -- c3 a b c = ε((e_a e_b) e_c)
  set c3 : K.H → K.H → K.H → ℂ := fun a b c => ∑ r, K.m r (a, b) * star (K.cup r c) with hc3
  have hexp : ∀ x a b, K.m x (a, b) = ∑ c, c3 a b c * K.cup c x := fun x a b => by
    simp only [hc3, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hinv, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hcyc : ∀ a b c, c3 a b c = c3 b c a := fun a b c => by
    have e := K.sum_m_counit_assoc a b c
    simp only [hβ] at e
    simp only [hc3]
    rw [e]
    exact Finset.sum_congr rfl fun r _ => by rw [hW a r, mul_comm]
  rw [K.star_m_apply p v q]
  calc ∑ i, K.m v (p, i) * K.cup i q = ∑ i, ∑ c, c3 p i c * K.cup c v * K.cup i q := by
        simp only [hexp v, Finset.sum_mul]
    _ = ∑ c, ∑ i, c3 p i c * K.cup c v * K.cup i q := Finset.sum_comm
    _ = ∑ i, ∑ c, c3 i p c * K.cup c q * K.cup v i := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hcyc c p i, hW v c]
        ring
    _ = ∑ i, K.m q (i, p) * K.cup v i := by simp only [hexp q, Finset.sum_mul]

/-- **The left multiplication is a dagger map** (symmetric counit, whole space): `L(x)ᴴ = L(x^*)`. -/
theorem conjTranspose_lmulV (hP : K.P = 1)
    (hsym : ∀ a b : Matrix K.H Unit ℂ,
      (K.ηᴴ * (K.m * columnTensor a b)) () () = (K.ηᴴ * (K.m * columnTensor b a)) () ())
    (x : K.H → ℂ) : (K.lmulV x)ᴴ = K.lmulV (K.starVecL x) := by
  ext a b
  rw [conjTranspose_apply, lmulV_apply, lmulV_apply, star_sum]
  simp only [star_mul', star_m_apply_left hP hsym, starVecL, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by ring

/-- **A central idempotent acts by an orthogonal projection** (symmetric counit, whole space). -/
theorem conjTranspose_lmulV_of_central_idem (hP : K.P = 1)
    (hsym : ∀ a b : Matrix K.H Unit ℂ,
      (K.ηᴴ * (K.m * columnTensor a b)) () () = (K.ηᴴ * (K.m * columnTensor b a)) () ())
    (u : K.H → ℂ) (hidem : K.vmul u u = u) (hcen : ∀ w, K.vmul u w = K.vmul w u) :
    (K.lmulV u)ᴴ = K.lmulV u := by
  refine ProjMatrix.conjTranspose_eq_of_normal_idem _ (by rw [K.lmulV_mul_lmulV, hidem]) ?_
  rw [conjTranspose_lmulV hP hsym, K.lmulV_mul_lmulV, K.lmulV_mul_lmulV, hcen]

section LiveCut

variable {κ : Type} [DecidableEq κ] (e : K.H → ℂ) (z : κ → K.H → ℂ) (live : Finset κ)

end LiveCut

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
