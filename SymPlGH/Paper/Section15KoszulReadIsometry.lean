module

public import SymPlGH.Paper.Section15Lemma1575KoszulGlue

/-!
# Lemma 15.75 (T2e): the Koszul reading is isometric

A reading `Ξ` of a space `V` of coordinate vectors as matrices is **isometric with the factor `ν`** when
`tr(Ξ(x)ᴴ Ξ(y)) = ν ⟨x, y⟩` on `V` (`ReadIso`). The reading of the algebra of a cut piece, `c Φ⁻¹ J^*` with a unitary
chart `Φ` and an isometry `J`, is isometric with the factor `|c|²`; the Koszul reading of a product is isometric with
the product of the factors (`koszulRead_iso`).

* `parityOpS_conjTranspose_read`: the parity is self-adjoint;
* `ReadIso`, `koszulRead_iso`: **the Koszul reading of isometric readings is isometric**;
* `koszulRead_ptrRight`: the partial trace over the second factor of the Koszul reading is the reading of the
  contraction with the dual of the unit.

Paper: Lemma 15.75 (T2e) and its proof, *the algebra of a string* (the graded tensor product of the algebras
`End(S_i)` with the product inner products).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

/-- The parity operator is self-adjoint. -/
theorem parityOpS_conjTranspose_read {S : Type} [Fintype S] [DecidableEq S] (q : S → ZMod 2) :
    (parityOpS q)ᴴ = parityOpS q := by
  unfold parityOpS
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp [star_pow]

/-- **A reading isometric with the factor `ν`** on a space `V` of coordinate vectors:
`tr(Ξ(x)ᴴ Ξ(y)) = ν ⟨x, y⟩` for `x, y ∈ V`. -/
def ReadIso {X S : Type} [Fintype X] [Fintype S] [DecidableEq S] (V : Submodule ℂ (X → ℂ))
    (Ξ : (X → ℂ) →ₗ[ℂ] Matrix S S ℂ) (ν : ℂ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ((Ξ x)ᴴ * Ξ y).trace = ν * (star x ⬝ᵥ y)

variable {X X₁ X₂ S₁ S₂ : Type} [Fintype X] [DecidableEq X] [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]
  [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]

/-- The trace form of two Kronecker products. -/
theorem trace_kron_form {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A A' : Matrix m m ℂ) (B B' : Matrix n n ℂ) :
    ((A ⊗ₖ B)ᴴ * (A' ⊗ₖ B')).trace = (Aᴴ * A').trace * (Bᴴ * B').trace := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- An even and an odd vector are orthogonal, in either order. -/
theorem dot_odd_even {Y : Type} [Fintype Y] [DecidableEq Y] {p : Y → ZMod 2} {u c : Y → ℂ} (hu : IsHomV p 1 u)
    (hc : IsHomV p 0 c) : star u ⬝ᵥ c = 0 := by
  have h := dot_even_odd hc hu
  have h' : star (star c ⬝ᵥ u) = star u ⬝ᵥ c := by
    simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← h', h, star_zero]

/-- The matrix of an even vector commutes with the parity, that of an odd one anticommutes. -/
theorem read_hom_conj {Y S : Type} [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S] {p : Y → ZMod 2}
    {q : S → ZMod 2} {Ξ : (Y → ℂ) →ₗ[ℂ] Matrix S S ℂ}
    (hp : ∀ c, Ξ (parityOpS p *ᵥ c) = parityOpS q * Ξ c * parityOpS q) {a : ZMod 2} {c : Y → ℂ}
    (hc : IsHomV p a c) : parityOpS q * Ξ c * parityOpS q = zSign a • Ξ c := by
  rw [← hp c, hc, map_smul]

/-- The trace form of an even and an odd matrix vanishes. -/
theorem trace_form_even_odd {S : Type} [Fintype S] [DecidableEq S] {q : S → ZMod 2} {B B' : Matrix S S ℂ}
    (hB : parityOpS q * B * parityOpS q = B) (hB' : parityOpS q * B' * parityOpS q = -B') :
    (Bᴴ * B').trace = 0 := by
  apply trace_odd (q := q)
  have hγ := parityOpS_sq_koszul q
  have hBh : parityOpS q * Bᴴ * parityOpS q = Bᴴ := by
    have := congrArg Matrix.conjTranspose hB
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, parityOpS_conjTranspose_read, ← Matrix.mul_assoc] at this
  calc parityOpS q * (Bᴴ * B') * parityOpS q
      = (parityOpS q * Bᴴ * parityOpS q) * (parityOpS q * B' * parityOpS q) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (parityOpS q) (parityOpS q), hγ, Matrix.one_mul]
    _ = -(Bᴴ * B') := by rw [hBh, hB', Matrix.mul_neg]

/-- The trace form of an odd and an even matrix vanishes. -/
theorem trace_form_odd_even {S : Type} [Fintype S] [DecidableEq S] {q : S → ZMod 2} {B B' : Matrix S S ℂ}
    (hB : parityOpS q * B * parityOpS q = -B) (hB' : parityOpS q * B' * parityOpS q = B') :
    (Bᴴ * B').trace = 0 := by
  have h := trace_form_even_odd hB' hB
  have e : (Bᴴ * B').trace = star (B'ᴴ * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [e, h, star_zero]

/-- The trace form of two tensors under the Koszul reading. -/
theorem koszulRead_form_tens (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
    (Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ) (Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (a a' : X₁ → ℂ) (b b' : X₂ → ℂ) :
    ((koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp a b))ᴴ * koszulRead sp p₂ q₁ Ξ₁ Ξ₂ (tensV sp a' b')).trace =
      ((Ξ₁ a)ᴴ * Ξ₁ a').trace *
        (((Ξ₂ (evV p₂ b))ᴴ * Ξ₂ (evV p₂ b')).trace + ((Ξ₂ (odV p₂ b))ᴴ * Ξ₂ (odV p₂ b')).trace) := by
  rw [koszulRead_tens, koszulRead_tens]
  have hγ := parityOpS_sq_koszul q₁
  have hγh := parityOpS_conjTranspose_read q₁
  have e0 := read_hom_conj hp₂ (evV_isHom p₂ b)
  have e0' := read_hom_conj hp₂ (evV_isHom p₂ b')
  have e1 := read_hom_conj hp₂ (odV_isHom p₂ b)
  have e1' := read_hom_conj hp₂ (odV_isHom p₂ b')
  simp only [zSign, ite_true, one_smul, show (1 : ZMod 2) ≠ 0 from by decide, ite_false, neg_smul] at e0 e0' e1 e1'
  have z01 := trace_form_even_odd e0 e1'
  have z10 := trace_form_odd_even e1 e0'
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add, trace_kron_form, trace_kron_form, trace_kron_form, trace_kron_form,
    z01, z10]
  have h11 : ((Ξ₁ a * parityOpS q₁)ᴴ * (Ξ₁ a' * parityOpS q₁)).trace = ((Ξ₁ a)ᴴ * Ξ₁ a').trace := by
    rw [Matrix.conjTranspose_mul, hγh, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.mul_assoc, hγ, Matrix.mul_one]
  rw [h11]
  ring

/-- **The Koszul reading of two isometric readings is isometric**, with the product of the factors, on the span of
the tensors (the second reading carrying the parity of the coordinates to that of `S₂`, and its space closed under
the even part). -/
theorem koszulRead_iso (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
    {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)} {ν₁ ν₂ : ℂ}
    (h₁ : ReadIso V₁ Ξ₁ ν₁) (h₂ : ReadIso V₂ Ξ₂ ν₂)
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂) :
    ReadIso (tensSpan sp V₁ V₂) (koszulRead sp p₂ q₁ Ξ₁ Ξ₂) (ν₁ * ν₂) := by
  set Ξ := koszulRead sp p₂ q₁ Ξ₁ Ξ₂
  -- the generators
  have hgen : ∀ a ∈ V₁, ∀ b ∈ V₂, ∀ a' ∈ V₁, ∀ b' ∈ V₂,
      ((Ξ (tensV sp a b))ᴴ * Ξ (tensV sp a' b')).trace = ν₁ * ν₂ * (star (tensV sp a b) ⬝ᵥ tensV sp a' b') := by
    intro a ha b hb a' ha' b' hb'
    have hod : ∀ c ∈ V₂, odV p₂ c ∈ V₂ := fun c hc => by rw [odV_eq_sub]; exact V₂.sub_mem hc (hev₂ c hc)
    rw [koszulRead_form_tens sp p₂ q₁ q₂ Ξ₁ Ξ₂ hp₂, h₁ a ha a' ha', h₂ _ (hev₂ b hb) _ (hev₂ b' hb'),
      h₂ _ (hod b hb) _ (hod b' hb'), dot_tensV]
    have hsplit : star b ⬝ᵥ b' = star (evV p₂ b) ⬝ᵥ evV p₂ b' + star (odV p₂ b) ⬝ᵥ odV p₂ b' := by
      conv_lhs => rw [← evV_add_odV p₂ b, ← evV_add_odV p₂ b']
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        dot_even_odd (evV_isHom p₂ b) (odV_isHom p₂ b'), dot_odd_even (odV_isHom p₂ b) (evV_isHom p₂ b')]
      ring
    rw [hsplit]
    ring
  -- extend to the span, first in the second argument, then in the first
  have hright : ∀ a ∈ V₁, ∀ b ∈ V₂, ∀ y ∈ tensSpan sp V₁ V₂,
      ((Ξ (tensV sp a b))ᴴ * Ξ y).trace = ν₁ * ν₂ * (star (tensV sp a b) ⬝ᵥ y) := by
    intro a ha b hb y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      exact hgen a ha b hb a' ha' b' hb'
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, Matrix.mul_add, Matrix.trace_add, hy, hz, dotProduct_add]; ring
    | smul c y _ hy => rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, hy, dotProduct_smul]; simp; ring
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact hright a ha b hb y hy
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, hx, hz, star_add, add_dotProduct]
    ring
  | smul c x _ hx =>
    rw [map_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, hx, star_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring

/-- The partial trace over the second factor of a Kronecker product: `ptr₂(A ⊗ B) = tr(B) A`. -/
theorem ptrRight_kron {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (Matrix.of fun a b => ∑ s, (A ⊗ₖ B) (a, s) (b, s)) = B.trace • A := by
  ext a b
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The partial trace over the second factor of the Koszul reading is the reading of the contraction with the dual
of the unit** (Lemma 15.75 (T2e), *the closure from the right*): when the trace of the second reading on even
coordinate vectors is the inner product with an even vector `u`, the partial trace over `S₂` of `Ξ(v)` is
`Ξ₁(∑_j u(j)^* v(·, j))`, on the span of the tensors. -/
theorem koszulRead_ptrRight (sp : X ≃ X₁ × X₂) (p₂ : X₂ → ZMod 2) (q₁ : S₁ → ZMod 2) (q₂ : S₂ → ZMod 2)
    {Ξ₁ : (X₁ → ℂ) →ₗ[ℂ] Matrix S₁ S₁ ℂ} {Ξ₂ : (X₂ → ℂ) →ₗ[ℂ] Matrix S₂ S₂ ℂ}
    {V₁ : Submodule ℂ (X₁ → ℂ)} {V₂ : Submodule ℂ (X₂ → ℂ)} {u : X₂ → ℂ}
    (hp₂ : ∀ c, Ξ₂ (parityOpS p₂ *ᵥ c) = parityOpS q₂ * Ξ₂ c * parityOpS q₂) (hev₂ : ∀ c ∈ V₂, evV p₂ c ∈ V₂)
    (hu : IsHomV p₂ 0 u)
    (htr : ∀ a ∈ V₂, IsHomV p₂ 0 a → (Ξ₂ a).trace = star u ⬝ᵥ a)
    {v : X → ℂ} (hv : v ∈ tensSpan sp V₁ V₂) :
    (Matrix.of fun a b => ∑ s, koszulRead sp p₂ q₁ Ξ₁ Ξ₂ v (a, s) (b, s)) =
      Ξ₁ (fun i => ∑ j, star (u j) * v (sp.symm (i, j))) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, _, b, hb, rfl⟩ := hv
    have hod : odV p₂ b ∈ V₂ := by rw [odV_eq_sub]; exact V₂.sub_mem hb (hev₂ b hb)
    have e1 := read_hom_conj hp₂ (odV_isHom p₂ b)
    simp only [zSign, show (1 : ZMod 2) ≠ 0 from by decide, ite_false, neg_smul, one_smul] at e1
    have hto : (Ξ₂ (odV p₂ b)).trace = 0 := trace_odd e1
    have hte : (Ξ₂ (evV p₂ b)).trace = star u ⬝ᵥ b := by
      rw [htr _ (hev₂ b hb) (evV_isHom p₂ b)]
      conv_rhs => rw [← evV_add_odV p₂ b]
      rw [dotProduct_add, dot_even_odd hu (odV_isHom p₂ b), add_zero]
    rw [koszulRead_tens]
    have hsplit : (Matrix.of fun x y => ∑ s, (Ξ₁ a ⊗ₖ Ξ₂ (evV p₂ b) + (Ξ₁ a * parityOpS q₁) ⊗ₖ Ξ₂ (odV p₂ b)) (x, s) (y, s)) =
        (Matrix.of fun x y => ∑ s, (Ξ₁ a ⊗ₖ Ξ₂ (evV p₂ b)) (x, s) (y, s)) +
        (Matrix.of fun x y => ∑ s, ((Ξ₁ a * parityOpS q₁) ⊗ₖ Ξ₂ (odV p₂ b)) (x, s) (y, s)) := by
      ext x y; simp [Finset.sum_add_distrib]
    rw [hsplit, ptrRight_kron, ptrRight_kron, hto, hte, zero_smul, add_zero]
    have hfun : (fun i => ∑ j, star (u j) * tensV sp a b (sp.symm (i, j))) = (star u ⬝ᵥ b) • a := by
      funext i
      simp only [tensV, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfun, map_smul]
  | zero =>
    have h0 : (fun i : X₁ => ∑ j, star (u j) * (0 : X → ℂ) (sp.symm (i, j))) = 0 := by funext i; simp
    rw [h0, map_zero, map_zero]; ext; simp
  | add v w _ _ hv hw =>
    rw [map_add]
    have h1 : (Matrix.of fun x y => ∑ s, (koszulRead sp p₂ q₁ Ξ₁ Ξ₂ v + koszulRead sp p₂ q₁ Ξ₁ Ξ₂ w) (x, s) (y, s)) =
        (Matrix.of fun x y => ∑ s, koszulRead sp p₂ q₁ Ξ₁ Ξ₂ v (x, s) (y, s)) +
        (Matrix.of fun x y => ∑ s, koszulRead sp p₂ q₁ Ξ₁ Ξ₂ w (x, s) (y, s)) := by
      ext x y; simp [Finset.sum_add_distrib]
    rw [h1, hv, hw, ← map_add]
    congr 1
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  | smul c v _ hv =>
    rw [map_smul]
    have h1 : (Matrix.of fun x y => ∑ s, (c • koszulRead sp p₂ q₁ Ξ₁ Ξ₂ v) (x, s) (y, s)) =
        c • (Matrix.of fun x y => ∑ s, koszulRead sp p₂ q₁ Ξ₁ Ξ₂ v (x, s) (y, s)) := by
      ext x y; simp [Finset.mul_sum]
    rw [h1, hv, ← map_smul]
    congr 1
    funext i
    simp [Finset.mul_sum, mul_left_comm]

end SymPlGH.Paper.Section15Steps
