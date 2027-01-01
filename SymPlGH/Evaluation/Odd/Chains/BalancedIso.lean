module

public import SymPlGH.Evaluation.Odd.Chains.BimTensor

/-!
# A balanced coisometry is an isomorphism out of the balanced product

See Section 43 and Lemma 13.25 (the tensor rule of opened maps). A map `T : M ⊗ N → P` with `T T^* = 1` that is
balanced (`T (r_M(a) ⊗ 1) = T (1 ⊗ l_N(a))`) and whose target has the dimension of the balanced
product has `T^* T = Π`, the balancing projection; then `T E` is a unitary from the balanced product
onto `P` (`BimCat.isoOfCoisometry`), an isomorphism of bimodules when `T` carries the outer actions.

* `RefBimodule.trace_balancing`: `Tr Π = ∑_i Tr r_M(b_i) Tr l_N(b_i)`;
* `RefBimodule.trace_balancing_of_free`: if `Tr r_M(x) = c τ(x)` for every `x` (`M` free of rank `c` as a
  right module), then `Tr Π = c dim N`;
* `RefBimodule.BalancedCoords.d_eq_trace`: the dimension of the balanced product is `Tr Π`;
* `RefBimodule.coisometry_balancing`: `T^* T = Π`. The difference `Π - T^* T` is an orthogonal
  projection (`T Π = T` by the universal property) of trace zero, hence zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix MulOpposite
open scoped Kronecker ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefBimodule

variable (M N : RefBimodule K)

/-- The trace of the balancing projection of `M ⊗ N` is the sum over the separability idempotent of
    the products of the traces of the right action on `M` and the left action on `N`. -/
theorem trace_balancing (e : Separability K) :
    (M.balancing N e).trace = ∑ i, (M.right (op (e.x i))).trace * (N.left (e.y i)).trace := by
  rw [balancing, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => Matrix.trace_kronecker _ _

/-- **The trace of the balancing projection when `M` is free as a right module.** -/
theorem trace_balancing_of_free (F : RefFrobenius K) (c : ℂ)
    (h : ∀ x, (M.right (op x)).trace = c * F.τ x) :
    (M.balancing N F.toSeparability).trace = c * Fintype.card N.ι := by
  rw [trace_balancing]
  have e1 : ∑ i, (M.right (op (F.toSeparability.x i))).trace * (N.left (F.toSeparability.y i)).trace =
      c * (N.left (∑ i, F.τ (F.b i * 1) • F.b i)).trace := by
    rw [map_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (M.right (op (F.b i))).trace * (N.left (F.b i)).trace = _
    rw [h, map_smul, Matrix.trace_smul, mul_one, smul_eq_mul]
    ring
  rw [e1, F.expand, map_one, Matrix.trace_one]

namespace BalancedCoords

variable {M N} {e : Separability K} (B : M.BalancedCoords N e)

/-- The dimension of the balanced product equals the trace of its balancing projection. -/
theorem d_eq_trace : (B.d : ℂ) = (M.balancing N e).trace := by
  rw [← B.range, Matrix.trace_mul_comm, B.iso, Matrix.trace_one, Fintype.card_fin]

end BalancedCoords

/-- **A balanced coisometry onto a space of the dimension of the balanced product is the balancing
projection**: `T^* T = Pb`. -/
theorem coisometry_balancing (e : Separability K) {V : Type} [Fintype V] [DecidableEq V]
    (T : Matrix V (M.ι × N.ι) ℂ) (hT : T * Tᴴ = 1)
    (hbal : ∀ a, T * (M.right (op a) ⊗ₖ (1 : Matrix N.ι N.ι ℂ)) = T * ((1 : Matrix M.ι M.ι ℂ) ⊗ₖ N.left a))
    (hcard : (Fintype.card V : ℂ) = (M.balancing N e).trace) :
    Tᴴ * T = M.balancing N e := by
  set Pb := M.balancing N e with hPb
  have hTPb : T * Pb = T := M.mul_balancing_of_balanced N e T hbal
  have hPbh : Pbᴴ = Pb := M.balancing_conjTranspose N e
  have hPb2 : Pb * Pb = Pb := M.balancing_idem N e
  have hPPb : Tᴴ * T * Pb = Tᴴ * T := by rw [Matrix.mul_assoc, hTPb]
  have hPbP : Pb * (Tᴴ * T) = Tᴴ * T := by
    have := congrArg conjTranspose hPPb
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPbh] at this
  have hP2 : Tᴴ * T * (Tᴴ * T) = Tᴴ * T := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hT, Matrix.one_mul]
  set Q := Pb - Tᴴ * T with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_sub, hPbh, conjTranspose_mul, conjTranspose_conjTranspose]
  have hQ2 : Qᴴ * Q = Q := by
    rw [hQh, hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPb2, hPbP, hPPb, hP2]
    abel
  have htr : Q.trace = 0 := by
    rw [hQ, Matrix.trace_sub, ← hcard, Matrix.trace_mul_comm, hT, Matrix.trace_one, sub_self]
  have h0 : Q = 0 := by
    rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hQ2, htr]
  exact (sub_eq_zero.mp h0).symm

end RefBimodule

namespace BimCat

variable {F : RefFrobenius K}

section Iso

variable (M N P : BimCat F) (T : Matrix P.bim.ι (M.bim.ι × N.bim.ι) ℂ)
  (hbal : ∀ a, T * (M.bim.right (op a) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) =
    T * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.left a))
  (hl : ∀ a, T * (M.bim.left a ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = P.bim.left a * T)
  (hr : ∀ b, T * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right b) = P.bim.right b * T)

/-- The map `T E` out of the balanced product, for a balanced `T` carrying the outer actions. -/
def homOfBalanced : tensorObj M N ⟶ P :=
  have hTP : T * M.bim.balancing N.bim F.toSeparability = T :=
    M.bim.mul_balancing_of_balanced N.bim F.toSeparability T hbal
  have hEE : (bc M N).E * (bc M N).Eᴴ = M.bim.balancing N.bim F.toSeparability := (bc M N).range
  ⟨T * (bc M N).E,
    fun a => by
      change T * (bc M N).E * ((bc M N).Eᴴ * (M.bim.left a ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) *
        (bc M N).E) = P.bim.left a * (T * (bc M N).E)
      rw [← Matrix.mul_assoc, Matrix.mul_assoc T, ← Matrix.mul_assoc (bc M N).E, hEE, ← Matrix.mul_assoc,
        hTP, hl, Matrix.mul_assoc],
    fun b => by
      change T * (bc M N).E * ((bc M N).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ N.bim.right b) *
        (bc M N).E) = P.bim.right b * (T * (bc M N).E)
      rw [← Matrix.mul_assoc, Matrix.mul_assoc T, ← Matrix.mul_assoc (bc M N).E, hEE, ← Matrix.mul_assoc,
        hTP, hr, Matrix.mul_assoc]⟩

/-- The matrix of the map out of the balanced product given by a balanced coisometry `T` is `T`
    composed with the embedding of the balanced product. -/
@[simp] theorem mat_homOfBalanced : mat (homOfBalanced M N P T hbal hl hr) = T * (bc M N).E := rfl

/-- **The balanced product is isomorphic to `P` through a balanced coisometry carrying the outer
actions**, by the unitary `T E`, with the adjoint as inverse. -/
def isoOfCoisometry (hT : T * Tᴴ = 1)
    (hcard : (Fintype.card P.bim.ι : ℂ) = (M.bim.balancing N.bim F.toSeparability).trace) :
    tensorObj M N ≅ P where
  hom := homOfBalanced M N P T hbal hl hr
  inv := adj (homOfBalanced M N P T hbal hl hr)
  hom_inv_id := BimHom.ext (by
    change (T * (bc M N).E)ᴴ * (T * (bc M N).E) = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ,
      M.bim.coisometry_balancing N.bim F.toSeparability T hT hbal hcard, (bc M N).balancing_E,
      (bc M N).iso])
  inv_hom_id := BimHom.ext (by
    change T * (bc M N).E * (T * (bc M N).E)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (bc M N).E, (bc M N).range,
      ← Matrix.mul_assoc, M.bim.mul_balancing_of_balanced N.bim F.toSeparability T hbal, hT])

end Iso

end BimCat

end SymPlGH.Evaluation.Odd.Chains
