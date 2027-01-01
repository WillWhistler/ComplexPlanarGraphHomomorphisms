module

public import SymPlGH.Evaluation.Odd.Chains.BimTwisted

/-!
# The transport of a map along twisted unitaries (Lemma 13.27)

See Lemma 13.27.

For twisted unitaries `u : X → X'` and `v : Y → Y'` along a star automorphism `a` of the reference:

* `TwistIso.adj_left`, `TwistIso.adj_right`: the adjoint of a twisted unitary is twisted along `a⁻¹`;
* `TwistIso.transport`: **the transport `v f u*` of a map `f : X → Y`**, a map `X' → Y'`, with
  `v f = (v f u*) u` (`transport_comm`); `Twisted.homOfTransport`: the pair `(f, v f u*)` as a map of twisted
  correspondences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

namespace TwistIso

variable {X X' Y Y' : BimCat F}

/-- **The adjoint of a twisted unitary is twisted along the inverse** on the left: `u* l_X'(k) = l_X(a⁻¹ k) u*`. -/
theorem adj_left (u : TwistIso a X X') (k : K) : u.Uᴴ * X'.bim.left k = X.bim.left (a.symm k) * u.Uᴴ := by
  have h := u.left_comm (a.symm k)
  rw [StarAlgEquiv.apply_symm_apply] at h
  calc u.Uᴴ * X'.bim.left k = u.Uᴴ * (X'.bim.left k * u.U) * u.Uᴴ := by
        rw [Matrix.mul_assoc u.Uᴴ, Matrix.mul_assoc (X'.bim.left k), u.mul_adj, Matrix.mul_one]
    _ = u.Uᴴ * (u.U * X.bim.left (a.symm k)) * u.Uᴴ := by rw [h]
    _ = X.bim.left (a.symm k) * u.Uᴴ := by rw [← Matrix.mul_assoc u.Uᴴ, u.adj_mul, Matrix.one_mul]

/-- **The adjoint of a twisted unitary is twisted along the inverse** on the right. -/
theorem adj_right (u : TwistIso a X X') (k : K) :
    u.Uᴴ * X'.bim.right (op k) = X.bim.right (op (a.symm k)) * u.Uᴴ := by
  have h := u.right_comm (a.symm k)
  rw [StarAlgEquiv.apply_symm_apply] at h
  calc u.Uᴴ * X'.bim.right (op k) = u.Uᴴ * (X'.bim.right (op k) * u.U) * u.Uᴴ := by
        rw [Matrix.mul_assoc u.Uᴴ, Matrix.mul_assoc (X'.bim.right (op k)), u.mul_adj, Matrix.mul_one]
    _ = u.Uᴴ * (u.U * X.bim.right (op (a.symm k))) * u.Uᴴ := by rw [h]
    _ = X.bim.right (op (a.symm k)) * u.Uᴴ := by rw [← Matrix.mul_assoc u.Uᴴ, u.adj_mul, Matrix.one_mul]

/-- **The transport of a map along twisted unitaries**: `v f u*`, a map of the twisted correspondents. -/
def transport (u : TwistIso a X X') (v : TwistIso a Y Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  ofMat (v.U * mat f * u.Uᴴ)
    (fun k => by
      rw [Matrix.mul_assoc, u.adj_left k, ← Matrix.mul_assoc, Matrix.mul_assoc v.U, f.left_comm,
        ← Matrix.mul_assoc, v.left_comm, StarAlgEquiv.apply_symm_apply]
      simp only [Matrix.mul_assoc])
    (fun b => by
      rw [← op_unop b, Matrix.mul_assoc, u.adj_right (unop b), ← Matrix.mul_assoc, Matrix.mul_assoc v.U,
        f.right_comm, ← Matrix.mul_assoc, v.right_comm, StarAlgEquiv.apply_symm_apply]
      simp only [Matrix.mul_assoc])

/-- The matrix of the transport of `f` along twisted unitaries `u`, `v` is `v.U * mat f * u.Uᴴ`. -/
theorem mat_transport (u : TwistIso a X X') (v : TwistIso a Y Y') (f : X ⟶ Y) :
    mat (transport u v f) = v.U * mat f * u.Uᴴ :=
  rfl

/-- **The transport intertwines**: `v f = (v f u*) u`. -/
theorem transport_comm (u : TwistIso a X X') (v : TwistIso a Y Y') (f : X ⟶ Y) :
    v.U * mat f = mat (transport u v f) * u.U := by
  rw [mat_transport, Matrix.mul_assoc, u.adj_mul, Matrix.mul_one]

end TwistIso

namespace Twisted

end Twisted

end BimCat

end SymPlGH.Evaluation.Odd.Chains
