module

public import SymPlGH.Evaluation.Odd.Chains.BimLines

/-!
# States of a bimodule from balanced vectors (Lemma 15.17)

See Lemma 15.17.

A vector `v` of a bimodule on which the reference acts alike from both sides (`M.right b v = M.left b v`) is the value
at the unit of a unique state `𝟙 ⟶ M` (`BimCat.balancedState`, `mat_balancedState_unitVec`); a state is determined
by its value at the unit (`BimCat.state_ext_unitVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The state of a balanced vector**: the map from the unit taking the unit of the reference to `v`. -/
def balancedState (M : BimCat F) (v : M.bim.ι → ℂ) (hv : ∀ b : K, M.bim.right (op b) *ᵥ v = M.bim.left b *ᵥ v) :
    𝟙_ (BimCat F) ⟶ M :=
  ⟨(lineMap M ((StarAlgEquiv.refl ℂ K)) v hv).mat, fun x => (lineMap M ((StarAlgEquiv.refl ℂ K)) v hv).left_comm x,
    fun c => (lineMap M ((StarAlgEquiv.refl ℂ K)) v hv).right_comm c⟩

theorem mat_balancedState_unitVec (M : BimCat F) (v : M.bim.ι → ℂ)
    (hv : ∀ b : K, M.bim.right (op b) *ᵥ v = M.bim.left b *ᵥ v) :
    mat (balancedState M v hv) *ᵥ unitVec F = v :=
  lineMap_unit M ((StarAlgEquiv.refl ℂ K)) v hv

/-- **A state is determined by its value at the unit.** -/
theorem state_ext_unitVec {M : BimCat F} {u u' : 𝟙_ (BimCat F) ⟶ M}
    (h : mat u *ᵥ unitVec F = mat u' *ᵥ unitVec F) : u = u' := by
  apply mat_injective
  have hcol : ∀ j, mat u *ᵥ Pi.single j (1 : ℂ) = mat u' *ᵥ Pi.single j (1 : ℂ) := by
    intro j
    rw [← leftMat_b_unitVec j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hc : mat u * F.leftMat (F.b j) = M.bim.left (F.b j) * mat u := u.left_comm (F.b j)
    have hc' : mat u' * F.leftMat (F.b j) = M.bim.left (F.b j) * mat u' := u'.left_comm (F.b j)
    rw [hc, hc', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  ext i j
  have := congrFun (hcol j) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- The value at the unit of a state is balanced. -/
theorem state_unitVec_balanced {M : BimCat F} (u : 𝟙_ (BimCat F) ⟶ M) (b : K) :
    M.bim.right (op b) *ᵥ (mat u *ᵥ unitVec F) = M.bim.left b *ᵥ (mat u *ᵥ unitVec F) := by
  have h := twistVec_unit (M := M) (a := (StarAlgEquiv.refl ℂ K)) (BimHom.mk u.mat u.left_comm u.right_comm) b
  exact h

end SymPlGH.Evaluation.Odd.Chains.BimCat
