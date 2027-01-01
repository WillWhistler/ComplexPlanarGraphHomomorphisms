module

public import SymPlGH.Evaluation.Odd.Structure.FrobeniusBlocksOne

/-!
# The data of a corner of the comparison code with a diagonal ideal (Lemma 15.17)

In `J` the diagonal ideals give a block of dimension one, so every block has dimension one: `J` is even and
commutative in `ω`, hence braided commutative, the symmetry being the super flip (Lemma 15.17).

`CornerBlockData e` bundles, on a symmetric monoidal dagger category with a unitary super fibre `ω`, a special dagger
Frobenius algebra `A` of standard norm whose diagram `G` has finitely many power rays in `ω`, with a nonzero central
idempotent point whose ideal is braided commutative (the unit of a diagonal ideal). Its fibre is even
(`CornerBlockData.even`) and `A` is braided commutative (`CornerBlockData.braided_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory _root_.Matrix SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Frames

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S]

/-- **A corner with a diagonal ideal** (Lemma 15.17): a unitary super fibre, a special dagger Frobenius algebra of
standard norm whose diagram `G` has finitely many power rays in the fibre, and a nonzero central idempotent point
whose ideal is braided commutative. -/
structure CornerBlockData (e : MonoidalDagger S) where
  /-- The unitary super fibre. -/
  ω : UnitarySuperFibre S e
  /-- The algebra. -/
  A : FrobeniusAlgebra e
  hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)
  hG : FinitePowerRays (ω.map (centreDiagram A))
  /-- The unit of a diagonal ideal. -/
  x : 𝟙_ S ⟶ A.obj
  hxc : (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = (ρ_ A.obj).inv ≫ (A.obj ◁ x) ≫ A.mul
  hxx : x ≫ (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = x
  hx0 : x ≠ 0
  hideal : (algPointMul A x ⊗ₘ algPointMul A x) ≫ (β_ A.obj A.obj).hom ≫ A.mul =
    (algPointMul A x ⊗ₘ algPointMul A x) ≫ A.mul

namespace CornerBlockData

variable {e : MonoidalDagger S} (K : CornerBlockData e)

/-- **The fibre of the algebra of a corner is even.** -/
theorem even : K.ω.γ K.A.obj = 1 :=
  (braided_comm_of_commIdeal K.ω K.A K.hnorm K.hG K.x K.hxc K.hxx K.hx0 K.hideal).1

/-- **The algebra of a corner is braided commutative** (Lemma 15.17). -/
theorem braided_comm : (β_ K.A.obj K.A.obj).hom ≫ K.A.mul = K.A.mul :=
  (braided_comm_of_commIdeal K.ω K.A K.hnorm K.hG K.x K.hxc K.hxx K.hx0 K.hideal).2

end CornerBlockData

end SymPlGH.Evaluation.Odd.Structure
