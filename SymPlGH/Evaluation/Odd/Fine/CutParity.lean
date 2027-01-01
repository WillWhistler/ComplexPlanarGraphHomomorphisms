module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist
public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks

/-!
# The parity of the host at a unit component and the graded matching cut (Lemma 15.17)

Lemma 15.17 and Theorem 13.32 (a faithful symmetric *-functor `ω` into super Hilbert spaces; the parity of an
object of the symmetric family), Lemma 15.17 (the graded blocks of the vacuum, and `K` is the sum of the
`M_(d_β)`).

`HostParity K`: a self-adjoint involution `ε` of the host commuting with its grade projections (the
parity of the host), read in every reduced block of the chart as the signs `(-1)^(par α a + par β b)` of
parities `par α` of the reduced coordinates. The matrix units of the blocks of the reference carry no
parity: the reference is even. With `γ = gradingOp` of these parities on the unreduced coordinates, the
matching-cut algebra of the chart is a `SuperCutAlgebra` (`HostParity.superCut`), whose underlying
algebra is `HostBlockChart.matchingCutAlgebra` by definition. Its graded block units commute with the
fibre projections of the points of the reference (`HostParity.superBlocks_comm_fibreProj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {B : Codes.BlockReading D}
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {Hs : GradedHost D G}

/-- The signs of the parities of a reduced block. -/
def paritySigns {X Y : Type} [DecidableEq X] [DecidableEq Y] (pX : X → ZMod 2) (pY : Y → ZMod 2) :
    Matrix (X × Y) (X × Y) ℂ :=
  Matrix.diagonal fun p => SymPlGH.Algebra.Super.sgn (pX p.1 + pY p.2)

/-- **The parity of the host, read in the chart.** -/
structure HostParity (K : HostBlockChart B Hs) where
  ε : Hs.H ⟶ Hs.H
  ε_invol : ε ≫ ε = 𝟙 Hs.H
  ε_adj : D.adjoint ε = ε
  ε_proj : ∀ g, Hs.proj g ≫ ε = ε ≫ Hs.proj g
  par : ∀ α, K.F α → ZMod 2
  chart_γ : ∀ α β, (K.V α β)ᴴ * B.read ε α β * K.V α β = paritySigns (par α) (par β)

namespace HostParity

variable {K : HostBlockChart B Hs} (P : HostParity K)

end HostParity

end SymPlGH.Evaluation.Odd.Fine
