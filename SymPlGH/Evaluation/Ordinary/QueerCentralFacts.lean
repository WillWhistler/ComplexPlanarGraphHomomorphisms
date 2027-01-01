module

public import SymPlGH.Evaluation.Ordinary.QueerOddFacts
public import SymPlGH.Evaluation.Ordinary.TwistStar

/-!
# A central self-adjoint element of a Frobenius fibre

See Lemmas 17.19 and 17.16.

Let `μ` be a unital Frobenius product on `N` in a regular fibre, `Pn` a self-adjoint projection of the fibre at a
label fixing the unit, and `u` an element of the fibre at the label that is central on the range of `Pn`, whose
multiplications commute with `Pn`, and that is its own star. It is its own right star
(`fibreStarR_eq_of_central_star`), so its left and right multiplications on any letter with a Frobenius action, unital
or unital up to a projection it absorbs, are self-adjoint (`leftMulMat_adj_of_star`, `rightMulMat_adj_of_central`
and their `_proj` forms).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
  {a : Lab} (u : R.Idx N a a → ℂ) (Pn : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (hPP : Pn * Pn = Pn) (hPh : Pnᴴ = Pn)
  (hPη : Pn *ᵥ R.unitVec η a = R.unitVec η a) (hPL : Pn * R.leftMulMat μ u a = R.leftMulMat μ u a * Pn)
  (hPR : Pn * R.rightMulMat μ u a = R.rightMulMat μ u a * Pn)
  (hc : ∀ v, Pn *ᵥ v = v → R.leftMul μ u a v = R.leftMul μ v a u) (hs : R.fibreStar μ η u = u)

include hs in
/-- **Multiplication by an element that is its own star, on a letter with a unital Frobenius left action, is
self-adjoint.** -/
theorem leftMulMat_adj_of_star {Y : Word L} (act : F.homSpan (.tensor N Y) Y)
    (hηY : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
    (hFY : act.1ᴴ * act.1 = ((1 : Mat F.dim N N) ⊗ₖ act.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim Y Y))))
    (b : Lab) : (R.leftMulMat act u b)ᴴ = R.leftMulMat act u b := by
  rw [R.leftMulMat_conjTranspose_star μ η act hηY hFY, hs]

include hηL hηR hF hPP hPh hPη hPL hPR hc hs in
/-- **Right multiplication by a central element that is its own star, on a letter with a unital Frobenius right
action, is self-adjoint.** -/
theorem rightMulMat_adj_of_central {Y : Word L} (ν : F.homSpan (.tensor Y N) Y)
    (hηY : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
    (hFY : ν.1ᴴ * ν.1 = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1ᴴ)))
    (b : Lab) : (R.rightMulMat ν u b)ᴴ = R.rightMulMat ν u b := by
  rw [R.rightMulMat_conjTranspose_star μ η ν hηY hFY,
    R.fibreStarR_eq_of_central_star μ η hηL hηR hF Pn hPP hPh hPη u hPL hPR hc hs]

include hs in
/-- **Multiplication by an element that is its own star, on a letter with a Frobenius left action unital up to a
projection it absorbs, is self-adjoint.** -/
theorem leftMulMat_adj_of_star_proj {Y : Word L} (act : F.homSpan (.tensor N Y) Y) (Pr : F.homSpan Y Y)
    (hηY : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
    (hPY : Pr.1ᴴ * act.1 = act.1)
    (hFY : act.1ᴴ * act.1 = ((1 : Mat F.dim N N) ⊗ₖ act.1) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim Y Y))))
    (b : Lab) : (R.leftMulMat act u b)ᴴ = R.leftMulMat act u b := by
  rw [R.leftMulMat_conjTranspose_star_proj μ η act hFY Pr hηY hPY, hs]

include hηL hηR hF hPP hPh hPη hPL hPR hc hs in
/-- **Right multiplication by a central element that is its own star, on a letter with a Frobenius right action
unital up to a projection it absorbs, is self-adjoint.** -/
theorem rightMulMat_adj_of_central_proj {Y : Word L} (ν : F.homSpan (.tensor Y N) Y) (Pr : F.homSpan Y Y)
    (hηY : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
    (hPY : Pr.1ᴴ * ν.1 = ν.1)
    (hFY : ν.1ᴴ * ν.1 = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1ᴴ)))
    (b : Lab) : (R.rightMulMat ν u b)ᴴ = R.rightMulMat ν u b := by
  rw [R.rightMulMat_conjTranspose_star_proj μ η ν hFY Pr hηY hPY,
    R.fibreStarR_eq_of_central_star μ η hηL hηR hF Pn hPP hPh hPη u hPL hPR hc hs]

end RegularFibre

end SymPlGH.Evaluation.Ordinary
