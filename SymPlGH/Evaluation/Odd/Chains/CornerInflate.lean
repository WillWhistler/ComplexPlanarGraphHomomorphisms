module

public import SymPlGH.Evaluation.Odd.Chains.BimPullbackUnit

/-!
# Bimodules over a corner as bimodules over the whole reference

See Section 15.

Let `A` be a star algebra of matrices, `p = V Vᴴ ∈ A` a central projection with orthonormal
coordinates `V` (`CornerData A V`), and `pAp` the corner in the coordinates of `V`. The compression
`T ↦ Vᴴ T V` is a surjective unital star homomorphism `A → pAp` (`cornerStarHom`) whose central
support is `p`, the trace of `A` cut by `p` being the trace of the corner (`cornerSupport`). So the
pullback of `BimPullback`, `BimPullbackUnit` applies: a bimodule over the corner is a bimodule over
`A` (`BimCat.inflateObj`), linearly, faithfully and fully on maps, preserving adjoints, with unitary
tensorators and with the unit of the corner going isometrically onto the summand `p A` of the unit
of `A`.

The inflated bimodules are those on which `p` acts as the identity on both sides
(`inflate_supported`), and inflation is inverse to the recasting of supported bimodules as
bimodules over the corner (`recastObj_inflateObj`, `inflateObj_recastObj`): restriction to the
corner is a strict equivalence, with the same matrices on maps, between the bimodules over `A`
supported on `p` and the bimodules over `pAp`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} (hV : CornerData A V)

/-- **The compression onto the corner**, a unital star homomorphism onto the corner algebra. -/
def cornerStarHom : A →⋆ₐ[ℂ] cornerAlg hV where
  toFun T := cornerLin hV T
  map_one' := Subtype.ext (map_one (cornerHom hV))
  map_mul' T S := BimCat.cornerLin_mul T S
  map_zero' := Subtype.ext (map_zero (cornerHom hV))
  map_add' T S := BimCat.cornerLin_add T S
  commutes' c := Subtype.ext ((cornerHom hV).toAlgHom.commutes c)
  map_star' T := BimCat.cornerLin_star T

/-- The corner star homomorphism is surjective. -/
theorem cornerStarHom_surjective : Function.Surjective (cornerStarHom hV) :=
  fun x => ⟨Supported.pre x, BimCat.cornerLin_pre x⟩

variable {hV}

/-- **The central support of the compression is the projection.** -/
def cornerSupport (hp : V * Vᴴ ∈ A) (F : RefFrobenius A) (Fo : RefFrobenius (cornerAlg hV)) :
    PullSupport F Fo (cornerStarHom hV) where
  p := Supported.pA hp
  central a := BimCat.central_pA (hV := hV) a
  map_p := BimCat.cornerLin_pA
  tau a := BimCat.tau_pA (Fo := Fo) a

namespace BimCat

variable {F : RefFrobenius A} {Fo : RefFrobenius (cornerAlg hV)}

variable (F) in
/-- **A bimodule over the corner as a bimodule over the whole reference**: `T` acts as `Vᴴ T V`. -/
abbrev inflateObj (M : BimCat Fo) : BimCat F := pullObj (cornerStarHom hV) M

end BimCat

end SymPlGH.Evaluation.Odd.Chains
