module

public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.RightPassageUnitary

/-!
# Dimension of bimodules over the reference (in the proof of Lemma 15.16)

See Lemma 15.16. In the category of
bimodules over the reference (`BimCat F`), the dimension of an object is the number of its
coordinates, and an isometry between objects of equal dimension is unitary: a matrix with
orthonormal columns between spaces of equal dimension is unitary (`BimCat.bimDimData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- A matrix with orthonormal columns between index sets of equal size is unitary. -/
theorem mul_conjTranspose_eq_one_of_card {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (A : Matrix b a ℂ) (h : Aᴴ * A = 1) (hc : Fintype.card a = Fintype.card b) :
    A * Aᴴ = 1 := by
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp h

/-- **The dimension of the bimodules over the reference**: the number of coordinates. -/
def bimDimData : DimData (bimMonoidalDagger (F := F)) where
  dim M := Fintype.card M.bim.ι
  unitary_of_isometry {X Y} f hf hc := by
    apply mat_injective
    have h : (mat f)ᴴ * mat f = 1 := congrArg mat hf
    have := mul_conjTranspose_eq_one_of_card (mat f) h hc
    change mat f * (mat f)ᴴ = 1
    exact this

end BimCat

end SymPlGH.Evaluation.Odd.Chains
