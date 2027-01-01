module

public import SymPlGH.Evaluation.Odd.Chains.BimBlockTensor
public import SymPlGH.Evaluation.Odd.Codes.CutCheck
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reading by blocks of the bimodules over the reference

Lemma 13.19 (the merges on the two words identify the opening of any such map with a
matrix of endomorphisms of the regular bimodule, and the tensor product is the ordinary Kronecker
product), Section 15 (coordinates fibred over the points of the reference).

For a block chart `G` of the reference (`Chains.RefChart`), the bimodules over `K` are read by blocks
(`bimBlockReadingOf F G : BlockReading BimCat.bimMonoidalDagger`):

* the points are the blocks of `K` (its minimal central projections);
* the `(α, β)` multiplicity space of `X` is `e_α X e_β`, in chosen isometric coordinates, and a map
  is read as its compression there;
* the neutral bimodules are those on which `l(p_α) r(p_β) = 0` for `α ≠ β`;
* the comparisons are `κ_γ C_{αγβ}` with `γ = α` (`cmpL`) or `γ = β` (`cmpR`), where `C` is the
  class map `v ⊗ w ↦ [v ⊗ w]` and `κ_γ` is fixed by the chosen unit vector of `e_γ K e_γ`
  (`Chains.BimCat.unitKappa`).

The reading is full (`bimBlockReadingOf_full`): every family of block matrices is the reading of the
map `∑_q V_Y(q) T V_X(q)ᴴ`. Every reference has a block chart, by the Wedderburn decomposition of
the faithful star representation of `K` on itself (`Chains.RefChart.ofFrobenius`), which gives
`bimBlockReading F` and `bimBlockReading_full F`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

namespace RefFrobenius

variable (F : RefFrobenius K)

/-- The left regular representation is faithful. -/
theorem leftMat_faithful : Function.Injective F.leftMat := by
  intro a a' h
  rw [← sub_eq_zero]
  rw [← sub_eq_zero, ← map_sub] at h
  set c := a - a'
  have hc : ∀ i j, F.τ (F.b i * (c * F.b j)) = 0 := fun i j => by
    have := congrArg (fun A => A i j) h
    simpa [leftMat] using this
  rw [← F.expand c]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : F.τ (F.b i * c) = ∑ j, F.τ (F.b j * 1) * F.τ (F.b i * (c * F.b j)) := by
    have := F.sum_coord 1 (F.τ ∘ₗ LinearMap.mulLeft ℂ (F.b i * c))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_one]
  rw [h1]
  simp [hc]

end RefFrobenius

namespace RefChart

/-- **Every reference has a block chart** (the Wedderburn decomposition of the faithful star
representation of `K` on itself). -/
theorem nonempty (F : RefFrobenius K) : Nonempty (RefChart K) := by
  obtain ⟨r, d, nz, chart, compat⟩ :=
    SymPlGH.CopyPartition.adjointClosedMatrixRepresentation_compatibleSplit F.leftMat
      F.leftMat_faithful (fun a => ⟨star a, F.regular.left_star a⟩)
  exact ⟨{ Pt := Fin r
           I := fun α => Fin (d α)
           o := fun α => ⟨0, Nat.pos_of_ne_zero (nz α).out⟩
           χ := chart
           χ_star := fun a α => compat a (star a) (F.regular.left_star a) α }⟩

/-- The block chart of a reference, chosen once. -/
def ofFrobenius (F : RefFrobenius K) : RefChart K := Classical.choice (nonempty F)

end RefChart

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Chains
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

/-- The reassociation matrix is the permutation matrix of the product associativity equivalence. -/
theorem assocMat_eq_ofEquiv (A B E : Type) [DecidableEq A] [DecidableEq B] [DecidableEq E] :
    assocMat A B E = ofEquiv (Equiv.prodAssoc A B E) := by
  ext p q
  simp only [assocMat, ofEquiv, Matrix.of_apply, Equiv.eq_symm_apply]
  exact if_congr eq_comm rfl rfl

variable (F : RefFrobenius K) (G : RefChart K)

/-- The comparison `κ_γ C_{αγβ}`. -/
def bimCmp (X Y : BimCat F) (α γ β : G.Pt) :
    Matrix ((X ⊗ Y).bim.blockIdx G α β) (X.bim.blockIdx G α γ × Y.bim.blockIdx G γ β) ℂ :=
  BimCat.unitKappa F G γ • BimCat.cmpC G X Y α γ β

/-- A coisometry tensored with an identity is a coisometry. -/
theorem kron_one_coiso {m n p : Type} [Fintype n] [DecidableEq p] [Fintype p] [DecidableEq m]
    {c : Matrix m n ℂ} (hc : c * cᴴ = 1) :
    (c ⊗ₖ (1 : Matrix p p ℂ)) * (c ⊗ₖ (1 : Matrix p p ℂ))ᴴ = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hc, Matrix.mul_one,
    one_kronecker_one]

end SymPlGH.Evaluation.Odd.Codes
