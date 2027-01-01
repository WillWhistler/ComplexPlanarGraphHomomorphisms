module

public import SymPlGH.Decision.Compile.Bal.OrdinaryBranchB
public import SymPlGH.Decision.Spaces.Pair.OddCorner
public import SymPlGH.Evaluation.Odd.Chains.RefTrace

/-!
# The realization of the corner of the ordinary branch from a realization of its ambient

See Section 43.

A realization `G` of an ambient in bimodules over a star algebra of matrices `A` with normalization `F`
restricts to the natural category of a family of detectors and to its component `Tc`. A unit projection
`o` of `Tc` is realized by a central projection `V Vᴴ` of `A` (`exists_cornerLink`), and the corner of
`o` is realized over the corner of the reference (`cornerFunctor`). The corner of the reference has
dimension at most that of the reference (`cornerRefFrobenius_k_le`: the corner algebra is the image of
`A` under the compression `T ↦ Vᴴ T V`), and the bimodule of a compressed self-adjoint range of `Tc` has
dimension at most the realization of its object (`card_robj_le`: the range of a realized projection is cut out by an
isometry); this is `exists_corner_realization`, and `exists_ordCorner_realization` at the two detectors
of the strand. Hence the realization half of the row data of the ordinary branch follows from a
realization of the ambient with the two dimension bounds (`ordRowData_of_ambient`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {X : Type} [Fintype X] [DecidableEq X] {A : StarSubalgebra ℂ (Matrix X X ℂ)}

/-- **The corner of the reference has dimension at most that of the reference**: the corner algebra
is the image of the reference under the compression `T ↦ Vᴴ T V`. -/
theorem cornerRefFrobenius_k_le (F : RefFrobenius A) {r : ℕ} {V : Matrix X (Fin r) ℂ}
    (hV : CornerData A V) : (cornerRefFrobenius hV).k ≤ F.k := by
  let ψ : A →ₗ[ℂ] cornerAlg hV :=
    { toFun := fun T => ⟨cornerHom hV T, ⟨T, rfl⟩⟩
      map_add' := fun T S => Subtype.ext (map_add (cornerHom hV) T S)
      map_smul' := fun c T => Subtype.ext (map_smul (cornerHom hV) c T) }
  have hsurj : Function.Surjective ψ := by
    rintro ⟨x, ⟨T, hT⟩⟩
    exact ⟨T, Subtype.ext hT⟩
  have : Module.Finite ℂ A := Module.Finite.of_basis F.basis
  have h1 := Module.finrank_eq_card_basis (cornerRefFrobenius hV).basis
  have h2 := Module.finrank_eq_card_basis F.basis
  rw [Fintype.card_fin] at h1 h2
  rw [← h1, ← h2]
  have h3 := LinearMap.finrank_range_le ψ
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h3

section Ranges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The range of a realized projection has dimension at most that of the realized object**: it is
cut out by an isometry. -/
theorem card_robj_le (G : BimFunctor d F) (R : TargetRanges d) :
    Fintype.card (G.robj R).bim.ι ≤ Fintype.card (G.obj R.obj.X).bim.ι := by
  have hs := (range_spec (G.rq R) (G.rq_idem R) (G.rq_sa R)).1
  change Fintype.card (Fin (isoRank (mat (G.rq R)))) ≤ _
  calc Fintype.card (Fin (isoRank (mat (G.rq R))))
      = (1 : Matrix (Fin (isoRank (mat (G.rq R)))) (Fin (isoRank (mat (G.rq R)))) ℂ).rank :=
        (Matrix.rank_one).symm
    _ = ((isoMat (mat (G.rq R)))ᴴ * isoMat (mat (G.rq R))).rank := by rw [hs]
    _ ≤ (isoMat (mat (G.rq R))).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (G.obj R.obj.X).bim.ι := Matrix.rank_le_card_height _

end Ranges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end SymPlGH.Decision.Compile.Bal
