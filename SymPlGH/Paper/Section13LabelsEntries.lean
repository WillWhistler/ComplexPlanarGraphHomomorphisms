module

public import SymPlGH.Paper.Section13LabelWirePasses
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# Lemma 13.13(a): the passage of the labels by its entries on the other wire

Let `V` (colours `I`) and `X` be label wires and `h` a passage of `V` through `X` between label
wires: `h` and its inverse `h^{-1} = h^*` are passages (their entries are magic unitaries, on `X` and
on `V`). A passage `f` of a wire through `X'` *induces* a passage of that wire through the matrices
`X' ⊗ X'^∨` of `X'`, with the entry `Z ↦ ∑_c f_{c a} Z f_{c a'}` at `(a', a)` (`inducedPassage`).

* `bothLegs_eq_inducedPassage_inverse`: the map of both legs `T = (h ⊗ 1)(1 ⊗ h)`, from the matrices
  of `V` tensor `X`, is the inverse of the passage that `h^{-1}` induces, of `X` through the matrices
  of `V`, on all matrices: `T = f̃^*`, `T f̃ = 1`, `f̃ T = 1`. Only the passage property of `h` and of
  `h^{-1}` is used (no realisability, no finiteness): the entries of both are Hermitian, and from
  this the coefficients satisfy the reflection law `h(ζ, z')(z, ξ) = h(ξ, z)(z', ζ)`
  (`passage_reflect`).
* `restrict_inducedPassage_inverse`: the restriction to the atoms of a split model (the passage of
  the label wire of `V` through `X` of Corollary 13.8(a)) is the restriction of `f̃^{-1}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LabelsEntries

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-- **The induced passage** (Section 13.5) of a passage `f` of a wire (labels `U`) through `Y`: the
passage of the wire through the matrices of `Y`, whose entry at `(a', a)` is the map
`Z ↦ ∑_c f_{c a} Z f_{c a'}` on matrices. -/
def inducedPassage {Y U : Type} [Fintype U] (f : Matrix (Y × U) (U × Y) ℂ) :
    Matrix ((Y × Y) × U) (U × (Y × Y)) ℂ :=
  fun p q => ∑ c, f (p.1.1, c) (q.1, q.2.1) * f (q.2.2, c) (p.2, p.1.2)

/-- The entry of the induced passage at `(a', a)` applied to a matrix `Z` is
`∑_c f_{c a} Z f_{c a'}`. -/
theorem inducedPassage_block_apply {Y U : Type} [Fintype Y] [Fintype U]
    (f : Matrix (Y × U) (U × Y) ℂ) (a' a : U) (Z : Matrix Y Y ℂ) (i j : Y) :
    (passageBlock (inducedPassage f) a' a *ᵥ (fun q : Y × Y => Z q.1 q.2)) (i, j) =
      (∑ c, passageBlock f c a * Z * passageBlock f c a') i j := by
  simp only [Matrix.mulVec, dotProduct, passageBlock, inducedPassage, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun k _ => by ring

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

/-- **The reflection law** (13.reflect) of a passage between label wires: if the entries of `h` on
`X` and those of `h^*` on `V` are Hermitian, then `h(ζ, z')(z, ξ) = h(ξ, z)(z', ζ)`. -/
theorem passage_reflect {h : Matrix (X × I) (I × X) ℂ}
    (hX : ∀ a b, (passageBlock h a b).IsHermitian) (hV : ∀ a b, (passageBlock hᴴ a b).IsHermitian)
    (ζ ξ : X) (z z' : I) : h (ζ, z') (z, ξ) = h (ξ, z) (z', ζ) := by
  have e1 : h (ζ, z') (z, ξ) = star (h (ξ, z') (z, ζ)) := by
    have := congrFun (congrFun (hX z' z).eq ζ) ξ
    simp only [Matrix.conjTranspose_apply, passageBlock] at this
    rw [← this]
  have e2 : star (h (ξ, z') (z, ζ)) = h (ξ, z) (z', ζ) := by
    have := congrFun (congrFun (hV ζ ξ).eq z) z'
    simp only [Matrix.conjTranspose_apply, passageBlock, star_star] at this
    exact this.symm
  rw [e1, e2]

/-- **Lemma 13.13(a), first assertion**: for a passage `h` of the label wire `V` through the label
wire `X` between label wires (the entries of `h` and of its inverse `h^*` form magic unitaries), the
map of both legs `T = (h ⊗ 1)(1 ⊗ h)`, on all matrices of `V` tensor `X`, is the inverse of the
passage `f̃` that `h^{-1}` induces, of `X` through the matrices of `V`: `T = f̃^*`, `T f̃ = 1` and
`f̃ T = 1`. -/
theorem bothLegs_eq_inducedPassage_inverse {h : Matrix (X × I) (I × X) ℂ}
    (hX : CheckerboardBlockProjections h) (hV : CheckerboardBlockProjections hᴴ) :
    successiveCablePassage h h = (inducedPassage hᴴ)ᴴ ∧
      successiveCablePassage h h * inducedPassage hᴴ = 1 ∧
      inducedPassage hᴴ * successiveCablePassage h h = 1 := by
  have eq : successiveCablePassage h h = (inducedPassage hᴴ)ᴴ := by
    ext ⟨η, x', z'⟩ ⟨⟨x, z⟩, ξ⟩
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Matrix.conjTranspose_apply,
      inducedPassage, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [passage_reflect (fun a b => hX.hermitian a b) (fun a b => hV.hermitian a b) c ξ z z']
  have u := hX.unitary
  have both := successiveCablePassage_unitary h h u.1 u.2 u.1 u.2
  refine ⟨eq, ?_, ?_⟩
  · have : inducedPassage hᴴ = (successiveCablePassage h h)ᴴ := by
      rw [eq, Matrix.conjTranspose_conjTranspose]
    rw [this]; exact both.2
  · have : inducedPassage hᴴ = (successiveCablePassage h h)ᴴ := by
      rw [eq, Matrix.conjTranspose_conjTranspose]
    rw [this]; exact both.1

/-- **Lemma 13.13(a), second assertion**: the passage of the label wire of `V` through `X` of
Corollary 13.8(a), the restriction of `T` to the atoms of the split model `D`, is the restriction of
the inverse of the induced passage. -/
theorem restrict_inducedPassage_inverse {h : Matrix (X × I) (I × X) ℂ}
    (hX : CheckerboardBlockProjections h) (hV : CheckerboardBlockProjections hᴴ)
    {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) (root : Fin D.blockCount) :
    LabelWirePasses.restrictToAtoms D root (successiveCablePassage h h) =
      LabelWirePasses.restrictToAtoms D root (inducedPassage hᴴ)ᴴ := by
  rw [(bothLegs_eq_inducedPassage_inverse hX hV).1]

end SymPlGH.Paper.LabelsEntries
