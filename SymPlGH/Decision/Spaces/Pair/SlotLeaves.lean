module

public import SymPlGH.Decision.Spaces.Pair.TwistLines

/-!
# The leaves of a family of columns at the lines of the slot permutations (Section 44)

See Section 44.

For twisted lines over a chain datum with finitely many lines, elements `e g` of `K ⊗ K` twisted by the lines (as
`π_g^* η`) and a family of columns on words indexed by a finite type of rows:

* `slotLeafEquiv`, `slotLeafRow`, `slotLeafLine`, `slotLeaves`: **the leaves of the columns**, one at the line of
  every `g` for every row, the slot part of the column of the row for `e g` (`slotLeaf`);
* `slotLeaves_unit`: the value at the unit of a leaf is the slot part of its column;
* `slotLeaves_sum`: **the columns of the leaves of a row sum to its column** when the elements `e g` sum to `1 ⊗ 1`
  (`sum_slotPart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.TwistLines

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped TensorProduct Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F} (Tl : TwistLines D G) [Fintype Tl.Gl]
  (e : Tl.Gl → K ⊗[ℂ] K)
  (he : ∀ g k, TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ k) (e g) =
    TensorProduct.map (LinearMap.mulLeft ℂ (Tl.aut g k)) LinearMap.id (e g))
  (ι : Type) [Fintype ι] [DecidableEq ι] (wd : ι → List Bool) (vc : ∀ ρ, (G.obj (D.wordObj (wd ρ))).bim.ι → ℂ)

/-- The leaves of a family of columns are numbered by the pairs of a row and a line. -/
def slotLeafEquiv : Fin (Fintype.card (ι × Tl.Gl)) ≃ ι × Tl.Gl := (Fintype.equivFin _).symm

/-- The row of a leaf. -/
def slotLeafRow (i : Fin (Fintype.card (ι × Tl.Gl))) : ι := (slotLeafEquiv Tl ι i).1

/-- The line of a leaf. -/
def slotLeafLine (i : Fin (Fintype.card (ι × Tl.Gl))) : Tl.Gl := (slotLeafEquiv Tl ι i).2

/-- **The leaves of a family of columns** (Theorem 43.9): at
the line of each `g`, the slot part of the column of the row for `e g`. -/
def slotLeaves (i : Fin (Fintype.card (ι × Tl.Gl))) :
    lineObj F (Tl.aut (slotLeafLine Tl ι i)) ⟶ G.obj (D.wordObj (wd (slotLeafRow Tl ι i))) :=
  Tl.slotLeaf (slotLeafLine Tl ι i) (e _) (he _) (vc _)

/-- The leaves of a row are numbered by the lines. -/
def slotRowEquiv (ρ : ι) : Tl.Gl ≃ {i : Fin (Fintype.card (ι × Tl.Gl)) // slotLeafRow Tl ι i = ρ} where
  toFun g := ⟨(slotLeafEquiv Tl ι).symm (ρ, g), by simp [slotLeafRow]⟩
  invFun i := slotLeafLine Tl ι i.1
  left_inv g := by simp [slotLeafLine]
  right_inv i := by
    apply Subtype.ext
    change (slotLeafEquiv Tl ι).symm (ρ, slotLeafLine Tl ι i.1) = i.1
    rw [Equiv.symm_apply_eq]
    exact Prod.ext i.2.symm rfl

/-- The leaf line of the slot row of a line is that line. -/
theorem slotLeafLine_slotRowEquiv (ρ : ι) (g : Tl.Gl) : slotLeafLine Tl ι (slotRowEquiv Tl ι ρ g).1 = g := by
  simp [slotRowEquiv, slotLeafLine]

/-- **The slot parts of a vector at the leaves of a row sum to the vector** when the elements `e g` sum to `1 ⊗ 1`
(`sum_slotPart`). -/
theorem sum_slotPart_row (hsum : ∑ g, e g = 1 ⊗ₜ 1) (ρ : ι) (M : BimCat F) (v : M.bim.ι → ℂ) :
    ∑ i : {i : Fin (Fintype.card (ι × Tl.Gl)) // slotLeafRow Tl ι i = ρ},
      slotPart M (e (slotLeafLine Tl ι i.1)) *ᵥ v = v :=
  calc _ = ∑ g : Tl.Gl, slotPart M (e g) *ᵥ v :=
        (Fintype.sum_equiv (slotRowEquiv Tl ι ρ) _ _ fun g => by simp only [slotLeafLine_slotRowEquiv]).symm
    _ = v := sum_slotPart M Finset.univ e hsum v

end SymPlGH.Decision.Spaces.Pair.TwistLines
