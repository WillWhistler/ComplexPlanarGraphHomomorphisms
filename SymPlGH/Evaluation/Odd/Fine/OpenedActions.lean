module

public import SymPlGH.Evaluation.Odd.Fine.FrobeniusCompress
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Structure.OpenedCorners

/-!
# The opened product is a bimodule map over the reference (Lemma 15.17)

Lemma 15.17 (in the opening of Lemma 13.19 the elements `z ⊗ ε` of
`N = F(A)` act by left multiplication as `L_K(z) ⊗ I` and by right multiplication as the right
action of `z`; `K` lies in `𝒜` through `k ↦ k ⊗ η`), Lemma 13.19 (the
opening is a bimodule over the regular part).

For the opened product `N = openedMul m cᴴ μ` of a reference `m` and a letter `μ` through a unitary
passage `c`, when the unit `ε` of the letter passes `c`: the left action `T ⊗ 1` of an element `T`
of the reference is the left multiplication of `N` by the element `T η ⊗ ε`
(`leftAction_openedUnit`), and the right action `openedRight T` is the right multiplication by the
same element (`frobRight_openedUnit`). Associativity of `N` therefore makes `N` a bimodule map
(`openedMul_left`, `openedMul_right`) and balanced over the reference (`openedMul_balanced`). At
orthonormal coordinates `V` of a central projection `p` passing the carrier, `W = V ⊗ 1` is an
isometry whose range projection `p ⊗ 1` passes the product on both factors, so the corner
`Wᴴ N (W ⊗ W)` is a special dagger Frobenius product (`openedCorner_specialDaggerFrobenius`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A function on the coordinates as a column. -/
def colOf {Z : Type} (f : Z → ℂ) : Matrix Z Unit ℂ := Matrix.of fun z _ => f z

section Elements

variable (c' : Matrix (X × Y) (Y × X) ℂ) (μ : Matrix Y (Y × Y) ℂ)

/-- The left action of the opened multiplication applied to `n` is the opened product. -/
theorem leftAction_mulVec (x : Matrix (X × Y) Unit ℂ) (n : X × Y → ℂ) :
    frobeniusLeftAction (openedMul m c' μ) x *ᵥ n = openedProd m c' μ (fun q => x q ()) n := by
  funext p
  simp only [mulVec, dotProduct, frobeniusLeftAction_apply, openedProd, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Right Frobenius action of `b` for the opened multiplication applied to `n` is the opened
    product of `n` and `b`. -/
theorem frobRight_mulVec (b : Matrix (X × Y) Unit ℂ) (n : X × Y → ℂ) :
    frobRight (openedMul m c' μ) b *ᵥ n = openedProd m c' μ n (fun q => b q ()) := by
  funext p
  simp only [mulVec, dotProduct, frobRight, Matrix.of_apply, openedProd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (ε : Y → ℂ)
  (hε : ∀ s y' b, ∑ y, ε y * c' (s, y') (y, b) = if s = b then ε y' else 0)
  (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0)
  (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0)

include hε hεμ in
/-- **The left multiplication by `z ⊗ ε` is `L_K(z) ⊗ 1`.** -/
theorem leftAction_openedUnit (z : X → ℂ) :
    frobeniusLeftAction (openedMul m c' μ) (colOf (openedUnit z ε)) =
      leftMulM m z ⊗ₖ (1 : Matrix Y Y ℂ) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [leftAction_mulVec]
  exact openedProd_unitElem_left m c' μ ε z hε hεμ _

include hμε in
/-- **The right multiplication by `z ⊗ ε` is the right action of `z`.** -/
theorem frobRight_openedUnit (z : X → ℂ) :
    frobRight (openedMul m c' μ) (colOf (openedUnit z ε)) = rightActM m c' z := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [frobRight_mulVec]
  exact openedProd_unitElem_right m c' μ ε z hμε _

end Elements

include laws in
/-- An element of the reference is the left multiplication by its value at the unit. -/
theorem leftMulM_of_mem {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    leftMulM m (fun g => (T * η) g ()) = T := by
  have e := IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT
  conv_rhs => rw [e]
  ext i j
  simp only [leftMulM, Matrix.of_apply, frobeniusLeftAction_apply]

section Opened

variable {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
  (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
  {μ : Matrix Y (Y × Y) ℂ} {u : Matrix (X × Y) Unit ℂ}
  (hN : SpecialDaggerFrobeniusMatrix (openedMul m cᴴ μ) u 1)
  (ε : Y → ℂ)
  (hε : ∀ s y' b, ∑ y, ε y * cᴴ (s, y') (y, b) = if s = b then ε y' else 0)
  (hεμ : ∀ y'' y₁, ∑ y', ε y' * μ y'' (y', y₁) = if y'' = y₁ then 1 else 0)
  (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0)

/-- The element `T η ⊗ ε` of the opened algebra. -/
abbrev openedElem (T : Matrix X X ℂ) : Matrix (X × Y) Unit ℂ :=
  colOf (openedUnit (fun g => (T * η) g ()) ε)

include laws hε hεμ in
/-- The left Frobenius action of the opened element of `T` in the regular algebra is the
    corresponding opened left action. -/
theorem leftAction_openedElem {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    frobeniusLeftAction (openedMul m cᴴ μ) (openedElem (η := η) ε T) =
      T ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [leftAction_openedUnit cᴴ μ ε hε hεμ, leftMulM_of_mem laws hT]

include cu cu' passMul hμε in
/-- The right Frobenius action of the opened element of `T` is the corresponding opened right
    action. -/
theorem frobRight_openedElem (T : Matrix X X ℂ) :
    frobRight (openedMul m cᴴ μ) (openedElem (η := η) ε T) = openedRight m η c T := by
  rw [frobRight_openedUnit cᴴ μ ε hμε, openedRight_eq_rightActM cu cu' passMul]

include laws hN hε hεμ in
/-- **The opened product is left linear over the reference.** -/
theorem openedMul_left {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    openedMul m cᴴ μ * ((T ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (T ⊗ₖ (1 : Matrix Y Y ℂ)) * openedMul m cᴴ μ := by
  have i := frobeniusLeftAction_intertwines (openedMul m cᴴ μ) (openedElem (η := η) ε T) hN.assoc
  change _ * openedMul m cᴴ μ = openedMul m cᴴ μ * (_ ⊗ₖ _) at i
  rw [leftAction_openedElem laws ε hε hεμ hT] at i
  exact i.symm

include hN cu cu' passMul hμε in
/-- **The opened product is right linear over the reference.** -/
theorem openedMul_right (T : Matrix X X ℂ) :
    openedMul m cᴴ μ * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ openedRight m η c T) =
      openedRight m η c T * openedMul m cᴴ μ := by
  rw [← frobRight_openedElem cu cu' passMul ε hμε T]
  exact mul_one_kron_frobRight hN.assoc _

include laws hN cu cu' passMul hε hεμ hμε in
/-- **The opened product is balanced over the reference.** -/
theorem openedMul_balanced {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    openedMul m cᴴ μ * (openedRight m η c T ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      openedMul m cᴴ μ * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ (T ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  rw [← frobRight_openedElem cu cu' passMul ε hμε T, ← leftAction_openedElem laws ε hε hεμ hT]
  exact mul_frobRight_kron_one hN.assoc _

include laws hN cu cu' passMul hε hεμ hμε in
/-- **On the unit, the right action of an element is its left action.** -/
theorem openedRight_unit {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    openedRight m η c T * u = (T ⊗ₖ (1 : Matrix Y Y ℂ)) * u := by
  rw [← frobRight_openedElem cu cu' passMul ε hμε T, ← leftAction_openedElem laws ε hε hεμ hT,
    ← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction (openedMul m cᴴ μ) u = 1 from
      hN.leftUnit, Matrix.one_mul, leftAction_unit hN]

end Opened

end SymPlGH.Evaluation.Odd.Fine
