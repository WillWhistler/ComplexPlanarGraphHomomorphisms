module

public import SymPlGH.Paper.Section21IsingFamilies

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Theorem 21.8 in the printed form

Theorem 21.8 (Ising families on `𝔽₂ᵉ`): let `F` be a signature set on `𝔽₂ᵉ` such that
`Pl-#CSP(F)` is not `#P`-hard and the closure of its binary gadget values contains an Ising
product `∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with algebraic numbers `0 < κⱼ < 1`. Then there is a partition of the
bits into groups such that `𝒴`, the component of the closure through the all-ones matrix, is the
set of the matrices `c ⊗ⱼ K_{g(j)}`, `K_g = α_g I + β_g 𝟙`, one pair `α_g, β_g` for each group
`g` (a tied Ising family). Moreover every limit of binary gadget values with nonzero trace lies in
`𝒴`, every member of `𝒴` is symmetric, and the couplings `κⱼ` are equal on each group.

The signature set is a list of signatures over an exact field `F`, read on the cube colours
(`atomTensors`); its gadgets are those of `Pl-#CSP(F)` (`NoMirror.GenPal`), with no closure under
conjugate mirrors and no conjugation-closed field. The closure of the binary gadget values is
`NoMirror.frameZero`, the Zariski closure of their exact coordinates, a cone. The couplings `κⱼ`
are taken in the presentation field: the exact field is any number field that contains the
entries of the atoms and the `κⱼ`. The scalar `c` of the family is written out, since the family
is a cone over the exact field.
-/

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor)
open SymPlGH SymPlGH.Structure.Frame
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open scoped Classical Matrix

/-- The tied Ising family of a grouping `grp` of the bits: the matrices
`c ⊗ⱼ (α_{grp j} I + β_{grp j} 𝟙)`. -/
def tiedIsingFamily {K : Type} [Field K] {e m : ℕ} (grp : Fin e → Fin m) : Set (CubeMatrix e K) :=
  {Z | ∃ (c : K) (α β : Fin m → K), ∀ x y : Cube e,
    Z x y = c * ∏ j, (α (grp j) * (if x j = y j then 1 else 0) + β (grp j))}

/-- A matrix is in the tied Ising family exactly when it is a tied two-weight matrix. -/
theorem mem_tiedIsingFamily_iff {K : Type} [Field K] {e m : ℕ} (grp : Fin e → Fin m)
    (Z : CubeMatrix e K) :
    Z ∈ tiedIsingFamily grp ↔ ∃ (c : K) (w : Fin m × Bool → K), Z = tiedTwoWeightMatrix grp c w := by
  constructor
  · rintro ⟨c, α, β, hZ⟩
    refine ⟨c, fun p => if p.2 then α p.1 + β p.1 else β p.1, ?_⟩
    ext x y
    rw [hZ x y]
    simp only [tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : x j = y j <;> simp [h]
  · rintro ⟨c, w, rfl⟩
    refine ⟨c, fun g => w (g, true) - w (g, false), fun g => w (g, false), fun x y => ?_⟩
    simp only [tiedTwoWeightMatrix, tiedBinaryWeight, Matrix.of_apply]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : x j = y j <;> simp [h]

/-- **Theorem 21.8** (Ising families on `𝔽₂ᵉ`), as printed. Let `atoms` be a signature set on
`𝔽₂ᵉ` over an exact field whose planar `#CSP` is not `#P`-hard, and let the closure of its binary
gadget values contain a matrix `T` whose complex reading is the Ising product
`∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with `0 < κⱼ < 1`; the `κⱼ` are taken in the presentation field, which is any
number field containing the entries of the atoms and the `κⱼ`. Then there are groups of the bits
(a surjection `grp` onto the groups) such that the component `𝒴` of the closure through the
all-ones matrix is the tied Ising family of the groups; every member of the closure with nonzero
trace lies in `𝒴`; every member of `𝒴` is symmetric; and the couplings `κⱼ` are equal on each
group. -/
theorem theorem_21_isingFamilies_printed (F : PlanarCounting.Statement.ExactFieldPresentation)
    {e d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (T : CubeMatrix e F.K) (member : T ∈ NoMirror.frameZero F (atomTensors F cube atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (ising : ∀ x y : Cube e,
      F.complexEmbedding (T x y) = ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (NoMirror.frameZero F (atomTensors F cube atoms))
          NoMirror.frameZero_ones = tiedIsingFamily grp ∧
      (∀ Z ∈ NoMirror.frameZero F (atomTensors F cube atoms), Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent (NoMirror.frameZero F (atomTensors F cube atoms))
          NoMirror.frameZero_ones) ∧
      (∀ Z ∈ matrixAllOnesComponent (NoMirror.frameZero F (atomTensors F cube atoms))
          NoMirror.frameZero_ones, Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → κ i = κ j) := by
  have : CharZero F.K := F.charZero
  have read : ∀ x y, F.complexEmbedding (T x y) = (tensor κ x y : ℂ) := by
    intro x y
    rw [ising x y, tensor, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : x j = y j <;> simp [PlanarHom.Boolean.W, h]
  obtain ⟨m, grp, frame, onto, same, absorb, symm, ties⟩ :=
    isingFamilies_of_isingProduct F cube atoms notHard T member κ strict read
  have comp : matrixAllOnesComponent (NoMirror.frameZero F (atomTensors F cube atoms))
      NoMirror.frameZero_ones = matrixAllOnesComponent frame.matrices frame.ones := by
    have key : ∀ (S : Set (CubeMatrix e F.K)) (h₁ : frameOnes ∈ S), S = frame.matrices →
        matrixAllOnesComponent S h₁ = matrixAllOnesComponent frame.matrices frame.ones := by
      rintro S h₁ rfl
      rfl
    exact key _ _ same.symm
  have family : matrixAllOnesComponent frame.matrices frame.ones = tiedIsingFamily grp := by
    ext Z
    rw [frame.component, mem_tiedIsingFamily_iff]
    constructor
    · exact exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier grp Z
    · rintro ⟨c, w, rfl⟩
      exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp c w
  refine ⟨m, grp, onto, comp.trans family, fun Z hZ live => ?_, fun Z hZ => ?_, ties⟩
  · rw [comp]
    exact absorb Z (same ▸ hZ) live
  · rw [comp] at hZ
    exact symm Z hZ

end SymPlGH.Paper.IsingFamilies
