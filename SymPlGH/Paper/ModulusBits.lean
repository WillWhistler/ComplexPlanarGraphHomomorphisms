module

public import SymPlGH.Paper.ComponentTestSeveral

/-!
# The component test for a set of functions of several bit vectors

This is the component test of Lemma 31.7 for a set `pal` of functions of several arguments
on the cube `F₂^e`, of various arities, finite or infinite, with values in one number field closed
under complex conjugation, each obtained (with its conjugate mirror image, the equality on three
legs, the zero matrix and the identity) from one insertable list by pinning at two roots.

* `tiedTwoWeightMatrix_mem`: a tied binary frame contains every member of the tied Ising family of
  its grouping, the matrices `c ∏_i w(g(i), [x_i = y_i])`, that is `⊗_i (α_{g(i)} I + β_{g(i)} J)`.
* `matrixAllOnesComponent_eq`: the component of the frame through the all-ones matrix is exactly
  this tied Ising family.
* `modulus_componentTest`: if the host is not #P-hard and some limit of gadget
  values of `pal` with two legs is an Ising product with couplings strictly between `0` and `1`,
  then conclusions (i) to (iii) of Lemma 31.7 hold for the limits of gadget values of `pal` with
  two legs (the set `Cycles.frameZero`): (i) these limits form a tied binary frame, they contain a
  tied Ising family, which is the component of the limits through the all-ones matrix, and every
  limit of nonzero trace belongs to it; (ii) a limit `u ū^T` with `u ≠ 0` has `u` a multiple of a
  character; (iii) a limit `u u^T` with `u` real, nonnegative and nonzero has `u` constant; and a
  member `u u^T` of `pal` with `u` real and nonnegative has `u` constant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusBits

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.ComponentTestSeveral
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.Core SymPlGH
local notation "Cube" => PlanarHom.Boolean.Cube
open scoped ComplexConjugate Matrix

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **A tied binary frame contains the tied Ising family of its grouping.** -/
theorem tiedTwoWeightMatrix_mem {K G : Type} [Field K] [NeZero (2 : K)] {d : ℕ} {group : Fin d → G}
    (frame : TiedBinaryFrame group K) (c : K) (w : G × Bool → K) :
    tiedTwoWeightMatrix group c w ∈ frame.matrices :=
  matrixAllOnesComponent_subset _ frame.ones
    ((frame.component _).mpr (isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix group c w))

/-- **The component through the all-ones matrix of a tied binary frame is the tied Ising family of
its grouping.** -/
theorem matrixAllOnesComponent_eq {K G : Type} [Field K] [NeZero (2 : K)] {d : ℕ}
    {group : Fin d → G} (frame : TiedBinaryFrame group K) :
    matrixAllOnesComponent frame.matrices frame.ones =
      {Z | ∃ (c : K) (w : G × Bool → K), Z = tiedTwoWeightMatrix group c w} := by
  ext Z
  rw [frame.component]
  constructor
  · exact exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z
  · rintro ⟨c, w, rfl⟩
    exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix group c w

/-- **The component test with several arguments.** Let the host not be #P-hard, let `S` be a width-two cable setting over an insertable
list (the cables over one triple), and let `pal` be a set, finite or infinite, of functions of
several bit vectors on the cube, of various arities, with values in one number field closed under
complex conjugation, such that every member, the conjugate mirror image of every member, the
equality on three legs, the zero matrix and the identity are obtained from the list by pinning at
two roots. If some limit `T` of gadget values of `pal` with two legs is an Ising product
`∏ r_j^{[x_j ≠ y_j]}` with `0 < r_j < 1`, then, for a surjective grouping of the bits:

* (i) the limits of gadget values with two legs form a tied binary frame; they contain the tied Ising
  family of the grouping, which is their component through the all-ones matrix; and every such
  limit of nonzero trace belongs to the family, diagonal as a tied product in the Walsh basis;
* (ii) a limit `u ū^T` with `u ≠ 0` has `u` a multiple of a character;
* (iii) a limit `u u^T` with `u` real, nonnegative and nonzero has `u` constant;
* in particular, a member `u u^T` of `pal` with `u` real and nonnegative has `u` constant. -/
theorem modulus_componentTest (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S))
    (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin e → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = frameZero F pal ∧
      (∀ (c : F.K) (w : Fin g × Bool → F.K), tiedTwoWeightMatrix group c w ∈ frameZero F pal) ∧
      matrixAllOnesComponent frame.matrices frame.ones =
        {Z | ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w} ∧
      (∀ Z ∈ frameZero F pal, Z.trace ≠ 0 →
        IsTiedProductDiagonal group (binaryFourier Z) ∧
          ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w) ∧
      (∀ Z ∈ frameZero F pal, ∀ U : Cube e → ℂ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
          ∃ (a : Cube e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x) ∧
      (∀ Z ∈ frameZero F pal, ∀ U : Cube e → ℝ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * U y) → (∀ x, 0 ≤ U x) → U ≠ 0 →
          ∀ x y, U x = U y) ∧
      (∀ u : Cube e → ℝ, (∀ x, 0 ≤ u x) →
        (fun l : List (Cube e) => ((u (l.getD 0 cube0) * u (l.getD 1 cube0) : ℝ) : ℂ)) ∈ pal 2 →
          ∀ x y, u x = u y) := by
  obtain ⟨g, group, frame, onto, same, live, character, constant⟩ :=
    componentTest_pinnedPair nonhard hS S pal atoms ident T member r strict read
  refine ⟨g, group, frame, onto, same, fun c w => same ▸ tiedTwoWeightMatrix_mem frame c w,
    matrixAllOnesComponent_eq frame, live, character, constant, fun u nonneg hu => ?_⟩
  exact const_of_pinnedPair_mem nonhard hS S pal atoms ident T member r strict read u nonneg hu

end SymPlGH.Paper.ModulusBits
