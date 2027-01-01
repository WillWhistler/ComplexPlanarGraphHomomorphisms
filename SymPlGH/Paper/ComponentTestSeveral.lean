module

public import SymPlGH.Hardness.Ordinary.CableLiftProof
public import SymPlGH.Hardness.Ordinary.BlockFrame
public import SymPlGH.Hardness.Sorted.Writer.Main
public import SymPlGH.Problem.CablePairCofacial
public import SymPlGH.Problem.PairGlue

/-!
# The component test for functions of several bit vectors pinned at two roots

The one-argument component test (`SymPlGH.Hardness.Ordinary.blockFrame`) starts
from a finite list of binary matrices on the cube `Cube e` whose plane graphs
are evaluated with an oracle for a host that is not #P-hard. Here the list is
replaced by functions of several bit vectors, each obtained from an insertable
list on the colours by pinning at two roots.

The setting is a `CableSetting`: binary labels on a colour type with
undirected access to the host (the insertable list), block ties on two strands,
and the coloured pairs of one pair of blocks read as bit vectors by a map `κ`
with fibres of equal size. A function `f` of `n` bit vectors on the cube is
obtained from the list by pinning at two roots when it has a `LiftedAtom`: a
signature on the coloured pairs, drawn with cables of width two, vanishing off
the blocks on both strands, and equal to `w^{-n} f(κ ·)` on the pair of blocks.
The pinned values are read by probes glued at both roots
(`SymPlGH.MixedRootedPair.rootedPairMixedFiniteQueryOn`), the roots staying
on one face (`SymPlGH.MixedRootedPair.pair_cable_cofacial`,
`SymPlGH.MixedRootedPair.pair_glue_cofacial`), and the restriction of the
lifted palette to the pair of blocks has access
(`SymPlGH.Hardness.Ordinary.atomPaletteAccess_restrictPair`), which gives the
atom access of the palette (`Moments.atomAccess_of_lifted`).

* `atomAccess_pinnedPair`: the atom access, with the two plane statements for
  two roots discharged.
* `componentTest_pinnedPair`: if the host is not #P-hard and some limit of
  gadget values with two legs (a member of `Cycles.frameZero`) is an Ising
  product with couplings strictly between `0` and `1`, then the conclusions of
  the component test hold for these limits: (i) they form a tied Ising family
  (a `TiedBinaryFrame`), to which every limit of nonzero trace belongs, as a
  tied two-weight matrix; (ii) a limit `u ū^T` with `u ≠ 0` has `u` a multiple
  of a character; (iii) a limit `u u^T` with `u` real, nonnegative and nonzero
  has `u` constant.
* `const_of_pinnedPair_mem`: a member of the signature set with two legs of
  the form `u u^T`, `u` nonnegative, has `u` constant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ComponentTestSeveral

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.Core SymPlGH
local notation "Cube" => PlanarHom.Boolean.Cube
open scoped ComplexConjugate Matrix

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

/-- **Atom access of functions pinned at two roots.** If every atom tensor of
`pal` (a member, the conjugate mirror of a member, `eq3` or the zero binary)
is obtained from the insertable list of the setting `S` by pinning at two
roots, and so is the identity, then every palette of atom readings of `pal` on
the colours `Fin d` (with identities on the right) has access to the host. -/
theorem atomAccess_pinnedPair (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S)) {d : ℕ} (cube : Fin d ≃ Cube e) :
    AtomAccess host F pal cube :=
  atomAccess_of_lifted SymPlGH.MixedRootedPair.pair_cable_cofacial
    SymPlGH.MixedRootedPair.pair_glue_cofacial S pal (fun hf => Classical.choice (atoms hf))
    (Classical.choice ident) cube

/-- The values of the members of a palette whose members are pinned at two
roots lie in the coefficient field of the setting. -/
theorem pal_mem_coeffField (S : CableSetting host F e) {pal : ℕ → Set (Cycles.Tensor e)}
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → Nonempty (LiftedAtom S n f))
    {n : ℕ} {f : Cycles.Tensor e} (hf : f ∈ pal n) :
    ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F := by
  obtain ⟨A⟩ := atoms (Or.inl hf)
  exact A.mem_coeffField

/-- A limit of nonzero trace of a tied binary frame is a tied product
diagonal in the Walsh basis and a tied two-weight matrix. -/
theorem tiedTwoWeight_of_frame {g : ℕ} {group : Fin e → Fin g} (frame : TiedBinaryFrame group F.K)
    {Z : CubeMatrix e F.K} (hZ : Z ∈ frame.matrices) (trace : Z.trace ≠ 0) :
    IsTiedProductDiagonal group (binaryFourier Z) ∧
      ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w := by
  have live : IsTiedProductDiagonal group (binaryFourier Z) :=
    frame.isTiedProductDiagonal_of_trace_ne_zero Z hZ (by rwa [binaryFourier_trace])
  exact ⟨live, exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z live⟩

/-- In a tied binary frame, a member `u ū^T` with `u ≠ 0` has `u` a multiple
of a character of the cube. -/
theorem character_of_frame {g : ℕ} {group : Fin e → Fin g} (frame : TiedBinaryFrame group F.K)
    {Z : CubeMatrix e F.K} (hZ : Z ∈ frame.matrices) (U : Cube e → ℂ)
    (readZ : ∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) (hU : U ≠ 0) :
    ∃ (a : Cube e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x := by
  have trace : Z.trace ≠ 0 := by
    intro zero
    have tr := congrArg F.complexEmbedding zero
    rw [map_zero, Matrix.trace, map_sum] at tr
    simp only [Matrix.diag, readZ, Complex.mul_conj] at tr
    have real : (∑ x, Complex.normSq (U x) : ℝ) = 0 := by exact_mod_cast tr
    apply hU
    funext x
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (U y))).mp
      real x (Finset.mem_univ x)
    simpa using each
  have diagK := diagonal_offDiag group (binaryFourier Z) (tiedTwoWeight_of_frame frame hZ trace).1
  apply eq_smul_character_of_rankOne U hU
  intro a b hab
  have mapZ : Z.map F.complexEmbedding = Matrix.of fun x y => U x * conj (U y) := by
    ext x y
    simp [readZ]
  rw [← mapZ, binaryFourier_map]
  simp [diagK a b hab]

/-- In a tied binary frame, a member `u u^T` with `u` real, nonnegative and
nonzero has `u` constant. -/
theorem const_of_frame {g : ℕ} {group : Fin e → Fin g} (frame : TiedBinaryFrame group F.K)
    {Z : CubeMatrix e F.K} (hZ : Z ∈ frame.matrices) (U : Cube e → ℝ)
    (readZ : ∀ x y, F.complexEmbedding (Z x y) = U x * U y) (nonneg : ∀ x, 0 ≤ U x) (hU : U ≠ 0) :
    ∀ x y, U x = U y := by
  have hUc : (fun x => (U x : ℂ)) ≠ 0 := by
    intro zero
    apply hU
    funext x
    have := congrFun zero x
    simpa using this
  obtain ⟨a, c, form⟩ := character_of_frame frame hZ (fun x => (U x : ℂ)) (fun x y => by
    rw [readZ]; simp) hUc
  exact const_of_nonneg_character U hU nonneg a c form

/-- **The component test for functions of several bit vectors pinned at two
roots.** Let the host not be #P-hard, let `S` be a width-two cable setting
over an insertable list with access to the host, and let `pal` be a set of
functions of several bit vectors on the cube, over an exact field closed under
conjugation, every atom tensor of which (and the identity) is obtained from the
list by pinning at two roots. If some limit `T` of gadget values of `pal` with
two legs is an Ising product `∏ r_j^{[x_j ≠ y_j]}` with `0 < r_j < 1`, then:

* (i) the limits of gadget values with two legs form a tied binary frame
  (a tied Ising family) for a surjective grouping of the bits, and every such
  limit of nonzero trace is diagonal as a tied product in the Walsh basis and
  is a tied two-weight matrix;
* (ii) a limit `u ū^T` with `u ≠ 0` has `u` a multiple of a character;
* (iii) a limit `u u^T` with `u` real, nonnegative and nonzero has `u`
  constant. -/
theorem componentTest_pinnedPair (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S))
    (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin e → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧ frame.matrices = frameZero F pal ∧
      (∀ Z ∈ frameZero F pal, Z.trace ≠ 0 →
        IsTiedProductDiagonal group (binaryFourier Z) ∧
          ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w) ∧
      (∀ Z ∈ frameZero F pal, ∀ U : Cube e → ℂ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
          ∃ (a : Cube e) (c : ℂ), ∀ x, U x = c * booleanCharacter a x) ∧
      (∀ Z ∈ frameZero F pal, ∀ U : Cube e → ℝ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * U y) → (∀ x, 0 ≤ U x) → U ≠ 0 →
          ∀ x y, U x = U y) := by
  let cube : Fin (Fintype.card (Cube e)) ≃ Cube e := (Fintype.equivFin (Cube e)).symm
  have access := atomAccess_pinnedPair S pal atoms ident cube
  have hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F := fun hf => pal_mem_coeffField S atoms hf
  have half := uniformHalf_mem_frameZero F pal T member r strict read
  obtain ⟨g, group, frame, onto, same⟩ := exists_frame_frameZero F pal half
    (chart_frameZero_of_atoms host nonhard F pal cube (Writer.graphHolantWriter F cube)
      access hS hpal half)
  refine ⟨g, group, frame, onto, same, fun Z hZ trace => ?_, fun Z hZ U readZ hU => ?_,
    fun Z hZ U readZ nonneg hU => ?_⟩
  · exact tiedTwoWeight_of_frame frame (same ▸ hZ) trace
  · exact character_of_frame frame (same ▸ hZ) U readZ hU
  · exact const_of_frame frame (same ▸ hZ) U readZ nonneg hU

/-- **A nonnegative unary pinned at two roots is constant.** Under the
hypotheses of `componentTest_pinnedPair`, if the function `u u^T` of two bit
vectors, `u` real and nonnegative, is a member of `pal`, then `u` is
constant. -/
theorem const_of_pinnedPair_mem (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (S : CableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → Nonempty (LiftedAtom S n f))
    (ident : Nonempty (LiftedIdentity S))
    (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ))
    (u : Cube e → ℝ) (nonneg : ∀ x, 0 ≤ u x)
    (hu : (fun l : List (Cube e) => ((u (l.getD 0 cube0) * u (l.getD 1 cube0) : ℝ) : ℂ)) ∈ pal 2) :
    ∀ x y, u x = u y := by
  by_cases zero : u = 0
  · intro x y; simp [zero]
  obtain ⟨-, -, -, -, -, -, -, constant⟩ :=
    componentTest_pinnedPair nonhard hS S pal atoms ident T member r strict read
  have values := pal_mem_coeffField S atoms hu
  choose A hA using fun x y => values [x, y] rfl
  have mem : (Matrix.of fun x y => A x y) ∈ frameZero F pal :=
    mem_frameZero_of_genPal (GenPal.atom hu) fun x y => by rw [Matrix.of_apply, hA x y]
  exact constant _ mem u (fun x y => by simp [hA x y]) nonneg zero

end SymPlGH.Paper.ComponentTestSeveral
