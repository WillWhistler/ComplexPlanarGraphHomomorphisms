module

public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus
public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology

/-!
# Odd invertibles lie on finitely many lines

Corollary 31.5 (first half), in matrix form.

Let `A` be an invertible matrix and `B` its entrywise inverse. The **odd
image** of a matrix `Y` is `(Y A) ∘ B`; it sends the identity to the
all-ones matrix `J`. Suppose the odd images of a matrix monoid `S` lie in
a closed set `Z` in which every irreducible set through `J` lies on the
line `kJ` (in the application `S` is the odd library and `Z` the zero or
torsion locus of Lemma 10.8, by Lemma 31.4). Then:

* `oddFamily_scalar`: every irreducible set through `I` whose odd images
  lie in `Z` is contained in the scalar line `kI`, also at its singular
  points;
* `odd_units_finite_lines`: the invertible elements of `S` lie on finitely
  many lines through the origin.

The second is the closed-submonoid argument of Corollary 31.5: the relative
closure of `S` in the invertible matrices is a group
(`matrixRelativeUnitClosureSubgroup`), it is Noetherian, and the
translate of each of its finitely many irreducible components by the
inverse of one of its points is an irreducible family through `I` inside
the closure, hence scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH SymPlGH.TwoSorted
open scoped Matrix

variable {K : Type} [Field K] {X : Type} [Fintype X] [DecidableEq X]

/-- The line through `Y`. -/
def scalarLine (Y : Matrix X X K) : Set (Matrix X X K) := {T | ∃ c : K, T = c • Y}

/-- A closed set of matrices in which every irreducible set through the
all-ones matrix lies on the line `kJ` (the conclusion of Corollary 31.5
for every irreducible set through `J`). -/
def JFlat (Z : Set (Matrix X X K)) : Prop :=
  @IsClosed _ (matrixFrameTopology X K) Z ∧
    ∀ T : Set (Matrix X X K), @IsIrreducible _ (matrixFrameTopology X K) T →
      frameOnes ∈ T → T ⊆ Z → T ⊆ scalarLine frameOnes

/-- The odd image `(Y A) ∘ B`: series composition with the edge and
parallel composition with its conjugate Corollary 31.5. -/
def oddImage (A B Y : Matrix X X K) : Matrix X X K :=
  Matrix.of fun i j => (Y * A) i j * B i j

/-- Its coordinate polynomials. -/
def oddImagePoly (A B : Matrix X X K) : X × X → MvPolynomial (X × X) K :=
  fun ij => rightMultiplyPolynomial A ij * MvPolynomial.C (B ij.1 ij.2)

omit [DecidableEq X] in
/-- The odd image is given by a fixed tuple of polynomials in the matrix coordinates. -/
theorem polynomialTupleMap_oddImage (A B Y : Matrix X X K) :
    polynomialTupleMap (oddImagePoly A B) (matrixCoordinates Y) =
      matrixCoordinates (oddImage A B Y) := by
  funext ij
  have h := congrFun (polynomialTupleMap_rightMultiply A Y) ij
  simp only [polynomialTupleMap, oddImagePoly, MvPolynomial.eval_mul, MvPolynomial.eval_C] at h ⊢
  rw [h]
  rfl

omit [DecidableEq X] in
/-- The odd image is continuous in the frame topology. -/
theorem oddImage_continuous (A B : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (oddImage A B) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  apply continuous_induced_rng.mpr
  have comp := (polynomialTupleMap_continuous (oddImagePoly A B)).comp
    (continuous_induced_dom : Continuous (matrixCoordinates (X := X) (F := K)))
  convert comp using 1
  funext Y
  exact (polynomialTupleMap_oddImage A B Y).symm

/-- When `A ∘ B` is all ones, the odd image of the identity is the all-ones matrix. -/
theorem oddImage_one (A B : Matrix X X K) (hAB : ∀ i j, A i j * B i j = 1) :
    oddImage A B 1 = frameOnes := by
  ext i j
  simp [oddImage, frameOnes, hAB]

/-- The odd image is on the line `kJ` exactly at the scalar matrices. -/
theorem eq_smul_one_of_oddImage (A B : Matrix X X K) (hA : IsUnit A)
    (hAB : ∀ i j, A i j * B i j = 1) {Y : Matrix X X K} {c : K}
    (h : oddImage A B Y = c • frameOnes) : Y = c • 1 := by
  have hYA : Y * A = c • A := by
    ext i j
    have e := congrFun (congrFun h i) j
    simp only [oddImage, Matrix.of_apply, Matrix.smul_apply, frameOnes, smul_eq_mul,
      mul_one] at e
    have hB : B i j ≠ 0 := right_ne_zero_of_mul_eq_one (hAB i j)
    have hAij : A i j = (B i j)⁻¹ := eq_inv_of_mul_eq_one_left (hAB i j)
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [hAij]
    field_simp
    exact e
  obtain ⟨u, rfl⟩ := hA
  have := congrArg (· * (↑u⁻¹ : Matrix X X K)) hYA
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.smul_mul] at this
  exact this

/-- **(Corollary 31.5)**: an irreducible family through `I` whose odd images
lie in a `J`-flat set is scalar, also at its singular points. -/
theorem oddFamily_scalar (A B : Matrix X X K) (hA : IsUnit A) (hAB : ∀ i j, A i j * B i j = 1)
    {Z : Set (Matrix X X K)} (hZ : JFlat Z) (T : Set (Matrix X X K))
    (hT : @IsIrreducible _ (matrixFrameTopology X K) T) (one : (1 : Matrix X X K) ∈ T)
    (hTZ : ∀ Y ∈ T, oddImage A B Y ∈ Z) : T ⊆ scalarLine 1 := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have hirr : IsIrreducible (oddImage A B '' T) :=
    hT.image _ (oddImage_continuous A B).continuousOn
  have hsub := hZ.2 _ hirr ⟨1, one, oddImage_one A B hAB⟩ (by
    rintro _ ⟨Y, hY, rfl⟩; exact hTZ Y hY)
  intro Y hY
  obtain ⟨c, hc⟩ := hsub ⟨Y, hY, rfl⟩
  exact ⟨c, eq_smul_one_of_oddImage A B hA hAB hc⟩

/-- Members of the relative unit closure of `S` stay in every closed
set containing `S`. -/
theorem mem_of_relativeClosure {W : Set (Matrix X X K)}
    (hW : @IsClosed _ (matrixFrameTopology X K) W) (S : Submonoid (Matrix X X K))
    (hS : (S : Set (Matrix X X K)) ⊆ W) {Y : Matrix X X K}
    (hY : matrixCoordinates Y ∈ polynomialClosure (matrixCoordinates '' (S : Set (Matrix X X K)))) :
    Y ∈ W := by
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  obtain ⟨C, hC, hWC⟩ := (@isClosed_induced_iff _ _ (affinePolynomialTopology (X × X) K)
    W matrixCoordinates).mp hW
  have hD : polynomialClosure C = C := (isClosed_affinePolynomialTopology_iff _).mp hC
  have hsub : matrixCoordinates '' (S : Set (Matrix X X K)) ⊆ C := by
    rintro _ ⟨V, hV, rfl⟩
    have := hS hV
    rw [← hWC] at this
    exact this
  have := polynomialClosure_mono hsub hY
  rw [hD] at this
  rw [← hWC]
  exact this

/-- **The closed-submonoid argument** (Corollary 31.5). Let `W` be a closed
set of matrices in which every irreducible set through `I` is scalar.
Then the invertible elements of any matrix monoid inside `W` lie on
finitely many lines. -/
theorem units_finite_lines {W : Set (Matrix X X K)}
    (hW : @IsClosed _ (matrixFrameTopology X K) W)
    (scal : ∀ T : Set (Matrix X X K), @IsIrreducible _ (matrixFrameTopology X K) T →
      (1 : Matrix X X K) ∈ T → T ⊆ W → T ⊆ scalarLine 1)
    (S : Submonoid (Matrix X X K)) (hS : (S : Set (Matrix X X K)) ⊆ W) :
    ∃ F : Finset (Matrix X X K), ∀ Y ∈ S, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G := by
  classical
  let : TopologicalSpace (Matrix X X K)ˣ := matrixUnitPolynomialTopology
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let : TopologicalSpace.NoetherianSpace (Matrix X X K)ˣ := matrixUnitPolynomialTopology_noetherian
  let H := matrixRelativeUnitClosureSubgroup S
  let Hs := ↥(H : Set (Matrix X X K)ˣ)
  have hfin : (irreducibleComponents Hs).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let rep : Set Hs → Matrix X X K := fun D =>
    if h : D.Nonempty then ((h.some : Hs).val : Matrix X X K) else 0
  refine ⟨(hfin.image rep).toFinset, ?_⟩
  intro Y hY hunit
  let u := hunit.unit
  have huH : u ∈ H := mem_matrixRelativeUnitClosureSubgroup_of_mem S u (by
    rw [IsUnit.unit_spec]; exact hY)
  let x : Hs := ⟨u, huH⟩
  let D := irreducibleComponent x
  have hDne : D.Nonempty := ⟨x, mem_irreducibleComponent⟩
  let g : Hs := hDne.some
  have hg : g ∈ D := hDne.some_mem
  -- translate the component back to the identity
  let f : Hs → Matrix X X K := fun h => ((g.val⁻¹ : (Matrix X X K)ˣ) : Matrix X X K) * h.val.val
  have hcont : Continuous f := by
    apply continuous_induced_rng.mpr
    have hc : Continuous (fun v : (Matrix X X K)ˣ => matrixCoordinates (v : Matrix X X K)) :=
      continuous_induced_dom
    have := ((polynomialTupleMap_continuous (leftMultiplyPolynomial
      ((g.val⁻¹ : (Matrix X X K)ˣ) : Matrix X X K))).comp hc).comp
      (continuous_subtypeVal (p := fun v => v ∈ (H : Set (Matrix X X K)ˣ)))
    convert this using 1
    funext h
    simp only [Function.comp_apply, f, polynomialTupleMap_leftMultiply]
  have hirr : IsIrreducible (f '' D) :=
    (isIrreducible_irreducibleComponent).image f hcont.continuousOn
  have hone : (1 : Matrix X X K) ∈ f '' D := ⟨g, hg, by simp [f]⟩
  have hclosure : f '' D ⊆ W := by
    rintro _ ⟨h, -, rfl⟩
    have hmem : g.val⁻¹ * h.val ∈ H := H.mul_mem (H.inv_mem g.2) h.2
    exact mem_of_relativeClosure hW S hS hmem.1
  obtain ⟨c, hc⟩ := scal (f '' D) hirr hone hclosure ⟨x, mem_irreducibleComponent, rfl⟩
  refine ⟨rep D, ?_, c, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨D, irreducibleComponent_mem_irreducibleComponents x, rfl⟩
  · have hrep : rep D = (g.val : Matrix X X K) := by simp [rep, hDne, g]
    rw [hrep]
    have e : (g.val : Matrix X X K) * (((g.val⁻¹ : (Matrix X X K)ˣ) : Matrix X X K) * Y) =
        (g.val : Matrix X X K) * (c • 1) := by
      rw [← hc]; rfl
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e
    exact e

omit [DecidableEq X] in
/-- The preimage of a closed set of matrices under the odd image is closed. -/
theorem isClosed_oddImage_preimage (A B : Matrix X X K) {Z : Set (Matrix X X K)}
    (hZ : @IsClosed _ (matrixFrameTopology X K) Z) :
    @IsClosed _ (matrixFrameTopology X K) {Y | oddImage A B Y ∈ Z} :=
  @IsClosed.preimage _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) _
    (oddImage_continuous A B) _ hZ

/-- **(Corollary 31.5)**: the invertible elements of a matrix monoid whose
odd images lie in a `J`-flat set lie on finitely many lines. -/
theorem odd_units_finite_lines (A B : Matrix X X K) (hA : IsUnit A)
    (hAB : ∀ i j, A i j * B i j = 1) {Z : Set (Matrix X X K)} (hZ : JFlat Z)
    (S : Submonoid (Matrix X X K)) (hS : ∀ Y ∈ S, oddImage A B Y ∈ Z) :
    ∃ F : Finset (Matrix X X K), ∀ Y ∈ S, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G :=
  units_finite_lines (isClosed_oddImage_preimage A B hZ.1)
    (fun T hT one hTW => oddFamily_scalar A B hA hAB hZ T hT one hTW) S hS

/-! ### Even families through the identity -/

/-- The even-to-odd map `X ↦ X ∘ C`, with `C` of diagonal one and no
zero entry (in the text `C = S`, parallel composition with the edge). -/
def evenImage (A B C Y : Matrix X X K) : Matrix X X K := oddImage A B (Matrix.of fun i j => Y i j * C i j)

omit [DecidableEq X] in
/-- The even image is continuous in the frame topology. -/
theorem evenImage_continuous (A B C : Matrix X X K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) (evenImage A B C) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have h : Continuous (fun Y : Matrix X X K => C ⊙ Y) := matrixFrame_hadamard_left_continuous C
  have e : (fun Y : Matrix X X K => Matrix.of fun i j => Y i j * C i j) = fun Y => C ⊙ Y := by
    funext Y; ext i j; simp [Matrix.hadamard, mul_comm]
  have h' : Continuous (fun Y : Matrix X X K => Matrix.of fun i j => Y i j * C i j) := by
    rw [e]; exact h
  exact (oddImage_continuous A B).comp h'

/-- **Corollary 31.5**: for an even family through `I`, multiplying
entrywise by `S` gives an odd family through `I`. An irreducible family
through `I` whose even images lie in a `J`-flat set is scalar. -/
theorem evenFamily_scalar (A B C : Matrix X X K) (hA : IsUnit A) (hAB : ∀ i j, A i j * B i j = 1)
    (hCdiag : ∀ i, C i i = 1) (hC : ∀ i j, C i j ≠ 0)
    {Z : Set (Matrix X X K)} (hZ : JFlat Z) (T : Set (Matrix X X K))
    (hT : @IsIrreducible _ (matrixFrameTopology X K) T) (one : (1 : Matrix X X K) ∈ T)
    (hTZ : ∀ Y ∈ T, evenImage A B C Y ∈ Z) : T ⊆ scalarLine 1 := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let ψ : Matrix X X K → Matrix X X K := fun Y => Matrix.of fun i j => Y i j * C i j
  have hψ : Continuous ψ := by
    have h : Continuous (fun Y : Matrix X X K => C ⊙ Y) := matrixFrame_hadamard_left_continuous C
    convert h using 1
    funext Y; ext i j; simp [ψ, Matrix.hadamard, mul_comm]
  have hψ1 : ψ 1 = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [ψ, hCdiag]
    · simp [ψ, Matrix.one_apply_ne h]
  have hsc := oddFamily_scalar A B hA hAB hZ (ψ '' T) (hT.image ψ hψ.continuousOn)
    ⟨1, one, hψ1⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact hTZ Y hY)
  intro Y hY
  obtain ⟨c, hc⟩ := hsc ⟨Y, hY, rfl⟩
  refine ⟨c, ?_⟩
  ext i j
  have e := congrFun (congrFun hc i) j
  simp only [ψ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at e
  by_cases h : i = j
  · subst h
    simpa [hCdiag] using e
  · simp only [Matrix.one_apply_ne h, mul_zero] at e
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne h, mul_zero]
    exact (mul_eq_zero.mp e).resolve_right (hC i j)

omit [DecidableEq X] in
/-- The preimage of a closed set of matrices under the even image is closed. -/
theorem isClosed_evenImage_preimage (A B C : Matrix X X K) {Z : Set (Matrix X X K)}
    (hZ : @IsClosed _ (matrixFrameTopology X K) Z) :
    @IsClosed _ (matrixFrameTopology X K) {Y | evenImage A B C Y ∈ Z} :=
  @IsClosed.preimage _ _ (matrixFrameTopology X K) (matrixFrameTopology X K) _
    (evenImage_continuous A B C) _ hZ

/-- The invertible elements of an even monoid lie on finitely many lines. -/
theorem even_units_finite_lines (A B C : Matrix X X K) (hA : IsUnit A)
    (hAB : ∀ i j, A i j * B i j = 1) (hCdiag : ∀ i, C i i = 1) (hC : ∀ i j, C i j ≠ 0)
    {Z : Set (Matrix X X K)} (hZ : JFlat Z)
    (S : Submonoid (Matrix X X K)) (hS : ∀ Y ∈ S, evenImage A B C Y ∈ Z) :
    ∃ F : Finset (Matrix X X K), ∀ Y ∈ S, IsUnit Y → ∃ G ∈ F, Y ∈ scalarLine G :=
  units_finite_lines (isClosed_evenImage_preimage A B C hZ.1)
    (fun T hT one hTW => evenFamily_scalar A B C hA hAB hCdiag hC hZ T hT one hTW) S hS

end SymPlGH.Hardness.Ordinary
