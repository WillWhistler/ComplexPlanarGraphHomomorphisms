module

public import SymPlGH.Paper.IsingFamiliesPrinted
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

/-!
# Theorem 21.8 for the complex closure

Section 21 takes the closure of a collection of binaries to be the set of all complex matrices
at which every complex polynomial vanishes that vanishes at all scalar multiples of members of
the collection (the Zariski closure of these scalar multiples). Here this closure of the binary
gadget values of a signature set over an exact field is `gadgetClosure`, and `𝒴` is its
component through the all-ones matrix, both taken among complex matrices.

The gadget values have entries in the exact field, so their closure is cut out by polynomials
over the exact field: a complex polynomial splits along a basis of `ℂ` over the exact field,
and each part vanishes where the whole vanishes at exact points. The exact points of the
complex closure are then the closure over the exact field, and the exact tied Ising family is
Zariski dense in the complex one. With these, Theorem 21.8 over the exact field gives the
statement for complex matrices.
-/

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor)
open SymPlGH SymPlGH.Structure.Frame
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open MvPolynomial
open scoped Classical Matrix

section Descent

variable {σ K L : Type} [Field K] [Field L] (emb : K →+* L)

/-- Evaluation at the image of an exact point commutes with mapping the coefficients. -/
theorem eval_comp_map (x : σ → K) (Q : MvPolynomial σ K) :
    eval (emb ∘ x) (map emb Q) = emb (eval x Q) := by
  rw [eval_map, show eval x Q = eval₂ (RingHom.id K) x Q from rfl, eval₂_comp_left,
    RingHom.comp_id]

/-- A polynomial over `L` that vanishes at the images of the points of `S` vanishes at the
images of the points of the closure of `S` over `K`. -/
theorem eval_comp_eq_zero_of_mem_polynomialClosure (P : MvPolynomial σ L) {S : Set (σ → K)}
    (vanish : ∀ x ∈ S, eval (emb ∘ x) P = 0) {y : σ → K} (hy : y ∈ polynomialClosure S) :
    eval (emb ∘ y) P = 0 := by
  let _ : Algebra K L := emb.toAlgebra
  let b := Module.Basis.ofVectorSpace K L
  let Q : _ → MvPolynomial σ K := fun i => ∑ m ∈ P.support, monomial m (b.coord i (P.coeff m))
  have key : ∀ (x : σ → K) i, b.coord i (eval (emb ∘ x) P) = eval x (Q i) := by
    intro x i
    conv_lhs => rw [P.as_sum]
    simp only [Q, map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    have prod : (m.prod fun n e => (emb ∘ x) n ^ e) = emb (m.prod fun n e => x n ^ e) := by
      simp [Finsupp.prod, map_prod, map_pow]
    rw [prod, mul_comm, show emb (m.prod fun n e => x n ^ e) * P.coeff m =
      (m.prod fun n e => x n ^ e) • P.coeff m from (Algebra.smul_def _ _).symm,
      LinearMap.map_smul, smul_eq_mul, mul_comm]
  have zero : ∀ i, eval y (Q i) = 0 := fun i =>
    (mem_polynomialClosure_iff S y).mp hy (Q i) fun x hx => by rw [← key, vanish x hx, map_zero]
  exact b.forall_coord_eq_zero_iff.mp fun i => by rw [key]; exact zero i

/-- Over an infinite field `K`, a polynomial over `L` that vanishes at the images of all points
over `K` is zero. -/
theorem eq_zero_of_eval_comp_eq_zero [Infinite K] (P : MvPolynomial σ L)
    (vanish : ∀ x : σ → K, eval (emb ∘ x) P = 0) : P = 0 :=
  funext_set (fun _ => Set.range emb) (fun _ => Set.infinite_range_of_injective emb.injective)
    fun x hx => by
      choose u hu using fun i => hx i (Set.mem_univ i)
      have : x = emb ∘ u := _root_.funext fun i => (hu i).symm
      rw [this, vanish, map_zero]

/-- Over an infinite field, a polynomial that vanishes on a cone has all its homogeneous
components vanishing on the cone. -/
theorem homogeneousComponent_vanish_of_cone [Infinite K] (P : MvPolynomial σ K) {S : Set (σ → K)}
    (cone : ∀ x ∈ S, ∀ t : K, t • x ∈ S) (vanish : ∀ x ∈ S, eval x P = 0) (n : ℕ) :
    ∀ x ∈ S, eval x (homogeneousComponent n P) = 0 := by
  intro x hx
  let N := P.totalDegree
  let Q : Polynomial K :=
    ∑ i ∈ Finset.range (N + 1), Polynomial.C (eval x (homogeneousComponent i P)) * Polynomial.X ^ i
  have hQ : Q = 0 := by
    apply Polynomial.funext
    intro t
    have := vanish _ (cone x hx t)
    rw [← sum_homogeneousComponent P, map_sum] at this
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(homogeneousComponent_isHomogeneous i P).eval_smul, mul_comm]
  by_cases hn : n ≤ N
  · have := congrArg (fun q : Polynomial K => q.coeff n) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun h => absurd
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) h), if_pos rfl] at this
    exact this
  · rw [homogeneousComponent_eq_zero n P (by omega), map_zero]

/-- The affine polynomial topology over an infinite field is irreducible. -/
theorem isIrreducible_univ_affinePolynomialTopology [Infinite L] :
    @IsIrreducible (σ → L) (affinePolynomialTopology σ L) Set.univ := by
  let _ := affinePolynomialTopology σ L
  refine ⟨Set.univ_nonempty, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro A B hA hB hAB
  by_contra h
  rw [not_or] at h
  obtain ⟨a, -, ha⟩ := Set.not_subset.mp h.1
  obtain ⟨c, -, hc⟩ := Set.not_subset.mp h.2
  rw [isClosed_affinePolynomialTopology_iff] at hA hB
  rw [← hA, mem_polynomialClosure_iff] at ha
  rw [← hB, mem_polynomialClosure_iff] at hc
  push Not at ha hc
  obtain ⟨p, hp, pa⟩ := ha
  obtain ⟨q, hq, qc⟩ := hc
  have pq : p * q = 0 := MvPolynomial.funext fun x => by
    rcases hAB (Set.mem_univ x) with hx | hx
    · simp [hp x hx]
    · simp [hq x hx]
  rcases mul_eq_zero.mp pq with h0 | h0
  · exact pa (by simp [h0])
  · exact qc (by simp [h0])

end Descent

section Gadgets

variable {e : ℕ}

/-- The values of the gadgets of a palette with values in a subfield lie in that subfield. -/
theorem genPal_val {S : Subfield ℂ} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)}
    (hpal : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n → f l ∈ S)
    {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (hf : NoMirror.GenPal S pal n f) :
    ∀ l : List (Cube e), l.length = n → f l ∈ S := by
  induction hf with
  | atom h => exact hpal h
  | equality =>
    intro l _
    unfold eq3
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  | congr _ h ih =>
    intro l hl
    rw [← h l hl]
    exact ih l hl
  | smul c hc _ ih => exact fun l hl => S.mul_mem hc (ih l hl)
  | juxt _ _ ihf ihg =>
    intro l hl
    exact S.mul_mem (ihf _ (by simp [List.length_take]; omega))
      (ihg _ (by simp [List.length_drop]; omega))
  | contract _ ih =>
    intro l hl
    exact S.sum_mem fun z _ => ih _ (by simp [List.length_take, List.length_drop]; omega)
  | rotate _ ih =>
    intro l hl
    exact ih _ (by simpa using hl)

variable (F : PlanarCounting.Statement.ExactFieldPresentation) (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e))

/-- The complex scalar multiples of the binary gadget values, as complex matrices. -/
def scaledGadgetMatrices : Set (CubeMatrix e ℂ) :=
  {Z | ∃ (s : ℂ) (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e), NoMirror.GenPal (coeffField F) pal 2 f ∧
    ∀ x y, Z x y = s * f [x, y]}

/-- **The closure of the binary gadget values** (Section 21): the complex matrices at which
every complex polynomial in the entries vanishes that vanishes at all scalar multiples of
binary gadget values. -/
def gadgetClosure : Set (CubeMatrix e ℂ) :=
  {Z | matrixCoordinates Z ∈ polynomialClosure (matrixCoordinates '' scaledGadgetMatrices F pal)}

variable {F pal}

theorem gadgetClosure_ones : (frameOnes : CubeMatrix e ℂ) ∈ gadgetClosure F pal :=
  subset_polynomialClosure _ ⟨frameOnes, ⟨1, fun _ => 1, NoMirror.genPal_ones,
    fun _ _ => by simp [frameOnes]⟩, rfl⟩

theorem gadgetClosure_isClosed :
    @IsClosed _ (matrixFrameTopology (Cube e) ℂ) (gadgetClosure F pal) := by
  let : TopologicalSpace (Cube e × Cube e → ℂ) := affinePolynomialTopology _ _
  let : TopologicalSpace (CubeMatrix e ℂ) := matrixFrameTopology _ _
  have hclosed : IsClosed (polynomialClosure (matrixCoordinates '' scaledGadgetMatrices F pal)) :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_idempotent _)
  exact hclosed.preimage continuous_induced_dom

/-- A closed set of complex matrices that contains the scaled gadget values contains their
closure. -/
theorem gadgetClosure_subset_of_isClosed {W : Set (CubeMatrix e ℂ)}
    (closed : @IsClosed _ (matrixFrameTopology (Cube e) ℂ) W)
    (contains : scaledGadgetMatrices F pal ⊆ W) : gadgetClosure F pal ⊆ W := by
  let : TopologicalSpace (Cube e × Cube e → ℂ) := affinePolynomialTopology _ _
  obtain ⟨W', hW', rfl⟩ := isClosed_induced_iff.mp closed
  intro Z hZ
  have sub : matrixCoordinates '' scaledGadgetMatrices F pal ⊆ W' := by
    rintro _ ⟨A, hA, rfl⟩
    exact contains hA
  have := polynomialClosure_mono sub hZ
  rwa [(isClosed_affinePolynomialTopology_iff W').mp hW'] at this

theorem matrixCoordinates_map {K : Type} [Field K] (emb : K →+* ℂ) (A : CubeMatrix e K) :
    matrixCoordinates (A.map emb) = emb ∘ matrixCoordinates A := rfl

/-- The exact closure maps into the complex closure. -/
theorem map_mem_gadgetClosure {A : CubeMatrix e F.K} (hA : A ∈ NoMirror.frameZero F pal) :
    A.map F.complexEmbedding ∈ gadgetClosure F pal := by
  intro P hP
  let r : Cube e × Cube e → List (Cube e) := fun p => [p.1, p.2]
  have := eval_comp_eq_zero_of_mem_polynomialClosure F.complexEmbedding (rename r P)
    (S := NoMirror.tiedFreeReps F pal 2) ?_ hA
  · rw [eval_rename] at this
    have coords : matrixCoordinates (A.map F.complexEmbedding) =
        (F.complexEmbedding ∘ binCoord A) ∘ r := by
      funext p
      simp [r, binCoord, matrixCoordinates]
    rw [coords]
    exact this
  · rintro c ⟨f, hf, hc⟩
    rw [eval_rename]
    apply hP
    refine ⟨Matrix.of fun x y => f [x, y], ⟨1, f, hf, fun x y => by simp⟩, ?_⟩
    funext p
    simp [matrixCoordinates, r, (hc [p.1, p.2]).1 rfl]

variable (hpal : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n →
  ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F)
include hpal

/-- A binary gadget value is the image of an exact member of the exact closure. -/
theorem gadget_eq_map {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (hf : NoMirror.GenPal (coeffField F) pal 2 f) :
    ∃ A ∈ NoMirror.frameZero F pal, ∀ x y, f [x, y] = F.complexEmbedding (A x y) := by
  have val := genPal_val hpal hf
  choose A hA using fun x y : Cube e => RingHom.mem_fieldRange.mp (val [x, y] rfl)
  exact ⟨Matrix.of A, NoMirror.mem_frameZero_of_genPal hf fun x y => (hA x y).symm,
    fun x y => (hA x y).symm⟩

/-- The exact points of the complex closure are the exact closure. -/
theorem mem_frameZero_of_map_mem {A : CubeMatrix e F.K}
    (hA : A.map F.complexEmbedding ∈ gadgetClosure F pal) : A ∈ NoMirror.frameZero F pal := by
  have : CharZero F.K := F.charZero
  have : Infinite F.K := Infinite.of_injective _ Nat.cast_injective
  intro P hP
  let g : List (Cube e) → MvPolynomial (Cube e × Cube e) F.K := fun l =>
    if l.length = 2 then X (l.getD 0 cube0, l.getD 1 cube0) else 0
  have ev : ∀ B : CubeMatrix e F.K,
      eval (matrixCoordinates B) (bind₁ g P) = eval (binCoord B) P := by
    intro B
    have h1 : (fun l => eval (matrixCoordinates B) (g l)) = binCoord B := by
      funext l
      by_cases hl : l.length = 2 <;> simp [g, binCoord, hl, matrixCoordinates]
    rw [← h1]
    exact eval₂Hom_bind₁ _ _ _ _
  let S := matrixCoordinates '' NoMirror.frameZero F pal
  have cone : ∀ x ∈ S, ∀ t : F.K, t • x ∈ S := by
    rintro _ ⟨B, hB, rfl⟩ t
    exact ⟨t • B, NoMirror.frameZero_smul hB t, rfl⟩
  have vanish : ∀ x ∈ S, eval x (bind₁ g P) = 0 := by
    rintro _ ⟨B, hB, rfl⟩
    rw [ev]
    exact hB P hP
  have parts : ∀ n, eval (matrixCoordinates A) (homogeneousComponent n (bind₁ g P)) = 0 := by
    intro n
    apply F.complexEmbedding.injective
    rw [map_zero, ← eval_comp_map, ← matrixCoordinates_map]
    apply hA
    rintro _ ⟨Z, ⟨s, f, hf, hZ⟩, rfl⟩
    obtain ⟨B, hB, hfB⟩ := gadget_eq_map hpal hf
    have hZB : matrixCoordinates Z = s • (F.complexEmbedding ∘ matrixCoordinates B) := by
      funext p
      simp [matrixCoordinates, hZ, hfB]
    rw [hZB, ((homogeneousComponent_isHomogeneous n _).map _).eval_smul, eval_comp_map,
      homogeneousComponent_vanish_of_cone _ cone vanish n _ ⟨B, hB, rfl⟩, map_zero, mul_zero]
  rw [← ev, ← sum_homogeneousComponent (bind₁ g P), map_sum]
  exact Finset.sum_eq_zero fun n _ => parts n

end Gadgets

section Family

variable {e m : ℕ}

theorem binaryFourier_smul {K : Type} [Field K] (s : K) (A : CubeMatrix e K) :
    binaryFourier (s • A) = s • binaryFourier A := by
  simp only [binaryFourier, Matrix.mul_smul, Matrix.smul_mul, smul_comm s]

theorem isTiedProductDiagonal_smul {K : Type} [Field K] (grp : Fin e → Fin m) (s : K)
    {A : CubeMatrix e K} (h : IsTiedProductDiagonal grp A) : IsTiedProductDiagonal grp (s • A) := by
  obtain ⟨c, w, rfl⟩ := h
  refine ⟨s * c, w, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [mul_assoc]
  · simp [Matrix.diagonal_apply_ne _ hxy]

variable {L : Type} [Field L]

/-- The entries of a tied two-weight matrix as polynomials in the scalar and the weights. -/
def tiedPoly (grp : Fin e → Fin m) (p : Cube e × Cube e) : MvPolynomial (Option (Fin m × Bool)) L :=
  X none * ∏ i, X (some (grp i, decide (p.1 i = p.2 i)))

theorem eval_tiedPoly [NeZero (2 : L)] (grp : Fin e → Fin m) (v : Option (Fin m × Bool) → L)
    (p : Cube e × Cube e) :
    eval v (tiedPoly grp p) = tiedTwoWeightMatrix grp (v none) (v ∘ some) p.1 p.2 := by
  simp [tiedPoly, tiedTwoWeightMatrix, tiedBinaryWeight]

theorem tiedTwoWeightMatrix_map {K : Type} [Field K] [NeZero (2 : K)] [NeZero (2 : L)]
    (emb : K →+* L) (grp : Fin e → Fin m) (c : K) (w : Fin m × Bool → K) :
    (tiedTwoWeightMatrix grp c w).map emb = tiedTwoWeightMatrix grp (emb c) (emb ∘ w) := by
  ext x y
  simp [tiedTwoWeightMatrix, tiedBinaryWeight, map_prod]

/-- The tied family is the range of a polynomial map from an affine space. -/
theorem tiedFamily_eq_range [NeZero (2 : L)] (grp : Fin e → Fin m) :
    {Z : CubeMatrix e L | IsTiedProductDiagonal grp (binaryFourier Z)} =
      Set.range fun v : Option (Fin m × Bool) → L => tiedTwoWeightMatrix grp (v none) (v ∘ some) := by
  ext Z
  constructor
  · intro h
    obtain ⟨c, w, rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier grp Z h
    exact ⟨fun o => o.elim c w, rfl⟩
  · rintro ⟨v, rfl⟩
    exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp _ _

/-- Over an infinite field the tied family is irreducible. -/
theorem tiedFamily_isIrreducible [NeZero (2 : L)] [Infinite L] (grp : Fin e → Fin m) :
    @IsIrreducible _ (matrixFrameTopology (Cube e) L)
      {Z : CubeMatrix e L | IsTiedProductDiagonal grp (binaryFourier Z)} := by
  let : TopologicalSpace (Option (Fin m × Bool) → L) := affinePolynomialTopology _ _
  let : TopologicalSpace (Cube e × Cube e → L) := affinePolynomialTopology _ _
  let : TopologicalSpace (Matrix (Cube e) (Cube e) L) := matrixFrameTopology _ _
  rw [tiedFamily_eq_range, ← Set.image_univ]
  refine isIrreducible_univ_affinePolynomialTopology.image _ (Continuous.continuousOn ?_)
  apply continuous_induced_rng.mpr
  convert polynomialTupleMap_continuous (tiedPoly (L := L) grp) using 1
  funext v
  funext p
  simp only [Function.comp_apply, polynomialTupleMap, eval_tiedPoly, matrixCoordinates]

/-- The matrices of trace zero form a closed set. -/
theorem trace_zero_isClosed {ι : Type} [Fintype ι] :
    @IsClosed _ (matrixFrameTopology ι L) {Z : Matrix ι ι L | Z.trace = 0} := by
  let : TopologicalSpace (ι × ι → L) := affinePolynomialTopology _ _
  let : TopologicalSpace (Matrix ι ι L) := matrixFrameTopology _ _
  let p : MvPolynomial (ι × ι) L := ∑ x, X (x, x)
  have closed : IsClosed {a : ι × ι → L | eval a p = 0} :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_zeroLocus p)
  have pulled := closed.preimage
    (continuous_induced_dom : Continuous (matrixCoordinates (X := ι) (F := L)))
  convert pulled using 1
  ext Z
  simp [p, Matrix.trace, matrixCoordinates]

/-- The matrices of trace zero together with the tied family form a closed set. -/
theorem trace_zero_union_tied_isClosed (grp : Fin e → Fin m) :
    @IsClosed _ (matrixFrameTopology (Cube e) L)
      ({Z : CubeMatrix e L | Z.trace = 0} ∪ {Z | IsTiedProductDiagonal grp (binaryFourier Z)}) := by
  let : TopologicalSpace (Matrix (Cube e) (Cube e) L) := matrixFrameTopology _ _
  exact trace_zero_isClosed.union (isClosed_isTiedProductDiagonal_fourier grp)

/-- If a family containing the all-ones matrix lies in the union of two closed sets, the
all-ones matrix is not in the first, and the second is irreducible and lies in the family, then
the second is the component of the family through the all-ones matrix. -/
theorem matrixAllOnesComponent_eq_of_cover {X : Type} (C Z₀ Y : Set (Matrix X X L))
    (ones : frameOnes ∈ C)
    (closedZ₀ : @IsClosed _ (matrixFrameTopology X L) Z₀)
    (closedY : @IsClosed _ (matrixFrameTopology X L) Y)
    (cover : C ⊆ Z₀ ∪ Y) (onesNot : (frameOnes : Matrix X X L) ∉ Z₀) (sub : Y ⊆ C)
    (irr : @IsIrreducible _ (matrixFrameTopology X L) Y) :
    matrixAllOnesComponent C ones = Y := by
  let : TopologicalSpace (Matrix X X L) := matrixFrameTopology X L
  have compSub : matrixAllOnesComponent C ones ⊆ Y := by
    have irrC := matrixAllOnesComponent_isIrreducible C ones
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp irrC.isPreirreducible _ _
      closedZ₀ closedY ((matrixAllOnesComponent_subset C ones).trans cover) with h | h
    · exact absurd (h (frameOnes_mem_matrixAllOnesComponent C ones)) onesNot
    · exact h
  refine Set.Subset.antisymm compSub ?_
  let T0 : Set C := Subtype.val ⁻¹' Y
  let : IrreducibleSpace Y := isIrreducible_iff_irreducibleSpace.mp irr
  let incl : Y → C := fun t => ⟨t.val, sub t.property⟩
  have inclCont : Continuous incl := continuous_induced_rng.mpr continuous_subtypeVal
  have T0range : T0 = Set.range incl := by
    ext z
    exact ⟨fun h => ⟨⟨z.val, h⟩, rfl⟩, by rintro ⟨t, rfl⟩; exact t.property⟩
  have T0irr : IsIrreducible T0 := by
    rw [T0range, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ inclCont.continuousOn
  have subT : irreducibleComponent (⟨frameOnes, ones⟩ : C) ⊆ T0 := by
    intro z hz
    exact compSub ⟨z, hz, rfl⟩
  have eq := eq_irreducibleComponent T0irr.isPreirreducible subT
  intro Z hZ
  have mem : (⟨Z, sub hZ⟩ : C) ∈ T0 := hZ
  rw [eq] at mem
  exact ⟨_, mem, rfl⟩

end Family

/-- **Theorem 21.8** (Ising families on `𝔽₂ᵉ`), for the complex closure. Let `atoms` be a
signature set on `𝔽₂ᵉ` over an exact field whose planar `#CSP` is not `#P`-hard, and let the
closure of its binary gadget values (the complex Zariski closure of their scalar multiples)
contain the Ising product `∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with `0 < κⱼ < 1`; the `κⱼ` are taken in the
presentation field, which is any number field containing the entries of the atoms and the `κⱼ`.
Then there are groups of the bits (a surjection `grp` onto the groups) such that the component
`𝒴` of the closure through the all-ones matrix is the tied Ising family of the groups (complex
matrices `c ⊗ⱼ (α_{grp j} I + β_{grp j} 𝟙)`); every complex member of the closure with nonzero
trace lies in `𝒴`; every member of `𝒴` is symmetric; and the couplings `κⱼ` are equal on each
group. -/
theorem theorem_21_isingFamilies_complex_core (F : PlanarCounting.Statement.ExactFieldPresentation)
    {e d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (exact : ∀ j, ((κ j : ℝ) : ℂ) ∈ coeffField F)
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      gadgetClosure F (atomTensors F cube atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones =
        tiedIsingFamily grp ∧
      (∀ Z ∈ gadgetClosure F (atomTensors F cube atoms), Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones) ∧
      (∀ Z ∈ matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones,
        Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → κ i = κ j) := by
  have : CharZero F.K := F.charZero
  have : Infinite F.K := Infinite.of_injective _ Nat.cast_injective
  let emb := F.complexEmbedding
  let pal := atomTensors F cube atoms
  have hpal : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n →
      ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F := fun hf =>
    atomTensors_val F cube atoms hf
  choose k hk using fun j => RingHom.mem_fieldRange.mp (exact j)
  let T : CubeMatrix e F.K := Matrix.of fun x y => ∏ j, if x j = y j then 1 else k j
  have Tmap : T.map emb = Matrix.of fun x y : Cube e =>
      ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ) := by
    ext x y
    simp only [T, Matrix.map_apply, Matrix.of_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [emb, hk]
  have Tmem : T ∈ NoMirror.frameZero F pal :=
    mem_frameZero_of_map_mem hpal (Tmap ▸ member)
  have read : ∀ x y, F.complexEmbedding (T x y) = (tensor κ x y : ℂ) := by
    intro x y
    have := congrFun (congrFun Tmap x) y
    simp only [Matrix.map_apply, Matrix.of_apply] at this
    change emb (T x y) = _
    rw [this, tensor, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : x j = y j <;> simp [PlanarHom.Boolean.W, h]
  obtain ⟨m, grp, frame, onto, same, absorb, -, ties⟩ :=
    isingFamilies_of_isingProduct F cube atoms notHard T Tmem κ strict read
  let C := gadgetClosure F pal
  let Tied : Set (CubeMatrix e ℂ) := {Z | IsTiedProductDiagonal grp (binaryFourier Z)}
  -- every member of the closure has trace zero or is tied
  have cover : C ⊆ {Z | Z.trace = 0} ∪ Tied := by
    apply gadgetClosure_subset_of_isClosed
      (trace_zero_union_tied_isClosed grp)
    rintro Z ⟨s, f, hf, hZ⟩
    obtain ⟨A, hA, hfA⟩ := gadget_eq_map hpal hf
    have hZA : Z = s • A.map emb := by
      ext x y
      simp [hZ, hfA, emb]
    by_cases tr : A.trace = 0
    · left
      show Z.trace = 0
      rw [hZA, Matrix.trace_smul, ← AddMonoidHom.map_trace, tr, map_zero, smul_zero]
    · right
      have inside := absorb A (same ▸ hA) tr
      have tied := (frame.component A).mp inside
      show IsTiedProductDiagonal grp (binaryFourier Z)
      rw [hZA, binaryFourier_smul]
      apply isTiedProductDiagonal_smul
      rw [binaryFourier_map]
      exact isTiedProductDiagonal_map tied
  -- the tied family lies in the closure
  have tiedSub : Tied ⊆ C := by
    intro Z hZ
    obtain ⟨c, w, rfl⟩ := exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier grp Z hZ
    intro P hP
    let Q := bind₁ (tiedPoly grp) P
    have evQ : ∀ v, eval v Q = eval (matrixCoordinates
        (tiedTwoWeightMatrix grp (v none) (v ∘ some))) P := by
      intro v
      have h1 : (fun p => eval v (tiedPoly grp p)) =
          matrixCoordinates (tiedTwoWeightMatrix grp (v none) (v ∘ some)) := by
        funext p
        exact eval_tiedPoly grp v p
      rw [← h1]
      exact eval₂Hom_bind₁ _ _ _ _
    have Qzero : Q = 0 := by
      apply eq_zero_of_eval_comp_eq_zero emb
      intro u
      rw [evQ]
      have inK : tiedTwoWeightMatrix grp (u none) (u ∘ some) ∈ NoMirror.frameZero F pal := by
        rw [← same]
        apply matrixAllOnesComponent_subset
        exact (frame.component _).mpr
          (isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp _ _)
      have := map_mem_gadgetClosure inK P hP
      rwa [tiedTwoWeightMatrix_map] at this
    have := evQ (fun o => o.elim c w)
    rw [Qzero, map_zero] at this
    exact this.symm
  have onesTrace : (frameOnes : CubeMatrix e ℂ).trace ≠ 0 := by
    simp [Matrix.trace, frameOnes]
  have comp : matrixAllOnesComponent C gadgetClosure_ones = Tied :=
    matrixAllOnesComponent_eq_of_cover C _ Tied gadgetClosure_ones trace_zero_isClosed
      (isClosed_isTiedProductDiagonal_fourier grp) cover onesTrace tiedSub
      (tiedFamily_isIrreducible grp)
  have family : Tied = tiedIsingFamily grp := by
    ext Z
    rw [mem_tiedIsingFamily_iff]
    constructor
    · exact exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier grp Z
    · rintro ⟨c, w, rfl⟩
      exact isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp c w
  refine ⟨m, grp, onto, comp.trans family, fun Z hZ live => ?_, fun Z hZ => ?_, ties⟩
  · rw [comp]
    rcases cover hZ with h | h
    · exact absurd h live
    · exact h
  · rw [comp, family] at hZ
    obtain ⟨c, α, β, hZ⟩ := hZ
    ext x y
    rw [Matrix.transpose_apply, hZ x y, hZ y x]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [eq_comm]

end SymPlGH.Paper.IsingFamilies
