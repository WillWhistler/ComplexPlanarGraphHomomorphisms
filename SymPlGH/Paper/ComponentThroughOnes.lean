module

public import SymPlGH.Hardness.Ordinary.ScalarLines
public import SymPlGH.Hardness.Ordinary.Chart.ClassSingular
public import SymPlGH.Core.AffinePolynomialInfiniteGrid

/-!
# Limits of gadget values through `J` and through `I` (Lemma 31.4 and Corollary 31.5)

The torsion test (Lemma 31.4) makes every gadget value with two terminals and no zero entry
torsion. The matrices with a zero entry or with root-of-unity ratios form a closed set, the union
of the coordinate hyperplanes and of finitely many lines, so every irreducible set of limits of
gadget values that contains the all-ones matrix `J` lies on the line of `J`, and the irreducible
component through `J` of these limits is that line.

The map `A ↦ (A H) ∘ H̄` of the proof of Corollary 31.5 sends an odd gadget value to an even one
and `I` to `J`; with the first statement it puts every irreducible set of limits of odd gadget
values through `I` on the line of `I`, whether its members are invertible or not. The same holds
for even gadget values.

* `subset_line_ones_of_isIrreducible`: limits of gadget values with two terminals (on colours,
  terminals of any degrees) through `J`.
* `allOnesComponent_eq_line`: the component through `J` of these limits is the line of `J`.
* `indexLimits_subset_line_ones`: the same on indices, for the values on twin classes of gadgets
  with two terminals of any degrees; `evenLimits_subset_line_ones`: for even gadget values.
* `oddLimits_subset_line_one`, `evenLimits_subset_line_one`: limits of odd, and of even, gadget
  values on indices through `I`.
* `torsionTest_limits`: the clauses together.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TorsionTest

open SymPlGH SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.Hardness.Ordinary
  PlanarCounting.Statement SymPlGH.GHStatement SymPlGH SymPlGH.TwoSorted
open scoped Matrix

variable {q : ℕ} {P : Presentation q}

/-- The torsion test (Lemma 31.4) at a host that is not `#P`-hard, as `BinaryTorsion`: every
gadget value with two terminals and no zero entry has root-of-unity ratios. -/
theorem binaryTorsion_of_not_hard (L : OrdLift P) (nh : ¬ IsTuringHard P) : BinaryTorsion P :=
  binaryTorsion_of L Structure.Rectangular.scalarInsertion Structure.Rectangular.p96Binary p97
    SymPlGH.Assembly.gridStructure nh

/-- Gadget values with two terminals, and their multiples, have a zero entry or root-of-unity
ratios. -/
theorem actualBinaryMatrices_zeroOrTorsion (L : OrdLift P) (nh : ¬ IsTuringHard P) :
    actualBinaryMatrices P ⊆ {T | ZeroOrTorsion T} := by
  have tors := binaryTorsion_of_not_hard L nh
  rintro _ ⟨t, ht, c, rfl⟩
  by_cases hz : ∃ x, t x = 0
  · obtain ⟨x, hx⟩ := hz
    left
    refine ⟨x 0, x 1, ?_⟩
    have : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    simp [this, hx]
  push Not at hz
  by_cases hc : c = 0
  · subst hc
    by_cases hX : Nonempty (Fin q)
    · obtain ⟨x0⟩ := hX
      exact Or.inl ⟨x0, x0, by simp⟩
    · right
      intro p
      exact absurd ⟨p.1⟩ hX
  right
  have htor := tors t ht hz
  intro p p' h1 h2
  have e : (c • Matrix.of fun x y => t ![x, y]) p.1 p.2 /
      (c • Matrix.of fun x y => t ![x, y]) p'.1 p'.2 = t ![p.1, p.2] / t ![p'.1, p'.2] := by
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  simp only at h1 h2 ⊢
  rw [e]
  exact htor _ _ (hz _) (hz _)

/-- **Limits of gadget values through `J`** (Lemma 31.4 with the proof of Corollary 31.5): if the
problem is not `#P`-hard, every irreducible set of limits of gadget values with two terminals, and
of their multiples, that contains the all-ones matrix `J` lies on the line of `J`. The terminals
may have any degrees. -/
theorem subset_line_ones_of_isIrreducible (L : OrdLift P) (nh : ¬ IsTuringHard P)
    (S : Set (Matrix (Fin q) (Fin q) P.field.K))
    (hirr : @IsIrreducible _ (matrixFrameTopology (Fin q) P.field.K) S) (hJ : frameOnes ∈ S)
    (hS : S ⊆ @closure _ (matrixFrameTopology (Fin q) P.field.K) (actualBinaryMatrices P)) :
    S ⊆ scalarLine frameOnes := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  let : TopologicalSpace (Matrix (Fin q) (Fin q) P.field.K) := matrixFrameTopology _ _
  exact irreducible_zeroOrTorsion_scalar S hirr hJ fun T hT =>
    closure_minimal (actualBinaryMatrices_zeroOrTorsion L nh) isClosed_zeroOrTorsion (hS hT)

section Line

variable {X K : Type} [Fintype X] [Field K]

omit [Fintype X] in
/-- Multiplication by a number is continuous for the polynomial topology on matrices. -/
theorem continuous_const_smul_matrix (c : K) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X K)
      (fun T : Matrix X X K => c • T) := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  apply continuous_induced_rng.mpr
  refine ((polynomialTupleMap_continuous
    (fun p : X × X => MvPolynomial.C c * MvPolynomial.X p)).comp continuous_induced_dom).congr ?_
  intro T
  funext p
  simp [polynomialTupleMap, matrixCoordinates]

omit [Fintype X] in
/-- The closure of a set of matrices closed under multiplication by numbers is closed under it. -/
theorem smul_mem_closure {S : Set (Matrix X X K)} (hS : ∀ c : K, ∀ T ∈ S, c • T ∈ S) (c : K)
    {T : Matrix X X K} (hT : T ∈ @closure _ (matrixFrameTopology X K) S) :
    c • T ∈ @closure _ (matrixFrameTopology X K) S := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  have h := image_closure_subset_closure_image (continuous_const_smul_matrix (X := X) c)
    ⟨T, hT, rfl⟩
  refine closure_mono ?_ h
  rintro _ ⟨U, hU, rfl⟩
  exact hS c U hU

omit [Fintype X] in
/-- The component through `J` of a closed set of matrices that contains the line of `J` and whose
irreducible subsets through `J` lie on that line is the line. -/
theorem allOnesComponent_eq_scalarLine [Infinite K] (F : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (line : ∀ c : K, c • (frameOnes : Matrix X X K) ∈ F)
    (flat : ∀ S : Set (Matrix X X K), @IsIrreducible _ (matrixFrameTopology X K) S →
      frameOnes ∈ S → S ⊆ F → S ⊆ scalarLine frameOnes) :
    matrixAllOnesComponent F ones = scalarLine frameOnes := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let : TopologicalSpace (Unit → K) := affinePolynomialTopology Unit K
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let x : F := ⟨frameOnes, ones⟩
  let g : (Unit → K) → F := fun w => ⟨w () • frameOnes, line (w ())⟩
  have gcont : Continuous g := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    refine (polynomialTupleMap_continuous
      (fun _ : X × X => (MvPolynomial.X () : MvPolynomial Unit K))).congr ?_
    intro w
    funext p
    simp [g, polynomialTupleMap, matrixCoordinates, frameOnes]
  have girr : IsIrreducible (Set.range g) := by
    simpa only [Set.image_univ] using
      (isIrreducible_affinePolynomialTopology (I := Unit) (K := K)).image g gcont.continuousOn
  have hcomp : irreducibleComponent x ⊆ Set.range g := by
    intro y hy
    have hirr : IsIrreducible (Subtype.val '' irreducibleComponent x) :=
      isIrreducible_irreducibleComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hsub := flat _ hirr ⟨x, mem_irreducibleComponent, rfl⟩
      (by rintro _ ⟨z, -, rfl⟩; exact z.property) ⟨y, hy, rfl⟩
    obtain ⟨c, hc⟩ := hsub
    exact ⟨fun _ => c, Subtype.ext hc.symm⟩
  have heq : Set.range g = irreducibleComponent x := eq_irreducibleComponent girr.2 hcomp
  ext T
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← heq] at hy
    obtain ⟨w, rfl⟩ := hy
    exact ⟨w (), rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨g fun _ => c, ?_, rfl⟩
    rw [← heq]
    exact Set.mem_range_self (f := g) (fun _ : Unit => c)

end Line

/-- **The component through `J` is the line of `J`** (Lemma 31.4 with the proof of Corollary
31.5): if the problem is not `#P`-hard, the irreducible component through `J` of the closure of the
gadget values with two terminals and their multiples is the line of `J`. -/
theorem allOnesComponent_eq_line (L : OrdLift P) (nh : ¬ IsTuringHard P)
    (ones : frameOnes ∈ @closure _ (matrixFrameTopology (Fin q) P.field.K)
      (actualBinaryMatrices P)) :
    matrixAllOnesComponent _ ones = scalarLine frameOnes := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  have : CharZero P.field.K := RingHom.charZero P.field.complexEmbedding
  have : Infinite P.field.K := Infinite.of_injective (Nat.cast : ℕ → P.field.K) Nat.cast_injective
  have hsc : ∀ c : P.field.K, ∀ T ∈ actualBinaryMatrices P, c • T ∈ actualBinaryMatrices P := by
    rintro c _ ⟨t, ht, d, rfl⟩
    exact ⟨t, ht, c * d, by rw [smul_smul]⟩
  exact allOnesComponent_eq_scalarLine _ ones (fun c => smul_mem_closure hsc c ones)
    fun S hS hJ hsub => subset_line_ones_of_isIrreducible L nh S hS hJ hsub

variable {L : OrdLift P}

/-- On indices, a multiple of the value on twin classes of a gadget with two terminals, of any
degrees, has a zero entry or root-of-unity ratios. -/
theorem res_zeroOrTorsion (nh : ¬ IsTuringHard P) {T : Matrix (Fin q) (Fin q) P.field.K}
    (hT : Actual P T) (c : P.field.K) : ZeroOrTorsion (c • res P L T) := by
  obtain ⟨f, hf, u, hfu⟩ := actual_marked hT
  by_cases hz : ∃ i j, (c • res P L T) i j = 0
  · exact Or.inl hz
  push Not at hz
  right
  have hc : c ≠ 0 := by
    intro h0
    exact hz ⟨0, L.order_pos⟩ ⟨0, L.order_pos⟩ (by simp [h0])
  have hres : ∀ i j, f ![classRep P L i, classRep P L j] ≠ 0 := by
    intro i j h0
    apply hz i j
    simp only [Matrix.smul_apply, res, smul_eq_mul, hfu, h0, mul_zero]
  have hf0 : ∀ v, f v ≠ 0 := by
    intro v
    have hf' := hf
    obtain ⟨V, E, _, _, G, -, A, hA, hAt⟩ := hf'
    have hA' : A = fun _ => Matrix.of P.interaction.table := funext fun e => hA e
    subst hA'
    have hval : ∀ x y, f ![x, y] =
        boundaryGraphValue G (fun _ => Matrix.of P.interaction.table) (fun _ => 1) ![x, y] := by
      intro x y
      rw [hAt]
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv, hval]
    intro h0
    have h1 := hres (L.rowClass (v 0)) (L.rowClass (v 1))
    rw [hval] at h1
    have hr := twin_ratio P L G (v 0) (classRep P L (L.rowClass (v 0))) (v 1)
      (classRep P L (L.rowClass (v 1))) (classRep_spec P L _).symm (classRep_spec P L _).symm h1
    rw [h0, zero_div] at hr
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hr
    rw [zero_pow hn.ne'] at hp
    exact zero_ne_one hp
  have htor := binaryTorsion_of_not_hard L nh f hf hf0
  intro p p' _ _
  simp only [Matrix.smul_apply, smul_eq_mul, res]
  rw [hfu, hfu, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ u.ne_zero]
  exact htor _ _ (hf0 _) (hf0 _)

/-- **Limits of gadget values on indices through `J`** (Corollary 31.5): if the problem is not
`#P`-hard, every irreducible set of limits of multiples of the values on twin classes of gadgets
with two terminals, of any degrees, that contains `J` lies on the line of `J`. -/
theorem indexLimits_subset_line_ones (nh : ¬ IsTuringHard P)
    (S : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hirr : @IsIrreducible _ (matrixFrameTopology _ _) S) (hJ : frameOnes ∈ S)
    (hS : S ⊆ @closure _ (matrixFrameTopology _ _)
      {Y | ∃ T, Actual P T ∧ ∃ c : P.field.K, Y = c • res P L T}) :
    S ⊆ scalarLine frameOnes := by
  have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
  let : TopologicalSpace (Matrix (Fin L.order) (Fin L.order) P.field.K) := matrixFrameTopology _ _
  refine irreducible_zeroOrTorsion_scalar S hirr hJ fun T hT => ?_
  refine closure_minimal ?_ isClosed_zeroOrTorsion (hS hT)
  rintro _ ⟨U, hU, c, rfl⟩
  exact res_zeroOrTorsion nh hU c

/-- **Limits of even gadget values through `J`**, on indices: if the problem is not `#P`-hard,
every irreducible set of limits of multiples of even gadget values on indices that contains `J`
lies on the line of `J`. -/
theorem evenLimits_subset_line_ones (nh : ¬ IsTuringHard P)
    (S : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hirr : @IsIrreducible _ (matrixFrameTopology _ _) S) (hJ : frameOnes ∈ S)
    (hS : S ⊆ @closure _ (matrixFrameTopology _ _)
      {Y | ∃ E ∈ Lib P L 0 0, ∃ c : P.field.K, Y = c • res P L E}) :
    S ⊆ scalarLine frameOnes := by
  have hZ := evenInFlat_of_torsion (L := L) (binaryTorsion_of_not_hard L nh)
  refine hZ.1.2 S hirr hJ fun T hT => ?_
  let : TopologicalSpace (Matrix (Fin L.order) (Fin L.order) P.field.K) := matrixFrameTopology _ _
  refine closure_minimal ?_ hZ.1.1 (hS hT)
  rintro _ ⟨E, hE, c, rfl⟩
  exact hZ.2 E hE c

/-- **Limits of odd gadget values through `I`** (Corollary 31.5, at every point): if the problem
is not `#P`-hard, every irreducible set of limits of multiples of odd gadget values on indices
that contains `I` lies on the line of `I`; its members need not be invertible. -/
theorem oddLimits_subset_line_one (nh : ¬ IsTuringHard P)
    (T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hT : @IsIrreducible _ (matrixFrameTopology _ _) T) (one : 1 ∈ T)
    (hsub : T ⊆ @closure _ (matrixFrameTopology _ _) (oddMonoid P L : Set _)) :
    T ⊆ scalarLine 1 :=
  oddClosure_family_scalar (evenInFlat_of_torsion (L := L) (binaryTorsion_of_not_hard L nh)) T hT
    one hsub

/-- **Limits of even gadget values through `I`** (Corollary 31.5, at every point): if the problem
is not `#P`-hard and the Hadamard part has unit diagonal, every irreducible set of limits of
multiples of even gadget values on indices that contains `I` lies on the line of `I`. -/
theorem evenLimits_subset_line_one (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K))
    (hT : @IsIrreducible _ (matrixFrameTopology _ _) T) (one : 1 ∈ T)
    (hsub : T ⊆ @closure _ (matrixFrameTopology _ _) (evenMonoid P L : Set _)) :
    T ⊆ scalarLine 1 :=
  evenClosure_family_scalar hdiag (evenInFlat_of_torsion (L := L) (binaryTorsion_of_not_hard L nh))
    T hT one hsub

/-- **Lemma 31.4 and Corollary 31.5 on limits.** If the problem is not `#P`-hard (and the
Hadamard part has unit diagonal):

* every irreducible set of limits of gadget values with two terminals that contains `J` lies on
  the line of `J`, and the irreducible component through `J` of these limits is that line;
* every irreducible set of limits of values on twin classes (on indices) of gadgets with two
  terminals, of any degrees, that contains `J` lies on the line of `J`, and in particular every
  such set of limits of even gadget values;
* every irreducible set of limits of odd gadget values that contains `I` lies on the line of `I`
  (`scalarLine 1`, the multiples of the identity matrix),
  also at its singular points, and so does every such set of limits of even gadget values. -/
theorem torsionTest_limits (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) :
    (∀ S : Set (Matrix (Fin q) (Fin q) P.field.K),
      @IsIrreducible _ (matrixFrameTopology _ _) S → frameOnes ∈ S →
      S ⊆ @closure _ (matrixFrameTopology _ _) (actualBinaryMatrices P) →
      S ⊆ scalarLine frameOnes) ∧
    (∀ ones : frameOnes ∈ @closure _ (matrixFrameTopology (Fin q) P.field.K)
      (actualBinaryMatrices P), matrixAllOnesComponent _ ones = scalarLine frameOnes) ∧
    (∀ S : Set (Matrix (Fin L.order) (Fin L.order) P.field.K),
      @IsIrreducible _ (matrixFrameTopology _ _) S → frameOnes ∈ S →
      S ⊆ @closure _ (matrixFrameTopology _ _)
        {Y | ∃ T, Actual P T ∧ ∃ c : P.field.K, Y = c • res P L T} →
      S ⊆ scalarLine frameOnes) ∧
    (∀ S : Set (Matrix (Fin L.order) (Fin L.order) P.field.K),
      @IsIrreducible _ (matrixFrameTopology _ _) S → frameOnes ∈ S →
      S ⊆ @closure _ (matrixFrameTopology _ _)
        {Y | ∃ E ∈ Lib P L 0 0, ∃ c : P.field.K, Y = c • res P L E} →
      S ⊆ scalarLine frameOnes) ∧
    (∀ T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K),
      @IsIrreducible _ (matrixFrameTopology _ _) T → 1 ∈ T →
      T ⊆ @closure _ (matrixFrameTopology _ _) (oddMonoid P L : Set _) → T ⊆ scalarLine 1) ∧
    (∀ T : Set (Matrix (Fin L.order) (Fin L.order) P.field.K),
      @IsIrreducible _ (matrixFrameTopology _ _) T → 1 ∈ T →
      T ⊆ @closure _ (matrixFrameTopology _ _) (evenMonoid P L : Set _) → T ⊆ scalarLine 1) :=
  ⟨subset_line_ones_of_isIrreducible L nh, allOnesComponent_eq_line L nh,
    indexLimits_subset_line_ones nh, evenLimits_subset_line_ones nh, oddLimits_subset_line_one nh,
    evenLimits_subset_line_one hdiag nh⟩

end SymPlGH.Paper.TorsionTest
