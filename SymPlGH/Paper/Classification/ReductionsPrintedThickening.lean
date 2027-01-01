module

public import SymPlGH.Paper.Classification.ReductionsPrintedQueries
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.SymmetricToSortedDouble
public import SymPlGH.Paper.BipartiteTransfer

/-!
# Lemmas 18.2 and 18.7 as reductions

* **Lemma 18.2**, last assertion (`thickening_reduces`): if `M'` is a symmetric
  matrix obtained from `M` multiplicatively, then `PlGH(M')` reduces to
  `PlGH(M)`; in particular `PlGH(M')` is in FP if `PlGH(M)` is, and `PlGH(M)`
  is `#P`-hard if `PlGH(M')` is. The two matrices are presented over one
  number field. The bipartite form after the proof
  (`thickening_reduces_bipartite`): if `B'` is obtained from `B`
  multiplicatively, then the bipartite problem of `B'` reduces to that of `B`.
* **Lemma 18.7** (`twoSided_reduces`): the bipartite problem of the matrix of a
  nonbipartite block reduces to the problem of the block, with one question on
  the same graph; in particular, if the bipartite problem is `#P`-hard, so is
  the problem of the block. The reduction holds for every symmetric matrix.

The bipartite problem of `B` takes a plane bipartite multigraph with its two
sides named (`SymPlGH.TwoSorted.PlaneInput`, written by
`SymPlGH.TwoSorted.encodePlaneInput`) and returns
`SymPlGH.TwoSorted.bareValue`, the sum over the colourings of the left
vertices by rows and of the right vertices by columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Structure.Tools
open PlanarHom.Complexity (numberFieldEncoding)

/-! ### Obtained multiplicatively, read in a number field -/

/-- Being obtained multiplicatively is read equally on the entries in a number
field and on their images under a field embedding. -/
theorem isZeroPreservingSpecialization_map_iff {I K L : Type} [Fintype I] [Field K] [Field L]
    (φ : K →+* L) (A B : I → K) :
    IsZeroPreservingSpecialization (fun i => φ (A i)) (fun i => φ (B i)) ↔
      IsZeroPreservingSpecialization A B := by
  have read (C : I → K) (m : I → ℕ) : ∏ i, φ (C i) ^ m i = φ (∏ i, C i ^ m i) := by
    simp [map_prod, map_pow]
  constructor
  · rintro ⟨hz, hm⟩
    refine ⟨fun i h => ?_, fun m n hne heq => φ.injective ?_⟩
    · have := hz i (by simp [h])
      exact (map_eq_zero φ).mp this
    · rw [← read, ← read]
      refine hm m n ?_ ?_
      · rw [read]
        exact (map_ne_zero φ).mpr hne
      · rw [read, read, heq]
  · rintro ⟨hz, hm⟩
    refine ⟨fun i h => ?_, fun m n hne heq => ?_⟩
    · have : A i = 0 := (map_eq_zero φ).mp h
      simp [hz i this]
    · rw [read, read] at heq ⊢
      rw [read] at hne
      exact congrArg φ (hm m n ((map_ne_zero φ).mp hne) (φ.injective heq))

/-! ### The edge itself -/

/-- **Lemma 18.2, last assertion.** If `M'` is a symmetric matrix obtained from
`M` multiplicatively, then `PlGH(M')` reduces to `PlGH(M)`; in particular
`PlGH(M')` is in FP if `PlGH(M)` is, and `PlGH(M)` is `#P`-hard if `PlGH(M')`
is. Here `P` presents `M`, and `M'` is presented over the same number field by
the interaction `N`; "obtained multiplicatively" is read on the matrices over
the algebraic numbers. -/
theorem thickening_reduces {q : ℕ} (P : Presentation q) (N : SymmetricInteraction P.field.K q)
    (special : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P.denotation.table p.1 p.2)
      (fun p : Fin q × Fin q =>
        ({ P with interaction := N } : Presentation q).denotation.table p.1 p.2)) :
    Reduces { P with interaction := N } P ∧
      (HasPolynomialTimeAlgorithm P → HasPolynomialTimeAlgorithm { P with interaction := N }) ∧
      (IsTuringHard { P with interaction := N } → IsTuringHard P) := by
  have special' : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P.interaction.table p.1 p.2)
      (fun p : Fin q × Fin q => N.table p.1 p.2) :=
    (isZeroPreservingSpecialization_map_iff P.field.intoQbar _ _).mp special
  have hzero : ∀ i j, P.interaction.table i j = 0 → N.table i j = 0 :=
    fun i j h => special'.1 (i, j) h
  refine ⟨reduces_of_publicFiniteQuery (publicBinaryInterpolationFiniteQuery P N hzero
      (hasProductMaps_of_specialization _ _ special')), ?_⟩
  exact specialization_transfers P N special'

/-! ### Bipartite problems -/

/-- The symmetric matrix of a rectangular block, written through its four
corners: the two corners within one side contribute a factor that does not
depend on the block. -/
theorem prod_symmetricBlock_pow {K : Type} [Field K] {l r : ℕ} (B : Fin l → Fin r → K)
    (m : Fin (l + r) × Fin (l + r) → ℕ) :
    ∏ p, SymPlGH.TwoSorted.symmetricBlock B p.1 p.2 ^ m p =
      ((∏ a : Fin l, ∏ a' : Fin l, (0 : K) ^ m (Fin.castAdd r a, Fin.castAdd r a')) *
        ∏ b : Fin r, ∏ b' : Fin r, (0 : K) ^ m (Fin.natAdd l b, Fin.natAdd l b')) *
      ∏ p : Fin l × Fin r, B p.1 p.2 ^
        (m (Fin.castAdd r p.1, Fin.natAdd l p.2) + m (Fin.natAdd l p.2, Fin.castAdd r p.1)) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, SymPlGH.TwoSorted.symmetricBlock_left_left,
    SymPlGH.TwoSorted.symmetricBlock_left_right, SymPlGH.TwoSorted.symmetricBlock_right_left,
    SymPlGH.TwoSorted.symmetricBlock_right_right, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (b : Fin r) (a : Fin l) => B a b ^ m (Fin.natAdd l b, Fin.castAdd r a))]
  ring

private theorem cornerFactor_eq_one {K : Type} [Field K] {α : Type} (s : Finset α) (k : α → ℕ)
    (h : ∏ x ∈ s, (0 : K) ^ k x ≠ 0) : ∏ x ∈ s, (0 : K) ^ k x = 1 := by
  refine Finset.prod_eq_one fun x hxs => ?_
  have hx : (0 : K) ^ k x ≠ 0 := Finset.prod_ne_zero_iff.mp h x hxs
  have : k x = 0 := by
    by_contra hk
    exact hx (zero_pow hk)
  rw [this, pow_zero]

/-- A block obtained multiplicatively gives a symmetric matrix obtained
multiplicatively. -/
theorem symmetricBlock_specialization {K : Type} [Field K] {l r : ℕ} (B B' : Fin l → Fin r → K)
    (special : IsZeroPreservingSpecialization (fun p : Fin l × Fin r => B p.1 p.2)
      (fun p : Fin l × Fin r => B' p.1 p.2)) :
    IsZeroPreservingSpecialization
      (fun p : Fin (l + r) × Fin (l + r) => SymPlGH.TwoSorted.symmetricBlock B p.1 p.2)
      (fun p : Fin (l + r) × Fin (l + r) => SymPlGH.TwoSorted.symmetricBlock B' p.1 p.2) := by
  refine ⟨fun p hp => ?_, fun m n hne heq => ?_⟩
  · obtain ⟨i, j⟩ := p
    dsimp only at hp ⊢
    unfold SymPlGH.TwoSorted.symmetricBlock at hp ⊢
    generalize finSumFinEquiv.symm i = x at hp ⊢
    generalize finSumFinEquiv.symm j = y at hp ⊢
    rcases x with a | b <;> rcases y with a' | b'
    · rfl
    · exact special.1 (a, b') hp
    · exact special.1 (a', b) hp
    · rfl
  · dsimp only at hne heq ⊢
    rw [prod_symmetricBlock_pow B m] at hne heq
    rw [prod_symmetricBlock_pow B n] at heq
    rw [prod_symmetricBlock_pow B' m, prod_symmetricBlock_pow B' n]
    set Zm := (∏ a : Fin l, ∏ a' : Fin l, (0 : K) ^ m (Fin.castAdd r a, Fin.castAdd r a')) *
        ∏ b : Fin r, ∏ b' : Fin r, (0 : K) ^ m (Fin.natAdd l b, Fin.natAdd l b')
    set Zn := (∏ a : Fin l, ∏ a' : Fin l, (0 : K) ^ n (Fin.castAdd r a, Fin.castAdd r a')) *
        ∏ b : Fin r, ∏ b' : Fin r, (0 : K) ^ n (Fin.natAdd l b, Fin.natAdd l b')
    have one {k : Fin (l + r) × Fin (l + r) → ℕ}
        (h : ((∏ a : Fin l, ∏ a' : Fin l, (0 : K) ^ k (Fin.castAdd r a, Fin.castAdd r a')) *
          ∏ b : Fin r, ∏ b' : Fin r, (0 : K) ^ k (Fin.natAdd l b, Fin.natAdd l b')) ≠ 0) :
        ((∏ a : Fin l, ∏ a' : Fin l, (0 : K) ^ k (Fin.castAdd r a, Fin.castAdd r a')) *
          ∏ b : Fin r, ∏ b' : Fin r, (0 : K) ^ k (Fin.natAdd l b, Fin.natAdd l b')) = 1 := by
      have h1 := left_ne_zero_of_mul h
      have h2 := right_ne_zero_of_mul h
      rw [← Finset.prod_product' (f := fun a a' => (0 : K) ^ k (Fin.castAdd r a, Fin.castAdd r a'))]
        at h1 ⊢
      rw [← Finset.prod_product' (f := fun b b' => (0 : K) ^ k (Fin.natAdd l b, Fin.natAdd l b'))]
        at h2 ⊢
      rw [cornerFactor_eq_one _ _ h1, cornerFactor_eq_one _ _ h2, one_mul]
    have hZm : Zm = 1 := one (left_ne_zero_of_mul hne)
    have hXm := right_ne_zero_of_mul hne
    rw [hZm, one_mul] at heq hne ⊢
    have hZn : Zn = 1 := one (left_ne_zero_of_mul (heq ▸ hne))
    rw [hZn, one_mul] at heq ⊢
    exact special.2 _ _ hXm heq

/-- **Lemma 18.2, the bipartite form.** If `B'` is obtained from `B`
multiplicatively, then the bipartite problem of `B'` reduces to that of `B`.
The two blocks are presented over one number field; "obtained
multiplicatively" is read on the blocks over the algebraic numbers. -/
theorem thickening_reduces_bipartite {l r : ℕ} (F : ExactFieldPresentation)
    (B B' : Fin l → Fin r → F.K)
    (special : IsZeroPreservingSpecialization (fun p : Fin l × Fin r => F.intoQbar (B p.1 p.2))
      (fun p : Fin l × Fin r => F.intoQbar (B' p.1 p.2))) :
    Nonempty (OracleReduction SymPlGH.TwoSorted.encodePlaneInput (encodeValue F)
      SymPlGH.TwoSorted.encodePlaneInput (encodeValue F)
      (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F B))
      (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F B'))) := by
  let S := SymPlGH.TwoSorted.unmarkedPresentation F B
  let S' := SymPlGH.TwoSorted.unmarkedPresentation F B'
  have special' := symmetricBlock_specialization B B'
    ((isZeroPreservingSpecialization_map_iff F.intoQbar
      (fun p : Fin l × Fin r => B p.1 p.2) (fun p => B' p.1 p.2)).mp special)
  have hzero : ∀ i j, S.symmetricBlockPresentation.interaction.table i j = 0 →
      S'.symmetricBlockPresentation.interaction.table i j = 0 :=
    fun i j h => special'.1 (i, j) h
  let thick : PublicFiniteQuery S'.symmetricBlockPresentation S.symmetricBlockPresentation :=
    publicBinaryInterpolationFiniteQuery S.symmetricBlockPresentation
      S'.symmetricBlockPresentation.interaction hzero
      (hasProductMaps_of_specialization _ _ special')
  let R := (SymPlGH.TwoSorted.publicBlockToBareFieldFiniteQuery S).comp
    (thick.comp (SymPlGH.TwoSorted.bareToPublicBlockFieldFiniteQuery S'))
  exact ⟨wordQueryOracleReduction SymPlGH.TwoSorted.encodePlaneInput
    SymPlGH.TwoSorted.encodePlaneInput_injective
    SymPlGH.TwoSorted.wrapped_encodeTwoSortedPlaneInput
    SymPlGH.TwoSorted.encodePlaneInput SymPlGH.TwoSorted.encodePlaneInput_injective R
    (SymPlGH.TwoSorted.bareValue_polynomialOutputSize S)⟩

/-! ### Lemma 18.7 -/

/-- **Lemma 18.7.** The bipartite problem of the matrix of a nonbipartite block
reduces to the problem of the block, with one question on the same graph read
without its sides; in particular, if the bipartite problem is `#P`-hard, so is
the problem of the block. The bipartite problem of the matrix `A` of `P` is
that of `A` as a rectangular block (`SymPlGH.GHStatement.sortedDouble`); the
reduction holds for every symmetric matrix. The hardness of the bipartite
problem is read on the problem of its bipartite double, as in Theorem 2.3. -/
theorem twoSided_reduces {q : ℕ} (P : Presentation q) :
    (∃ R : OracleReduction SymPlGH.TwoSorted.encodePlaneInput (encodeValue P.field)
        encodePlaneGraphInput (encodeValue P.field) (value P)
        (SymPlGH.TwoSorted.bareValue (sortedDouble P)),
      R.roundPolynomial = 1 ∧ ∀ input answers,
        R.next (input, answers) = some [input.toOrdinaryInput]) ∧
      Reduces (sortedDouble P).symmetricBlockPresentation P ∧
      (IsTuringHard (sortedDouble P).symmetricBlockPresentation → IsTuringHard P) := by
  refine ⟨⟨wordQueryOracleReduction SymPlGH.TwoSorted.encodePlaneInput
    SymPlGH.TwoSorted.encodePlaneInput_injective
    SymPlGH.TwoSorted.wrapped_encodeTwoSortedPlaneInput
    encodePlaneGraphInput encodePlaneGraphInput_injective (sortedDoubleToOriginalFiniteQuery P)
    (ghFieldValue_polynomialOutputSize P), rfl, fun _ _ => rfl⟩, ?_,
    isTuringHard_of_sortedDouble P⟩
  exact reduces_of_publicFiniteQuery ((sortedDoubleToOriginalFiniteQuery P).comp
    (SymPlGH.TwoSorted.publicBlockToBareFieldFiniteQuery (sortedDouble P)))

end SymPlGH.Classification
