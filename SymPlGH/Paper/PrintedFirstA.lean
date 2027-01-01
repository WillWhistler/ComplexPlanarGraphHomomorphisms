module

public import SymPlGH.Paper.SmallGadgets.Theorem
public import SymPlGH.Paper.Section2TwoTerminalsAnySides
public import SymPlGH.Paper.Blocks
public import SymPlGH.Paper.BlocksHardClosed
public import SymPlGH.Paper.Classification.ReductionsPrintedBlocks
public import SymPlGH.Paper.BipartiteTransfer
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import PlanarHom.MainDichotomiesClosed
public import PlanarHom.NonbasicSupportHardness
public import PlanarHom.PositivePottsFoundationClosed
public import SymPlGH.Paper.WeightedEqualDiagonal
public import SymPlGH.Paper.ZeroOneTractable
public import SymPlGH.Paper.NormalForm.TypesForm
public import SymPlGH.Paper.NormalForm.Multiplicities
public import SymPlGH.Paper.HadamardPartsNormalForms
public import SymPlGH.Paper.FiniteType.ZeroFree
public import SymPlGH.Paper.FiniteType.ZeroFreeDecide
public import SymPlGH.Paper.PrintedForms.TwinSumPrinted
public import SymPlGH.Paper.Section3BipartiteGeneralForm
public import SymPlGH.Paper.Classification.BridgesParts
public import SymPlGH.Paper.PrintedForms.PartFactorPrinted
public import SymPlGH.Paper.Section4ValueEveryPart
public import SymPlGH.Paper.NormalForm.ValueBipartite
public import SymPlGH.Paper.Gadgets
public import SymPlGH.Paper.GadgetsBundles
public import SymPlGH.Paper.GadgetsBipartite
public import SymPlGH.Paper.GadgetsConjugate
public import SymPlGH.Paper.GadgetsUnitDiagonal
public import SymPlGH.Paper.Section6LoopsAtTerminals
public import SymPlGH.Paper.Section6NeutralTerminals
public import SymPlGH.Paper.PrintedForms.NeutralPrinted
public import SymPlGH.Paper.OpeningPeriod
public import SymPlGH.Paper.Statement.Gadget
public import SymPlGH.Paper.OpeningGram
public import SymPlGH.FiniteType.OrdinaryEncoding
public import SymPlGH.FiniteType.SortedEncoding
public import SymPlGH.Paper.LegsEncoding
public import SymPlGH.Paper.LegsEncodingSided
public import SymPlGH.Paper.GadgetsGluing
public import SymPlGH.Paper.GadgetsBipartiteGluing
public import SymPlGH.FiniteType.Overlap
public import SymPlGH.Paper.PrintedForms.TwinClassFiniteType
public import SymPlGH.FiniteType.ReturnOrdinary
public import SymPlGH.FiniteType.ReturnSorted
public import SymPlGH.Paper.LineCountEveryChoice
public import SymPlGH.Paper.TypesInterpolation
public import SymPlGH.Paper.Types

/-!
# Printed statements of Sections 2 to 7, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_2_1_printed`: Lemma 2.1 (parallel copies).
* `theorem_2_2_printed`: Theorem 2.2 (blocks).
* `theorem_2_3_printed`: Theorem 2.3 (the two sides of a bipartite block).
* `theorem_2_4_printed`: Theorem 2.4 (the nonnegative dichotomies (N1), (N2), (N3)).
* `lemma_3_2_printed`: Lemma 3.2 (Hadamard parts).
* `theorem_3_3_printed`: Theorem 3.3 (zero-free matrices).
* `lemma_4_2_printed`: Lemma 4.2 (the sum over a twin class).
* `lemma_4_4_printed`: Lemma 4.4 (Hadamard parts exist).
* `lemma_4_4_printed_classification`: Lemma 4.4, for the normal forms of the statement.
* `lemma_4_5_printed`: Lemma 4.5 (the value by a Hadamard part).
* `lemma_4_7_printed`: Lemma 4.7 (the bipartite value).
* `lemma_6_1_printed`: Lemma 6.1 (the twins summed).
* `lemma_6_2_printed`: Lemma 6.2 (bundles).
* `lemma_6_3_printed`: Lemma 6.3 (the equality path).
* `lemma_6_5_printed`: Lemma 6.5 (neutral vertices).
* `lemma_6_6_printed`: Lemma 6.6 (the conjugate).
* `lemma_6_7_printed`: Lemma 6.7 (a unit diagonal).
* `theorem_7_1_printed`: Theorem 7.1 (two terminals).
* `lemma_7_3_printed`: Lemma 7.3 (proportional or orthogonal).
* `lemma_7_3_printed'`: Lemma 7.3, the first clause for any family of vectors.
* `lemma_7_5_printed`: Lemma 7.5 (the reset).
* `lemma_7_6_printed`: Lemma 7.6 (legs).
* `lemma_7_7_printed`: Lemma 7.7 (gluing).
* `lemma_7_10_printed`: Lemma 7.10 (few lines).
* `lemma_7_11_printed`: Lemma 7.11 (two operations).
* `corollary_7_12_printed`: Corollary 7.12 (the count of lines).
* `theorem_7_13_printed`: Theorem 7.13 (equal values).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstA

/-! ### Lemma 2.1 -/

section ParallelCopies

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 2.1 (parallel copies)**, as printed. If a symmetric matrix `M` has finite type, then
every gadget of `M` with one terminal and every gadget with two terminals has a torsion value; if a
bipartite block has finite type, then every gadget with sides with one or with two terminals, on
any sides, has a torsion value. -/
theorem lemma_2_1_printed :
    (∀ {X : Type} [Fintype X] (M : X → X → Qbar), SymPlGH.Classification.FiniteType M →
      ∀ {n : ℕ}, n = 1 ∨ n = 2 → ∀ f : (Fin n → X) → Qbar,
        SymPlGH.Classification.IsGadgetValue M n f → SymPlGH.Classification.IsTorsion f) ∧
    (∀ {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R] {B : Matrix L R K},
      FiniteTypeBlock B →
        (∀ sides : Fin 1 → Fin 2, ∀ f ∈ blockGadgetValues B sides, SymPlGH.HasTorsionRatios f) ∧
          ∀ sides : Fin 2 → Fin 2, ∀ f ∈ blockGadgetValues B sides, SymPlGH.HasTorsionRatios f) :=
  ⟨fun M h => SymPlGH.Classification.isTorsion_of_finiteType M h,
    fun hB => FiniteTypeBlock.parallelCopies_torsion hB⟩

end ParallelCopies

/-! ### Theorem 2.2 -/

section Blocks

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper

/-- **Theorem 2.2 (blocks)**, as printed. (i) If some block of `M` is of none of the three kinds,
then `PlGH(M)` is `#P`-hard. (ii) The problem of every block of `M` reduces to `PlGH(M)`; the value
of a planar graph for `M` is computed in polynomial time with oracles for the problems of the
blocks of `M`; `PlGH(M)` is in FP if and only if the problem of every block is; and it is
`#P`-hard if the problem of some block is. -/
theorem theorem_2_2_printed :
    -- (i)
    (∀ {q : ℕ} (P : Presentation q) (x : Fin q),
      ¬ BlockHasForm P.denotation.table (supportBlock P.denotation.table x) → IsTuringHard P) ∧
    -- (ii)
    (∀ {q : ℕ} (P : Presentation q),
      (∀ x : Fin q, SymPlGH.Classification.Reduces (blockPresentation P x) P) ∧
      Nonempty (SymPlGH.Classification.OracleReduction encodePlaneGraphInput
        (encodeValue P.field) SymPlGH.Classification.blockQueryWord (encodeValue P.field)
        (SymPlGH.Classification.blockOracle P) (value P)) ∧
      (HasPolynomialTimeAlgorithm P ↔ ∀ x : Fin q,
        HasPolynomialTimeAlgorithm (blockPresentation P x)) ∧
      ((∃ x : Fin q, IsTuringHard (blockPresentation P x)) → IsTuringHard P)) :=
  ⟨fun P x h => isTuringHard_of_not_hasForm P x h,
    fun P => ⟨SymPlGH.Classification.block_reduces P, SymPlGH.Classification.reduces_blocks P,
      hasPolynomialTimeAlgorithm_iff_blocks P, (fp_of_blocks_and_hard_of_block P).2⟩⟩

end Blocks

/-! ### Theorem 2.3 -/

section TwoSides

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Complexity
open SymPlGH.Reduction.Exact SymPlGH.TwoSorted.TwoSortedBareHardness

/-- **Theorem 2.3 (the two sides)**, as printed. For the matrix `B` of a
bipartite block, `bip(B)` is the symmetric presentation of the block, and the problem `PlGH(bip(B))`
and the bipartite problem of `B` reduce to each other (exact finite-query reductions in both
directions, under the fixed field encoding); in particular
`PlGH(bip(B))` is in FP if and only if the bipartite problem of `B` is, and it is `#P`-hard if
and only if the bipartite problem of `B` is. -/
theorem theorem_2_3_printed {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) :
    SymPlGH.Paper.bipartiteDouble F B = (unmarkedPresentation F B).symmetricBlockPresentation ∧
    Nonempty (StructuredFiniteQuery SymPlGH.TwoSorted.publicInputBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (FieldBits (unmarkedPresentation F B)) (FieldBits (unmarkedPresentation F B))
      (bareValue (unmarkedPresentation F B))
      (value (unmarkedPresentation F B).symmetricBlockPresentation)) ∧
    Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      SymPlGH.TwoSorted.publicInputBits
      (FieldBits (unmarkedPresentation F B)) (FieldBits (unmarkedPresentation F B))
      (value (unmarkedPresentation F B).symmetricBlockPresentation)
      (bareValue (unmarkedPresentation F B))) ∧
    (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) ↔
        HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B)) ∧
    (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) ↔
        IsBareStructuredHard (unmarkedPresentation F B)) := by
  exact ⟨SymPlGH.Paper.bipartiteDouble_eq_symmetricBlockPresentation F B,
    ⟨bareToPublicBlockFieldFiniteQuery (unmarkedPresentation F B)⟩,
    ⟨publicBlockToBareFieldFiniteQuery (unmarkedPresentation F B)⟩,
    SymPlGH.Paper.bipartiteDouble_transfer F B⟩

end TwoSides

/-! ### Theorem 2.4 -/

section Nonnegative

open PlanarHom PlanarHom.AlgebraicProductInterpolation PlanarHom.MainDichotomyScope
open PlanarHom.Complexity PlanarHom.ZeroOneBasicStructure PlanarHom.RootedRestriction
open SymPlGH.GHStatement

/-- **Theorem 2.4 (N1, N2, N3: the planar nonnegative dichotomy)**, as printed. (N1) For a symmetric matrix `Y`
with nonnegative entries, `PlGH(Y)` is in FP if every block has one of the printed forms, and
`#P`-hard otherwise. (N2) For a symmetric nonnegative matrix with positive equal diagonal and
nonnegative weights, if `PlGH(Y, w)` is not `#P`-hard, then each block of the merged matrix is a
positive multiple of a tensor product of Ising matrices `I(ρ)` with `ρ > 0`, `ρ ≠ 1`, and the
merged weight is constant on it. (N3) For a symmetric matrix of zeros and ones, `PlGH(Y)` is in
FP if every block is an isolated colour, a matrix of ones, or `bip(J)` for a matrix of ones `J`,
and `#P`-hard otherwise. -/
theorem theorem_2_4_printed :
    -- (N1)
    Theorem11Statement ∧
    -- (N2)
    (∀ {q : ℕ} (L : RealLanguage q 1 0) (hs : ∀ i j : Fin q, L.matrices 0 i j = L.matrices 0 j i),
      (∀ i j : Fin q, 0 ≤ L.matrices 0 i j) → ∀ {c : ℝ}, 0 < c →
        (∀ i : Fin q, L.matrices 0 i i = c) → (∀ i : Fin q, 0 ≤ L.weights i) →
          ¬ PromisedSharpPHard L.problem →
            ∀ K : (colorSupport (mergedMatrix L hs) (mergedMatrix_symm L hs)).ConnectedComponent,
              ∃ (d : ℕ) (ρ : Fin d → ℝ) (e : K.supp ≃ PlanarHom.Boolean.Cube d) (m : ℝ),
                (∀ s, 0 < ρ s ∧ ρ s ≠ 1) ∧ 0 < m ∧
                (∀ x y : K.supp, mergedMatrix L hs x y = c * PlanarHom.Boolean.tensor ρ (e x) (e y)) ∧
                ∀ x : K.supp, mergedWeight L x = m) ∧
    -- (N3)
    (∀ {q : ℕ} (L : RealLanguage q 1 0), (∀ i, L.weights i = 1) →
      ∀ (hs : ∀ i j : Fin q, L.matrices 0 i j = L.matrices 0 j i),
        (∀ i j : Fin q, L.matrices 0 i j = 0 ∨ L.matrices 0 i j = 1) →
          ((∀ c : (colorSupport (L.matrices 0) hs).ConnectedComponent,
              BasicZeroOneComponent (fun i j : c.supp => L.matrices 0 i.val j.val)) →
            L.problem.InFP) ∧
          ((¬ ∀ c : (colorSupport (L.matrices 0) hs).ConnectedComponent,
              BasicZeroOneComponent (fun i j : c.supp => L.matrices 0 i.val j.val)) →
            PromisedSharpPHard L.problem)) := by
  refine ⟨theorem11, fun L hs hnn =>
    theorem13_equalDiagonal_nonnegativeWeights L hs hnn, ?_⟩
  intro q L hunit hs h01
  refine ⟨zeroOne_basicBlocks_inFP L hunit hs h01, fun hbad => ?_⟩
  have mask : ∀ i j : Fin q, (if L.matrices 0 i j = 0 then (0 : ℝ) else 1) = L.matrices 0 i j := by
    intro i j
    rcases h01 i j with h | h <;> simp [h]
  obtain ⟨c, hc⟩ := not_forall.mp hbad
  refine RealLanguage.numerical_support_nonbasic_hard RealLanguage.positivePottsFoundation L hs
    (fun i => by rw [hunit i]; exact one_pos) ⟨c, ?_⟩
  simpa only [mask] using hc

end Nonnegative

/-! ### Lemma 3.2 -/

section HadamardParts

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 3.2 (Hadamard parts)**, as printed, for a nonbipartite and for a bipartite block.
(i) Any two Hadamard parts of one normal form have the same type. (ii) Every Hadamard part of one
normal form is, after a bijection of its indices on each side, a Hadamard part of every other
normal form; in particular any two Hadamard parts of two normal forms have the same type. -/
theorem lemma_3_2_printed :
    -- (i), nonbipartite
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) {C C' : Type}
      [Fintype C] [Fintype C'] {D : Matrix C C K} {D' : Matrix C' C' K},
      F.IsHadamardPartOf D → F.IsHadamardPartOf D' → (FiniteType D ↔ FiniteType D')) ∧
    -- (i), bipartite
    (∀ {K : Type} [Field K] {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
      {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
      {D : Matrix L₁ R₁ K} {D' : Matrix L₂ R₂ K},
      F.IsHadamardPartOf D → F.IsHadamardPartOf D' → (FiniteTypeBlock D ↔ FiniteTypeBlock D')) ∧
    -- (ii), nonbipartite
    (∀ {q : ℕ} {A : Fin q → Fin q → Qbar} (F F' : NormalForm A),
      (∃ α : Fin F.order ≃ Fin F'.order, (∀ x, (F'.colour x).2.1 = α (F.colour x).2.1) ∧
        ∀ {C : Type} [Fintype C] (D : Matrix C C Qbar) (T : TwinnedExpansion F.hadamard D),
          PartVia F.profileLaw.multiplier (vanishingDegrees F.phase F.magnitude) T →
          ∃ T' : TwinnedExpansion F'.hadamard D, (∀ x, T'.index x = α (T.index x)) ∧
            PartVia F'.profileLaw.multiplier (vanishingDegrees F'.phase F'.magnitude) T') ∧
      ∀ {C C' : Type} [Fintype C] [Fintype C'] {D : Matrix C C Qbar} {D' : Matrix C' C' Qbar},
        F.IsHadamardPartOf D → F'.IsHadamardPartOf D' → (FiniteType D ↔ FiniteType D')) ∧
    -- (ii), bipartite
    (∀ {l r : ℕ} {A : Fin l → Fin r → Qbar} (F F' : BipartiteNormalForm A),
      (∃ α α' : Fin F.order ≃ Fin F'.order, (∀ x, (F'.rowColour x).2.1 = α (F.rowColour x).2.1) ∧
        (∀ y, (F'.colColour y).2.1 = α' (F.colColour y).2.1) ∧
        ∀ {L' R' : Type} [Fintype L'] [Fintype R'] (D : Matrix L' R' Qbar)
          (T : TwinnedBlockExpansion F.hadamard D),
          BlockPartVia F.rowProfileLaw.multiplier F.colProfileLaw.multiplier
            (vanishingDegrees F.rowPhase F.rowMagnitude)
            (vanishingDegrees F.colPhase F.colMagnitude) T →
          ∃ T' : TwinnedBlockExpansion F'.hadamard D, (∀ x, T'.rowIndex x = α (T.rowIndex x)) ∧
            (∀ y, T'.colIndex y = α' (T.colIndex y)) ∧
            BlockPartVia F'.rowProfileLaw.multiplier F'.colProfileLaw.multiplier
              (vanishingDegrees F'.rowPhase F'.rowMagnitude)
              (vanishingDegrees F'.colPhase F'.colMagnitude) T') ∧
      ∀ {L₁ R₁ L₂ R₂ : Type} [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
        {D : Matrix L₁ R₁ Qbar} {D' : Matrix L₂ R₂ Qbar},
        F.IsHadamardPartOf D → F'.IsHadamardPartOf D' → (FiniteTypeBlock D ↔ FiniteTypeBlock D')) :=
  ⟨fun F _ _ _ _ _ _ hD hD' => F.finiteType_iff_of_isHadamardPartOf hD hD',
    fun F _ _ _ _ _ _ _ _ _ _ hD hD' => F.finiteTypeBlock_iff_of_isHadamardPartOf hD hD',
    fun F F' => ⟨NormalForm.lemma_3_2_ii F F', fun hD hD' => NormalForm.lemma_3_2_ii_type F F' hD hD'⟩,
    fun F F' => ⟨BipartiteNormalForm.lemma_3_2_ii F F',
      fun hD hD' => BipartiteNormalForm.lemma_3_2_ii_type F F' hD hD'⟩⟩

end HadamardParts

/-! ### Theorem 3.3 -/

section ZeroFree

open SymPlGH.GHStatement SymPlGH.FiniteType SymPlGH.Decision

/-- **Theorem 3.3 (finite type of a matrix without zero entry)**, as printed. (i) A symmetric matrix with no zero entry
(and at least one colour) has finite type if and only if it is a twinned Hadamard matrix of finite
type: a nonzero multiple of a matrix `D` with a lift of scale `1` that has finite type. (ii) Given
a code of a symmetric matrix with no zero entry, it is decidable whether the matrix has finite
type. -/
theorem theorem_3_3_printed :
    -- (i)
    (∀ {q : ℕ} (P : Presentation q), 0 < q → (∀ i j, P.interaction.table i j ≠ 0) →
      (OrdinaryFRT (Matrix.of P.interaction.table) ↔
        ∃ (c : ℂ) (D : Matrix (Fin q) (Fin q) ℂ), c ≠ 0 ∧
          (∀ i j, P.field.complexEmbedding (P.interaction.table i j) = c * D i j) ∧
          (∃ L : SymPlGH.Assembly.OrdinaryLift (fun i j => D i j), L.scale = 1) ∧ OrdinaryFRT D)) ∧
    -- (ii)
    (∃ decide : MatrixCode → Bool, Computable decide ∧
      ∀ {q : ℕ} (P : Presentation q), (∀ i j, P.interaction.table i j ≠ 0) →
        (decide (matrixCode P) = true ↔ OrdinaryFRT (Matrix.of P.interaction.table))) :=
  ⟨fun P hq zf => SymPlGH.Paper.FiniteType.zeroFree_frt_iff P hq zf,
    SymPlGH.Paper.FiniteType.zeroFree_frt_decidable⟩

end ZeroFree

/-! ### Lemma 4.2 -/

section TwinSum

open SymPlGH.Paper SymPlGH.Structure.Grid
open scoped BigOperators

open Classical in
/-- **Lemma 4.2 (the power sum of a twin class)**, as printed. For a block in normal form whose phases
satisfy the laws with the data `π(d)`, `ε_a(d)` and `b(d)`, at every twin class `(s, a)` and every
degree `d`, `∑_k (ρ_k θ_{(s,a,k)})^d = (-1)^{b(d)·s} ε_a(d) P(d)`; for the matrix of a bipartite
block in normal form the same holds for every twin class of the rows, and for every twin class of
the columns with the data of the columns. -/
theorem lemma_4_2_printed :
    -- nonbipartite
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) {π : ℕ → K → K}
      {ε : Fin F.order → ℕ → K} {b : ℕ → Fin F.bits → Bool},
      (∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
        phaseProfile F.phase F.magnitude s a d = signCharacter (K := K) (b d) s • (ε a d • π d)) →
      ∀ (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ),
        ∑ k, (F.magnitude k * F.phase s a k) ^ d =
          signCharacter (K := K) (b d) s * ε a d *
            ∑ r ∈ Finset.univ.image F.magnitude, r ^ d * π d r) ∧
    -- bipartite, rows
    (∀ {K : Type} [Field K] {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
      {π : ℕ → K → K} {ε : Fin F.order → ℕ → K} {b : ℕ → Fin F.bits → Bool},
      (∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
        phaseProfile F.rowPhase F.rowMagnitude s a d =
          signCharacter (K := K) (b d) s • (ε a d • π d)) →
      ∀ (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ),
        ∑ k, (F.rowMagnitude k * F.rowPhase s a k) ^ d =
          signCharacter (K := K) (b d) s * ε a d *
            ∑ r ∈ Finset.univ.image F.rowMagnitude, r ^ d * π d r) ∧
    -- bipartite, columns
    (∀ {K : Type} [Field K] {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
      {π' : ℕ → K → K} {ε' : Fin F.order → ℕ → K} {b' : ℕ → Fin F.bits → Bool},
      (∀ (d : ℕ) (s : Fin F.bits → Fin 2) (a : Fin F.order),
        phaseProfile F.colPhase F.colMagnitude s a d =
          signCharacter (K := K) (b' d) s • (ε' a d • π' d)) →
      ∀ (s : Fin F.bits → Fin 2) (a : Fin F.order) (d : ℕ),
        ∑ k, (F.colMagnitude k * F.colPhase s a k) ^ d =
          signCharacter (K := K) (b' d) s * ε' a d *
            ∑ r ∈ Finset.univ.image F.colMagnitude, r ^ d * π' d r) :=
  ⟨fun F => NormalForm.twinSum_eq_powerSum F,
    fun F => BipartiteNormalForm.rowTwinSum_eq_powerSum F,
    fun F => BipartiteNormalForm.colTwinSum_eq_powerSum F⟩

end TwinSum

/-! ### Lemma 4.4 -/

section PartsExist

open SymPlGH.Paper

/-- **Lemma 4.4 (admissible multiplicities exist)**, as printed. Every normal form, of a nonbipartite or of a
bipartite block (over a field of characteristic zero, such as the algebraic numbers), has
admissible multiplicities, and hence a Hadamard part: the Hadamard part by these multiplicities. -/
theorem lemma_4_4_printed :
    -- nonbipartite
    (∀ {K : Type} [Field K] [CharZero K] {X : Type} {A : X → X → K} (F : NormalForm A),
      ∃ n : Fin F.twins → ℕ, F.Admissible n ∧ F.IsHadamardPartOf (F.hadamardPart n)) ∧
    -- bipartite
    (∀ {K : Type} [Field K] [CharZero K] {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B),
      ∃ (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ), F.RowAdmissible n ∧
        F.ColAdmissible n' ∧ F.IsHadamardPartOf (F.hadamardPart n n')) := by
  refine ⟨fun F => ?_, fun F => ?_⟩
  · obtain ⟨n, hn⟩ := F.exists_admissible
    exact ⟨n, hn, F.isHadamardPartOf_hadamardPart hn⟩
  · obtain ⟨n, hn⟩ := F.exists_rowAdmissible
    obtain ⟨n', hn'⟩ := F.exists_colAdmissible
    exact ⟨n, n', hn, hn', F.isHadamardPartOf_hadamardPart hn hn'⟩

end PartsExist

/-! ### Lemma 4.4, for the normal forms of the statement -/

section PartsExistClassification

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Classification

/-- **Lemma 4.4 (admissible multiplicities exist)**, as printed, for the normal forms
`SymPlGH.Classification.NormalForm` and `SymPlGH.Classification.BipartiteNormalForm` of the
statement. Every normal form, of a nonbipartite or of a bipartite block, has admissible
multiplicities (on each side), the Hadamard factor with the twins copied by admissible
multiplicities is a Hadamard part, and hence the normal form has a Hadamard part. -/
theorem lemma_4_4_printed_classification :
    -- nonbipartite
    (∀ {X : Type} {A : X → X → Qbar} (F : SymPlGH.Classification.NormalForm A),
      (∃ n, AdmissibleMultiplicities F.twins.phase F.twins.magnitude n) ∧
      (∀ {n : Fin F.twins.count → ℕ}, AdmissibleMultiplicities F.twins.phase F.twins.magnitude n →
        Nonempty (HadamardPart F (twinnedMatrix F.hadamard (F.twins.copyPhase n)))) ∧
      ∃ (r : ℕ) (D : Fin r → Fin r → Qbar), Nonempty (HadamardPart F D)) ∧
    -- bipartite
    (∀ {L R : Type} {B : L → R → Qbar} (F : SymPlGH.Classification.BipartiteNormalForm B),
      (∃ n, AdmissibleMultiplicities F.rows.phase F.rows.magnitude n) ∧
      (∃ n', AdmissibleMultiplicities F.cols.phase F.cols.magnitude n') ∧
      (∀ {n : Fin F.rows.count → ℕ} {n' : Fin F.cols.count → ℕ},
        AdmissibleMultiplicities F.rows.phase F.rows.magnitude n →
        AdmissibleMultiplicities F.cols.phase F.cols.magnitude n' →
        Nonempty (BipartiteHadamardPart F
          (twinnedBlockMatrix F.hadamard (F.rows.copyPhase n) (F.cols.copyPhase n')))) ∧
      ∃ (l r : ℕ) (D : Fin l → Fin r → Qbar), Nonempty (BipartiteHadamardPart F D)) :=
  ⟨fun F => ⟨F.twins.exists_admissible, fun hn => ⟨F.partOf hn⟩, F.exists_hadamardPart⟩,
    fun F => ⟨F.rows.exists_admissible, F.cols.exists_admissible,
      fun hn hn' => ⟨F.partOf hn hn'⟩, F.exists_hadamardPart⟩⟩

end PartsExistClassification

/-! ### Lemma 4.5 -/

section PartValue

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

/-- **Lemma 4.5 (Hadamard parts by property)**, as printed. (i) For admissible multiplicities `n`,
the Hadamard part by these multiplicities is a Hadamard part, with the factor
`p_D(d) = ∑_ρ n_ρ π(d)_ρ`. (ii) For every Hadamard part `D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})`, with
factor `p_D` (`∑_{a_y = a} ψ_y^d = p_D(d) ε_a(d)`, and `p_D(d) ≠ 0` unless `d` is a vanishing
degree), and every number `μ ≠ 0`, the formula of Theorem 4.1 holds with `μ D` in the place of `D`
and `c/μ` in the place of `c`. -/
theorem lemma_4_5_printed_core :
    -- (i)
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) {n : Fin F.twins → ℕ},
      F.Admissible n →
      ∃ T : TwinnedExpansion F.hadamard (F.hadamardPart n),
        (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → F.hadamardPartFactor n d ≠ 0) ∧
        (∀ d ∈ vanishingDegrees F.phase F.magnitude, ∀ a, T.powerSum a d = 0) ∧
        ∀ a d, T.powerSum a d = F.hadamardPartFactor n d * F.profileLaw.multiplier a d) ∧
    -- (ii)
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) [Fintype X] {Y : Type}
      [Fintype Y] {D : Matrix Y Y K} {index : Y → Fin F.order} {ψ : Y → K},
      (∀ y y', D y y' = ψ y * ψ y' * F.hadamard (index y) (index y')) →
      ∀ {pD : ℕ → K}, (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → pD d ≠ 0) →
      (∀ a d, indexPowerSum index ψ a d = pD d * F.profileLaw.multiplier a d) →
      ∀ {μ : K}, μ ≠ 0 →
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E),
        homSum G A = (F.scale / μ) ^ Fintype.card E *
          (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector pD (G.degree v)) *
          (∏ j, siteInsertedIsingSum G (fun _ => F.coupling j)
            (fun v => F.signVector (G.degree v) j)) *
          homSum G (μ • D)) :=
  ⟨fun F _ hn => F.isHadamardPartOf_hadamardPart_factor hn,
    fun F _ _ _ _ _ _ entry _ hpD hsum _ hμ _ _ _ _ _ _ G =>
      F.value_of_scaled_hadamardPart entry hpD hsum hμ G⟩

end PartValue

/-! ### Lemma 4.7 -/

section BipartiteValue

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

/-- **Lemma 4.7 (bipartite blocks)**, as printed. Let `B` be the matrix of a bipartite block in
normal form, `D(y, y') = ψ_y ψ'_{y'} H(a_y, a'_{y'})` a Hadamard part of it, with factors `p_D` on
the rows and `p'_D` on the columns (the sums of powers of the phases of each class are `p_D(d)`
times the multiplier of the profile law of that side, and `p_D(d) ≠ 0` unless `d` is a vanishing
degree of that side), and `μ ≠ 0`. Then for every bipartite graph with its sides `L` and `R` named,
`Z_B = (c/μ)^{|E|} ∏_{v ∈ L} λ(deg v) ∏_{v ∈ R} λ'(deg v) ∏_j I(G, S_j; κ_j) · Z_{μD}`. -/
theorem lemma_4_7_printed {K : Type} [Field K] {L R : Type} {B : L → R → K}
    (F : BipartiteNormalForm B) [Fintype L] [Fintype R] {Y Y' : Type} [Fintype Y] [Fintype Y']
    {D : Matrix Y Y' K} {index : Y → Fin F.order} {index' : Y' → Fin F.order} {ψ : Y → K}
    {ψ' : Y' → K} (entry : ∀ y y', D y y' = ψ y * ψ' y' * F.hadamard (index y) (index' y'))
    {pD pD' : ℕ → K} (hpD : ∀ d, d ∉ vanishingDegrees F.rowPhase F.rowMagnitude → pD d ≠ 0)
    (hpD' : ∀ d, d ∉ vanishingDegrees F.colPhase F.colMagnitude → pD' d ≠ 0)
    (hsum : ∀ a d, indexPowerSum index ψ a d = pD d * F.rowProfileLaw.multiplier a d)
    (hsum' : ∀ a d, indexPowerSum index' ψ' a d = pD' d * F.colProfileLaw.multiplier a d)
    {μ : K} (hμ : μ ≠ 0)
    {VL VR E : Type} [Fintype VL] [Fintype VR] [Fintype E] [DecidableEq VL] [DecidableEq VR]
    [DecidableEq E] (left : E → VL) (right : E → VR) :
    bipartiteSum left right B =
      (F.scale / μ) ^ Fintype.card E *
        (∏ u, explicitFactor F.rowPhase F.rowMagnitude F.rowProfileLaw.vector pD
          ((bipartiteGraph left right).degree (.inl u))) *
        (∏ w, explicitFactor F.colPhase F.colMagnitude F.colProfileLaw.vector pD'
          ((bipartiteGraph left right).degree (.inr w))) *
        bipartiteSum left right (μ • D) *
        ∏ j, siteInsertedIsingSum (bipartiteGraph left right) (fun _ => F.coupling j)
          (fun v => F.sideSignVector v ((bipartiteGraph left right).degree v) j) := by
  rw [F.bipartiteSum_eq_explicit (D := μ • D) (index := index) (index' := index') (ψ := ψ)
    (ψ' := ψ') hμ (fun y y' => by rw [Matrix.smul_apply, entry, smul_eq_mul]; ring)
    (ε := F.rowProfileLaw.multiplier) (π := F.rowProfileLaw.vector) (c := pD)
    (Z := vanishingDegrees F.rowPhase F.rowMagnitude) (fun a d => F.rowProfileLaw.profile_eq a d)
    (fun d hd a => hd a) hpD hsum
    (ε' := F.colProfileLaw.multiplier) (π' := F.colProfileLaw.vector) (c' := pD')
    (Z' := vanishingDegrees F.colPhase F.colMagnitude) (fun a d => F.colProfileLaw.profile_eq a d)
    (fun d hd a => hd a) hpD' hsum' F.rowSignVector F.colSignVector
    (fun d s a => profileSignVector_spec F.rowSignLaw d s a)
    (fun d s a => profileSignVector_spec F.colSignLaw d s a) left right]
  rfl

end BipartiteValue

/-! ### Lemma 6.1 -/

section TwinsSummed

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType
open scoped BigOperators

open scoped Classical in
/-- **Lemma 6.1 (summing the twins)**, as printed, in either kind. (i) The value of a graph (a
gadget without terminals) is `c^|E|` times the sum over the index assignments `a` of the moments
at the degrees and the entries of the core. (ii) The value of a gadget at colours `x_i` of its
terminals is `c^|E|`, times `θ_{x_i}^{d_i}` at each terminal, times the value on twin classes at
the indices of the `x_i`. -/
theorem lemma_6_1_printed :
    -- (i), nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {V E : Type} [Fintype V]
      [Fintype E] (G : MultiGraph (Fin 0 ⊕ V) E),
      gadgetValue (Matrix.of M) G Fin.elim0 = T.scale ^ Fintype.card E *
        ∑ β : V → Fin T.order, (∏ v, T.moment (β v) (vertexDegree G (.inr v))) *
          ∏ e, T.core (Sum.elim Fin.elim0 β (G.src e)) (Sum.elim Fin.elim0 β (G.dst e))) ∧
    -- (i), bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {V E : Type} [Fintype V]
      [Fintype E] (G : MultiGraph (Fin 0 ⊕ V) E) (sort : Fin 0 ⊕ V → Fin 2),
      blockGadgetValue (Matrix.of B) G sort Fin.elim0 = T.scale ^ Fintype.card E *
        ∑ β : V → Fin T.order, (∏ v, T.sideMoment (sort (.inr v)) (β v) (vertexDegree G (.inr v))) *
          ∏ e, T.sideRead (sort (G.src e)) (sort (G.dst e)) (Sum.elim Fin.elim0 β (G.src e))
            (Sum.elim Fin.elim0 β (G.dst e))) ∧
    -- (ii), nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V]
      [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q),
      gadgetValue (Matrix.of M) G x = (T.scale ^ Fintype.card E *
        ∏ i, T.phase (x i) ^ vertexDegree G (.inl i)) * T.classValue G (T.twinClass ∘ x)) ∧
    -- (ii), bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {n : ℕ} {V E : Type}
      [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
      (x : Fin n → Fin l ⊕ Fin r), (∀ i, shoreOf (x i) = sort (.inl i)) →
      blockGadgetValue (Matrix.of B) G sort x = (T.scale ^ Fintype.card E *
        ∏ i, T.colourPhase (x i) ^ vertexDegree G (.inl i)) *
          T.sidedClassValue G sort (T.colourClass ∘ x)) := by
  refine ⟨fun T _ _ _ _ G => ?_, fun T _ _ _ _ G sort => ?_,
    fun T => T.gadgetValue_eq_classValue, fun T => T.blockGadgetValue_eq_sidedClassValue⟩
  · rw [T.gadgetValue_eq_classValue G Fin.elim0, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      show (T.twinClass ∘ Fin.elim0 : Fin 0 → Fin T.order) = Fin.elim0 from funext fun i => i.elim0]
    rfl
  · rw [T.blockGadgetValue_eq_sidedClassValue G sort Fin.elim0 (fun i => i.elim0),
      Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      show (T.colourClass ∘ Fin.elim0 : Fin 0 → Fin T.order) = Fin.elim0 from funext fun i => i.elim0]
    rfl

end TwinsSummed

/-! ### Lemma 6.2 -/

section Bundles

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 6.2 (bundles; the conjugate edge)**, as printed. A bundle of `k` edges between two terminals has the value
`M^{∘k}`, with entries `M(x, y)^k`, and adds `k` to the degree of each end; and for every period
`ℓ` of a twinned Hadamard matrix, of either kind, `M^{∘(ℓ-1)} = (c^(ℓ-1) / conj c) conj M`. -/
theorem lemma_6_2_printed_core :
    (∀ {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K) (k : ℕ) (x : Fin 2 → C),
      gadgetValue M (bundle k) x = M (x 0) (x 1) ^ k) ∧
    (∀ (k : ℕ) (i : Fin 2), vertexDegree (bundle k) (.inl i) = k) ∧
    -- nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) (x y : Fin q),
        ι (M x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (M x y))) ∧
    -- bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) (x : Fin l) (y : Fin r),
        ι (B x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (B x y))) :=
  ⟨gadgetValue_bundle, vertexDegree_bundle, fun hℓ => TwinnedHadamard.IsPeriod.complex_entry_pow_pred hℓ,
    fun hℓ => TwinnedHadamardBlock.IsPeriod.complex_entry_pow_pred hℓ⟩

end Bundles

/-! ### Lemma 6.3 -/

section EqualityPath

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 6.3 (the equality path)**, as printed, in either kind. The equality path between two
left terminals, with the conjugate edge at the second, has at colours `x`, `x'` the value
`c^ℓ m t' [a = a'] θ_x conj θ_{x'}` (the phases are roots of unity, so `conj θ = θ⁻¹`), and adds `1`
to the degree of the first terminal and `ℓ - 1` to that of the second; between two right terminals
the value is `c^ℓ m t [a = a'] θ'_x conj θ'_{x'}`. -/
theorem lemma_6_3_printed :
    -- nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ x : Fin 2 → Fin q, gadgetValue (Matrix.of M) (equalityPath ℓ) x =
        if T.twinClass (x 0) = T.twinClass (x 1) then
          T.scale ^ ℓ * T.order * T.twinSize * T.phase (x 0) * (T.phase (x 1))⁻¹
        else 0) ∧
    (∀ ℓ : ℕ, vertexDegree (equalityPath ℓ) (.inl 0) = 1 ∧
      vertexDegree (equalityPath ℓ) (.inl 1) = ℓ - 1) ∧
    -- bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      (∀ x x' : Fin l, blockGadgetValue (Matrix.of B) (equalityPath ℓ)
          (Sum.elim ![0, 0] fun _ => 1) ![.inl x, .inl x'] =
        if T.rowClass x = T.rowClass x' then
          T.scale ^ ℓ * T.order * T.colSize * T.rowPhase x * (T.rowPhase x')⁻¹
        else 0) ∧
      (∀ y y' : Fin r, blockGadgetValue (Matrix.of B) (equalityPath ℓ)
          (Sum.elim ![1, 1] fun _ => 0) ![.inr y, .inr y'] =
        if T.colClass y = T.colClass y' then
          T.scale ^ ℓ * T.order * T.rowSize * T.colPhase y * (T.colPhase y')⁻¹
        else 0) ∧
      vertexDegree (equalityPath ℓ) (.inl 0) = 1 ∧
      vertexDegree (equalityPath ℓ) (.inl 1) = ℓ - 1) :=
  ⟨fun hℓ => TwinnedHadamard.IsPeriod.gadgetValue_equalityPath hℓ,
    fun ℓ => ⟨vertexDegree_equalityPath_zero ℓ, vertexDegree_equalityPath_one ℓ⟩,
    fun hℓ => TwinnedHadamardBlock.IsPeriod.equalityPath_bipartite hℓ⟩

end EqualityPath

/-! ### Lemma 6.5 -/

section Neutral

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType
open scoped BigOperators

/-- **Lemma 6.5 (neutral vertices)**, as printed, in either kind. (i) The moment of a neutral
vertex (degree divisible by the period `ℓ`) is `t` on the left and `t'` on the right, at every
index; and for a function `g` of the colours that is constant on twin classes, the sum of `g` over
the twins of a colour `x` is `t g(x)` (on the right `t' g(x)`). (ii) The value of a gadget with
any number of terminals, all of them neutral, is `c^|E|` times its value on twin classes. -/
theorem lemma_6_5_printed :
    -- (i)
    ((∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (ℓ : ℕ), T.IsPeriod ℓ →
      (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d → T.moment a d = T.twinSize) ∧
      ∀ g : Fin q → Qbar, (∀ x y, T.twinClass x = T.twinClass y → g x = g y) → ∀ x,
        ∑ y ∈ Finset.univ.filter (fun y => T.twinClass y = T.twinClass x), g y =
          T.twinSize * g x) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (ℓ : ℕ), T.IsPeriod ℓ →
      (∀ (a : Fin T.order) (d : ℕ), ℓ ∣ d →
        T.sideMoment 0 a d = T.rowSize ∧ T.sideMoment 1 a d = T.colSize) ∧
      (∀ g : Fin l → Qbar, (∀ x x', T.rowClass x = T.rowClass x' → g x = g x') → ∀ x,
        ∑ x' ∈ Finset.univ.filter (fun x' => T.rowClass x' = T.rowClass x), g x' =
          T.rowSize * g x) ∧
      ∀ g : Fin r → Qbar, (∀ y y', T.colClass y = T.colClass y' → g y = g y') → ∀ y,
        ∑ y' ∈ Finset.univ.filter (fun y' => T.colClass y' = T.colClass y), g y' =
          T.colSize * g y) ∧
    -- (ii), nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E),
        (∀ i, ℓ ∣ vertexDegree G (.inl i)) → ∀ x : Fin n → Fin q,
          gadgetValue (Matrix.of M) G x = T.scale ^ Fintype.card E * T.classValue G (T.twinClass ∘ x)) ∧
    -- (ii), bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
        (sort : Fin n ⊕ V → Fin 2), (∀ i, ℓ ∣ vertexDegree G (.inl i)) →
        ∀ x : Fin n → Fin l ⊕ Fin r, (∀ i, shoreOf (x i) = sort (.inl i)) →
          blockGadgetValue (Matrix.of B) G sort x =
            T.scale ^ Fintype.card E * T.sidedClassValue G sort (T.colourClass ∘ x)) := by
  refine ⟨neutral_vertices, fun {q M} T {ℓ} hℓ {n V E} _ _ G hdeg x => ?_,
    fun {l r B} T {ℓ} hℓ => T.blockGadgetValue_eq_sidedClassValue_of_neutral hℓ⟩
  rw [T.gadgetValue_eq_classValue G x]
  congr 1
  rw [Finset.prod_eq_one, mul_one]
  intro i _
  obtain ⟨k, hk⟩ := hdeg i
  rw [hk, pow_mul, hℓ.phase_pow, one_pow]

end Neutral

/-! ### Lemma 6.6 -/

section Conjugate

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 6.6 (the conjugate of a gadget)**, as printed, in either kind. The complex conjugate of the value
of a gadget is a nonzero multiple of the value of the conjugate gadget (a plane gadget when the
given one is), with its terminals read in the order of the given gadget; and for a weighted
Hadamard matrix, the conjugate transpose of the matrix of a gadget is the matrix of its conjugate
mirror image, with the terminals read in the reverse order. -/
theorem lemma_6_6_printed :
    -- nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {k : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E),
        (Nonempty (TerminalDrawing G) → Nonempty (TerminalDrawing (conjGadget G ℓ))) ∧
        (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E ≠ 0 ∧
        ∀ x : Fin k → Fin q, ι (gadgetValue (Matrix.of M) (conjGadget G ℓ) x) =
          (ι T.scale ^ (ℓ - 1) / star (ι T.scale)) ^ Fintype.card E *
            star (ι (gadgetValue (Matrix.of M) G (x ∘ Fin.rev)))) ∧
    -- bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {k : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin k ⊕ V) E),
        Nonempty (TerminalDrawing G) → ∀ (word : Fin k → Fin 2) (sort : V → Fin 2),
          Nonempty (TerminalDrawing (conjGadget G ℓ)) ∧
          ∃ s : ℂ, s ≠ 0 ∧ ∀ x : Fin k → Fin l ⊕ Fin r,
            star (ι (blockGadgetValue (Matrix.of B) G (Sum.elim word sort) x)) =
              s * ι (blockGadgetValue (Matrix.of B) (conjGadget G ℓ)
                (Sum.elim (word ∘ Fin.rev) sort) (x ∘ Fin.rev))) ∧
    -- weighted Hadamard matrices
    (∀ {n ℓ : ℕ} {W : WeightedHadamard n ℓ} {k : ℕ} (Ψ : WeightedGadget W k) (α : Fin k → Fin n),
      Ψ.conj.value α = star (Ψ.value (α ∘ Fin.rev))) := by
  refine ⟨fun {q M T ℓ} hℓ ι k V E _ _ G => ⟨fun hG => conjGadget_drawing G hG ℓ, ?_,
      fun x => hℓ.gadgetValue_conjGadget ι G x⟩,
    fun hℓ => TwinnedHadamardBlock.IsPeriod.exists_star_blockGadgetValue_eq hℓ,
    fun Ψ α => Ψ.value_conj α⟩
  have hs : ι T.scale ≠ 0 := (map_ne_zero ι).mpr T.scale_ne_zero
  exact pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hs) (star_ne_zero.mpr hs))

end Conjugate

/-! ### Lemma 6.7 -/

section UnitDiagonal

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 6.7 (unit diagonal)**, as printed, for the nonbipartite kind. (i) There is a choice
of the core and the phases, with the same scalar, in which the core has unit diagonal; it is
obtained from the given choice by the change `H(a, b) ↦ H(a, b) / (ζ_a ζ_b)`, `θ_x ↦ ζ_{a(x)} θ_x`
with roots of unity `ζ`, and if `ℓ` is a period of the given choice, then `2ℓ` is a period of the
new one. (ii) Adding `j_i` loops at the `i`th terminal of a gadget (a plane gadget when the given
one is) multiplies its value at `x` by `∏ M(x_i, x_i)^{j_i}`, adds `2 j_i` to the degree of the
`i`th terminal and changes no other degree, and multiplies the value on twin classes by
`∏ H(a_i, a_i)^{j_i}`; in a choice with unit diagonal, `M(x, x) = c θ_x²` and the loops do not
change the value on twin classes. -/
theorem lemma_6_7_printed :
    -- (i)
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M),
      ∃ (ζ : Fin T.order → Qbar) (hζ : ∀ a, IsRootOfUnity (ζ a)),
        (T.shift ζ hζ).scale = T.scale ∧
        (∀ a b, (T.shift ζ hζ).core a b = T.core a b / (ζ a * ζ b)) ∧
        (∀ x, (T.shift ζ hζ).phase x = ζ (T.twinClass x) * T.phase x) ∧
        (∀ a, (T.shift ζ hζ).core a a = 1) ∧
        ∀ ℓ, T.IsPeriod ℓ → (T.shift ζ hζ).IsPeriod (2 * ℓ)) ∧
    -- (ii)
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M) {n : ℕ} {V E : Type} [Fintype V]
      [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (j : Fin n → ℕ),
      (Nonempty (TerminalDrawing G) → Nonempty (TerminalDrawing (loopsGraph G j))) ∧
      (∀ x : Fin n → Fin q, gadgetValue (Matrix.of M) (loopsGraph G j) x =
        gadgetValue (Matrix.of M) G x * ∏ i, M (x i) (x i) ^ j i) ∧
      (∀ i, vertexDegree (loopsGraph G j) (.inl i) = vertexDegree G (.inl i) + 2 * j i) ∧
      (∀ v, vertexDegree (loopsGraph G j) (.inr v) = vertexDegree G (.inr v)) ∧
      (∀ α, T.classValue (loopsGraph G j) α = T.classValue G α * ∏ i, T.core (α i) (α i) ^ j i) ∧
      ((∀ a, T.core a a = 1) →
        (∀ x, M x x = T.scale * T.phase x ^ 2) ∧
        ∀ α, T.classValue (loopsGraph G j) α = T.classValue G α)) := by
  refine ⟨fun T => ?_, fun {q M} T {n V E} _ _ G j => T.lemma_6_7_ii G j⟩
  obtain ⟨ζ, hζ, unit, period⟩ := T.exists_unitDiagonal
  exact ⟨ζ, hζ, rfl, fun _ _ => rfl, fun _ => rfl, unit, period⟩

end UnitDiagonal

/-! ### Theorem 7.1 -/

section TwoTerminals

open SymPlGH.Assembly SymPlGH.FiniteType

/-- **Theorem 7.1 (finite type is torsion at two neutral terminals)**, as printed, in either kind. Let `ℓ` be a period of a choice
for a twinned Hadamard matrix. Then the matrix has finite type if and only if every connected
gadget with two distinct left terminals, both of degree exactly `ℓ`, has a torsion value. -/
theorem theorem_7_1_printed :
    -- nonbipartite
    (∀ {q : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
      (L : OrdinaryLift fun x y => ι (M x y)) {ℓ : ℕ}, L.IsPeriod ℓ →
        (SymPlGH.Paper.FiniteType M ↔ OrdinaryExactFlat M ℓ)) ∧
    -- bipartite
    (∀ {l r : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
      (P : PeriodicLift fun x y => ι (B x y)) {ℓ : ℕ}, P.IsPeriod ℓ →
        (SymPlGH.Paper.FiniteTypeBlock (Matrix.of B) ↔ SortedExactFlat (Matrix.of B) ℓ)) :=
  ⟨fun {_ _ _ _ _ M} L _ hℓ => (SymPlGH.Paper.finiteType_iff_ordinaryFRT M).trans
      (SymPlGH.Paper.OpeningPeriod.ordinary_frt_iff_exactFlat_of_isPeriod L hℓ),
    fun {_ _ _ _ _ _ B} P _ hℓ => (SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT (Matrix.of B)).trans
      (SymPlGH.Paper.OpeningPeriod.sorted_frt_iff_exactFlat_of_isPeriod P hℓ)⟩

end TwoTerminals

/-! ### Lemma 7.3 -/

section ProportionalOrOrthogonal

open SymPlGH.Paper.OpeningGram

universe u v

/-- **Lemma 7.3 (proportional or orthogonal)**, as printed. Let `v_1, …, v_n` be vectors of a
complex inner product space whose Gram matrix has a constant diagonal and is torsion. Then any two
of the `v_i` are proportional or orthogonal; if moreover the square of the Gram matrix is torsion,
then the classes of proportional vectors have one size, and the Gram matrix is a nonnegative
multiple of an orthogonal projection. -/
theorem lemma_7_3_printed {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : Type v}
    [Fintype n] [DecidableEq n] {v : n → E} (diag : ∀ i j, Matrix.gram ℂ v i i = Matrix.gram ℂ v j j)
    (tors : SymPlGH.HasTorsionRatios fun p : n × n => Matrix.gram ℂ v p.1 p.2) :
    (∀ i j, (∃ c : ℂ, c ≠ 0 ∧ v j = c • v i) ∨ inner ℂ (v i) (v j) = 0) ∧
    ((SymPlGH.HasTorsionRatios fun p : n × n => (Matrix.gram ℂ v * Matrix.gram ℂ v) p.1 p.2) →
      (∀ i j, (propClass v i).card = (propClass v j).card) ∧
      ∃ (s : ℝ) (P : Matrix n n ℂ), 0 ≤ s ∧ P.IsHermitian ∧ P * P = P ∧
        Matrix.gram ℂ v = (s : ℂ) • P) :=
  ⟨gram_proportional_or_orthogonal diag tors, fun tors2 =>
    ⟨gram_card_class_eq diag tors tors2, gram_eq_smul_projection diag tors tors2⟩⟩

/-- **Lemma 7.3 (proportional or orthogonal)**, as printed, with the first clause for any family
of vectors. Let `v_i` be vectors of a complex inner product space whose Gram matrix has a constant
diagonal and is torsion. Then any two of the `v_i` are proportional or orthogonal; if moreover
there are finitely many of them and the square of the Gram matrix is torsion, then the classes of
proportional vectors have one size, and the Gram matrix is a nonnegative multiple of an orthogonal
projection. -/
theorem lemma_7_3_printed' {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : Type v}
    {v : n → E} (diag : ∀ i j, Matrix.gram ℂ v i i = Matrix.gram ℂ v j j)
    (tors : SymPlGH.HasTorsionRatios fun p : n × n => Matrix.gram ℂ v p.1 p.2) :
    (∀ i j, (∃ c : ℂ, c ≠ 0 ∧ v j = c • v i) ∨ inner ℂ (v i) (v j) = 0) ∧
    (∀ [Fintype n] [DecidableEq n],
      (SymPlGH.HasTorsionRatios fun p : n × n => (Matrix.gram ℂ v * Matrix.gram ℂ v) p.1 p.2) →
      (∀ i j, (propClass v i).card = (propClass v j).card) ∧
      ∃ (s : ℝ) (P : Matrix n n ℂ), 0 ≤ s ∧ P.IsHermitian ∧ P * P = P ∧
        Matrix.gram ℂ v = (s : ℂ) • P) :=
  ⟨gram_proportional_or_orthogonal diag tors, fun tors2 =>
    ⟨gram_card_class_eq diag tors tors2, gram_eq_smul_projection diag tors tors2⟩⟩

end ProportionalOrOrthogonal

/-! ### Lemma 7.5 -/

section Reset

open SymPlGH.Assembly SymPlGH.FiniteType

/-- **Lemma 7.5 (connecting and resetting)**, as printed, in either kind. Let `g` be a period of the choice. For
every gadget with two distinct left terminals whose value is constant on twin classes (as it is
when the degrees are multiples of `g`), the value is a complex multiple (possibly zero) of the
value of a connected gadget with two distinct left terminals, both of degree exactly `g`. -/
theorem lemma_7_5_printed :
    -- nonbipartite
    (∀ {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
      (L : OrdinaryLift fun x y => ι (M x y)) {g : ℕ}, L.IsPeriod g →
        ∀ t ∈ SymPlGH.orderedBoundaryGraphValues ({M} : Set (Matrix (Fin q) (Fin q) K)) 2,
          TwinConstant L.rowClass (Matrix.of fun x y => ι (t ![x, y])) →
            ∃ t' ∈ ordinaryExactTables M g, ∃ c : ℂ,
              (Matrix.of fun x y => ι (t ![x, y])) = c • t'.map ι) ∧
    -- bipartite
    (∀ {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
      (P : PeriodicLift fun x y => ι (B x y)) {g : ℕ}, P.IsPeriod g →
        ∀ t ∈ rowTensors (Matrix.of B) 2,
          TwinConstant P.rowClass (Matrix.of fun x y => ι (t ![Sum.inl x, Sum.inl y])) →
            ∃ t' ∈ sortedExactTables (Matrix.of B) g, ∃ c : ℂ,
              (Matrix.of fun x y => ι (t ![Sum.inl x, Sum.inl y])) = c • t'.map ι) :=
  ⟨fun L _ hg => SymPlGH.Paper.OpeningPeriod.ordinaryConnect_of_isPeriod L hg,
    fun P _ hg => SymPlGH.Paper.OpeningPeriod.sortedConnect_of_isPeriod P hg⟩

end Reset

/-! ### Lemma 7.6 -/

section Legs

open PlanarCounting.Statement SymPlGH.Paper

/-- **Lemma 7.6 (legs)**, as printed, in either kind. For every `n`, every choice of the sides of
`n` distinct terminals and every choice of their degrees modulo the period `ℓ`, there are a number
`w ≤ ℓ n` and an injective linear map `Φ` from the functions of `n` indices to the functions of `w`
indices such that for every gadget with such terminals there is a gadget with `w` legs whose value
on twin classes is `Φ` of the value on twin classes of the given one. -/
theorem lemma_7_6_printed :
    -- nonbipartite
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (n : ℕ) (d : Fin n → ℕ), ∃ w ≤ ℓ * n,
        ∃ Φ : ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin w → Fin T.order) → Qbar),
          Function.Injective Φ ∧
          ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E),
            Nonempty (TerminalDrawing G) → (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) →
            ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin w ⊕ V') E'),
              Nonempty (TerminalDrawing G') ∧ (∀ i, vertexDegree G' (.inl i) = 1) ∧
                T.classValue G' = Φ (T.classValue G)) ∧
    -- bipartite
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B) {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (n : ℕ) (word : Fin n → Fin 2) (d : Fin n → ℕ), ∃ w ≤ ℓ * n,
        ∃ Φ : ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin w → Fin T.order) → Qbar),
          Function.Injective Φ ∧
          ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : V → Fin 2),
            Nonempty (TerminalDrawing G) → (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) →
            ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin w ⊕ V') E')
              (sort' : V' → Fin 2), Nonempty (TerminalDrawing G') ∧
              (∀ i, vertexDegree G' (.inl i) = 1) ∧
                T.sidedClassValue G' (Sum.elim (fun _ => 0) sort') =
                  Φ (T.sidedClassValue G (Sum.elim word sort))) :=
  ⟨fun hℓ => TwinnedHadamard.exists_legs_encoding hℓ,
    fun T _ hℓ => TwinnedHadamardBlock.exists_legs_encoding T hℓ⟩

end Legs

/-! ### Lemma 7.7 -/

section Gluing

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType
open scoped BigOperators ComplexConjugate

/-- **Lemma 7.7 (gluing)**, as printed, in either kind. Let two gadgets have `m + j` left
terminals each, the degrees of corresponding terminals of the first and of the conjugate of the
second adding up to a multiple of the period `ℓ`. After `j` closing steps the result is a gadget
whose terminals are the first `m` terminals of the first gadget followed by their partners in the
reverse order, of the same degrees, and whose value on twin classes is `t^j` times the tensor
obtained from `F₁ ⊗ conj F₂` by summing the `j` closed pairs; after all `w` steps it is a planar
graph whose value on twin classes is `t^w ⟨F₂, F₁⟩`. -/
theorem lemma_7_7_printed :
    -- nonbipartite, j steps
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {m j : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁]
        [Fintype E₂] (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂),
        Nonempty (TerminalDrawing G₁) → Nonempty (TerminalDrawing G₂) →
        (∀ i : Fin (m + j), ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) →
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin (m + m) ⊕ V) E),
          Nonempty (TerminalDrawing G) ∧
          (∀ i : Fin m, vertexDegree G (.inl (Fin.castAdd m i)) =
            vertexDegree G₁ (.inl (Fin.castAdd j i))) ∧
          (∀ i : Fin m, vertexDegree G (.inl (Fin.natAdd m i.rev)) =
            (ℓ - 1) * vertexDegree G₂ (.inl (Fin.castAdd j i))) ∧
          ∀ A B : Fin m → Fin T.order,
            ι (T.classValue G (Fin.append A (B ∘ Fin.rev))) =
              (T.twinSize : ℂ) ^ j * seamDisk (fun α => ι (T.classValue G₁ α))
                (fun α => ι (T.classValue G₂ α)) m j rfl A B) ∧
    -- nonbipartite, w steps
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {w : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁]
        [Fintype E₂] (G₁ : MultiGraph (Fin w ⊕ V₁) E₁) (G₂ : MultiGraph (Fin w ⊕ V₂) E₂),
        Nonempty (TerminalDrawing G₁) → Nonempty (TerminalDrawing G₂) →
        (∀ i : Fin w, ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) →
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 0 ⊕ V) E),
          Nonempty (TerminalDrawing G) ∧
          ι (T.classValue G Fin.elim0) = (T.twinSize : ℂ) ^ w *
            ∑ x : Fin w → Fin T.order, ι (T.classValue G₁ x) * conj (ι (T.classValue G₂ x))) ∧
    -- bipartite, j steps
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {m j : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁]
        [Fintype E₂] (G₁ : MultiGraph (Fin (m + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + j) ⊕ V₂) E₂),
        Nonempty (TerminalDrawing G₁) → Nonempty (TerminalDrawing G₂) →
        ∀ (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2),
        (∀ i : Fin (m + j), ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) →
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin (m + m) ⊕ V) E)
          (sort : V → Fin 2), Nonempty (TerminalDrawing G) ∧
          (∀ i : Fin m, vertexDegree G (.inl (Fin.castAdd m i)) =
            vertexDegree G₁ (.inl (Fin.castAdd j i))) ∧
          (∀ i : Fin m, vertexDegree G (.inl (Fin.natAdd m i.rev)) =
            (ℓ - 1) * vertexDegree G₂ (.inl (Fin.castAdd j i))) ∧
          ∀ A C : Fin m → Fin T.order,
            ι (T.sidedClassValue G (Sum.elim (leftWord (m + m)) sort) (Fin.append A (C ∘ Fin.rev))) =
              (T.rowSize : ℂ) ^ j *
                seamDisk (fun α => ι (T.sidedClassValue G₁ (Sum.elim (leftWord (m + j)) s₁) α))
                  (fun α => ι (T.sidedClassValue G₂ (Sum.elim (leftWord (m + j)) s₂) α)) m j rfl A C) ∧
    -- bipartite, w steps
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) {w : ℕ} {V₁ V₂ E₁ E₂ : Type} [Fintype V₁] [Fintype V₂] [Fintype E₁]
        [Fintype E₂] (G₁ : MultiGraph (Fin w ⊕ V₁) E₁) (G₂ : MultiGraph (Fin w ⊕ V₂) E₂),
        Nonempty (TerminalDrawing G₁) → Nonempty (TerminalDrawing G₂) →
        ∀ (s₁ : V₁ → Fin 2) (s₂ : V₂ → Fin 2),
        (∀ i : Fin w, ℓ ∣ vertexDegree G₁ (.inl i) + (ℓ - 1) * vertexDegree G₂ (.inl i)) →
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 0 ⊕ V) E)
          (sort : V → Fin 2), Nonempty (TerminalDrawing G) ∧
          ι (T.sidedClassValue G (Sum.elim (leftWord 0) sort) Fin.elim0) = (T.rowSize : ℂ) ^ w *
            ∑ x : Fin w → Fin T.order,
              ι (T.sidedClassValue G₁ (Sum.elim (leftWord w) s₁) x) *
                conj (ι (T.sidedClassValue G₂ (Sum.elim (leftWord w) s₂) x))) :=
  ⟨fun hℓ => TwinnedHadamard.IsPeriod.gluing hℓ, fun hℓ => TwinnedHadamard.IsPeriod.gluing_closed hℓ,
    fun hℓ => TwinnedHadamardBlock.IsPeriod.sidedGluing hℓ,
    fun hℓ => TwinnedHadamardBlock.IsPeriod.sidedGluing_closed hℓ⟩

end Gluing

/-! ### Lemma 7.10 -/

section FewLines

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType

universe u

/-- **Lemma 7.10 (few overlaps, few lines)**, as printed. (i) A set of nonzero vectors of `ℂ^δ` whose normalised
squared overlaps lie in a finite set `Q` lies on at most `|Q|^(δ²)` lines. (ii) A set of tensors
with `w` arguments in a finite set whose closing ratios lie in a finite set `A` lies on at most
`(1 + |A|^w)^(δ²)` lines, `δ` the dimension of the space of such tensors; in particular, if for
every `w` the closing ratios of all pairs of values on twin classes of gadgets with `w` legs lie
in a finite set, then the twinned Hadamard matrix (of either kind) has finite type. -/
theorem lemma_7_10_printed :
    -- (i)
    (∀ {ι : Type u} [Fintype ι] (S : Set (ι → ℂ)) (Ω : Set ℝ), Ω.Finite →
      (∀ F ∈ S, ∀ G ∈ S, overlap F G ∈ Ω) →
        (normRay '' S).Finite ∧ (normRay '' S).ncard ≤ Ω.ncard ^ (Fintype.card ι ^ 2)) ∧
    -- (ii)
    (∀ {C : Type u} [Fintype C] {w : ℕ} (S : Set ((Fin w → C) → ℂ)) (A : Set ℝ), A.Finite →
      (∀ F ∈ S, ∀ G ∈ S, CapFactorsIn A w (pairDisk F G)) →
        (SymPlGH.projectiveRay ℂ '' S).Finite ∧
          (SymPlGH.projectiveRay ℂ '' S).ncard ≤ (1 + A.ncard ^ w) ^ ((Fintype.card C ^ w) ^ 2)) ∧
    -- (ii), in particular
    ((∀ (q : ℕ) (M : Fin q → Fin q → Qbar) (T : TwinnedHadamard M) (ι : Qbar →+* ℂ),
      (∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
        CapFactorsIn A w (pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) →
      FiniteType (Matrix.of M)) ∧
    ∀ (l r : ℕ) (B : Fin l → Fin r → Qbar) (T : TwinnedHadamardBlock B) (ι : Qbar →+* ℂ),
      (∀ w, ∃ A : Set ℝ, A.Finite ∧ ∀ F ∈ T.legValues w, ∀ G ∈ T.legValues w,
        CapFactorsIn A w (pairDisk (fun x => ι (F x)) (fun x => ι (G x)))) →
      FiniteTypeBlock (Matrix.of B)) :=
  ⟨fun S Ω hΩ hov => normRay_image_finite_of_overlaps S Ω hΩ hov,
    fun S A hA caps => finite_rays_of_capFactors S A hA caps, finiteType_of_closingRatios⟩

end FewLines

/-! ### Lemma 7.11 -/

section Operations

open SymPlGH.Assembly SymPlGH.FiniteType
open scoped BigOperators

/-- **Lemma 7.11 (operations)**, as printed, in either kind. Let `F` be the value of a
connected gadget with two distinct left terminals of degree exactly the period `N`. Then `F Fᵀ` and
`F ∘ conj F` are complex multiples of values of such gadgets. -/
theorem lemma_7_11_printed :
    -- nonbipartite
    (∀ {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
      (L : OrdinaryLift fun x y => ι (M x y)),
      (∀ t ∈ ordinaryExactTables M L.period, ∃ t' ∈ ordinaryExactTables M L.period, ∃ c : ℂ,
        (Matrix.of fun x y => ι (∑ z, t x z * t y z)) = c • t'.map ι) ∧
      (∀ t ∈ ordinaryExactTables M L.period, ∃ t' ∈ ordinaryExactTables M L.period, ∃ c : ℂ,
        (Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ)) = c • t'.map ι)) ∧
    -- bipartite
    (∀ {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
      (P : PeriodicLift fun x y => ι (B x y)),
      (∀ t ∈ sortedExactTables (Matrix.of B) P.period,
        ∃ t' ∈ sortedExactTables (Matrix.of B) P.period, ∃ c : ℂ,
          (Matrix.of fun x y => ι (∑ z, t x z * t y z)) = c • t'.map ι) ∧
      (∀ t ∈ sortedExactTables (Matrix.of B) P.period,
        ∃ t' ∈ sortedExactTables (Matrix.of B) P.period, ∃ c : ℂ,
          (Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ)) = c • t'.map ι)) :=
  ⟨fun L => ⟨ordinary_gramClosed L, ordinary_schurClosed L⟩,
    fun P => ⟨sorted_gramClosed P, sorted_schurClosed P⟩⟩

end Operations

/-! ### Corollary 7.12 -/

section Count

open SymPlGH.Assembly SymPlGH.FiniteType

/-- **Corollary 7.12 (a count of lines)**, as printed, in either kind. If the twinned Hadamard
matrix has finite type, then for every `n` and every choice of the sides of `n` distinct terminals
the values of the gadgets with such terminals lie on at most
`N^n (1 + (2^(q²) (1 + τ)^(q²))^(N n))^(q^(2 N n))` lines, `q` the number of (left) colours and `τ`
the number of roots of unity of the number field. -/
theorem corollary_7_12_printed :
    -- nonbipartite
    (∀ {q : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
      (L : OrdinaryLift fun x y => ι (M x y)), OrdinaryFRT M → ∀ n : ℕ,
        (SymPlGH.projectiveRay K '' ordinaryMarkedTensors M n).Finite ∧
        (SymPlGH.projectiveRay K '' ordinaryMarkedTensors M n).ncard ≤
          L.period ^ n * (1 + (2 ^ (q ^ 2) *
            (1 + ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard) ^ (q ^ 2)) ^
              (L.period * n)) ^ (q ^ (2 * (L.period * n)))) ∧
    -- bipartite
    (∀ {l r : ℕ} {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
      (L : PeriodicLift fun x y => ι (B x y)), SortedFRT (Matrix.of B) →
        ∀ (n : ℕ) (word : Fin n → Fin 2),
        (SymPlGH.projectiveRay K '' sortedMarkedTensors (Matrix.of B) word).Finite ∧
        (SymPlGH.projectiveRay K '' sortedMarkedTensors (Matrix.of B) word).ncard ≤
          L.period ^ n * (1 + (2 ^ (l ^ 2) *
            (1 + ({z : K | ∃ k : ℕ, 0 < k ∧ z ^ k = 1} : Set K).ncard) ^ (l ^ 2)) ^
              (L.period * n)) ^ (l ^ (2 * (L.period * n)))) :=
  ⟨fun L frt => ordinary_lineCount_of_lift L frt, fun L frt => sorted_lineCount_of_lift L frt⟩

end Count

/-! ### Theorem 7.13 -/

section ClosedValues

open PlanarCounting.Statement SymPlGH.Paper

/-- **Theorem 7.13 (closed values determine the type)**, as printed, for matrices with complex entries. (i) If two
square matrices `A`, `A'`, of any orders, give every planar graph the same value, then for every
`n` the values of the gadgets with `n` terminals lie on as many lines for `A` as for `A'`; in
particular `A` has finite type if and only if `A'` has. (ii) The same for the matrices of two
bipartite blocks, of any formats, with every choice of the sides of the terminals. -/
theorem theorem_7_13_printed :
    -- (i)
    (∀ {C C' : Type} [Fintype C] [Fintype C'] {M : Matrix C C ℂ} {M' : Matrix C' C' ℂ},
      (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
        G.IsPlane → Example.partitionFunction G M = Example.partitionFunction G M') →
      (∀ {n m : ℕ} (occ : Fin n → Fin m), Function.Surjective occ →
        Nonempty (gadgetLines M n m occ ≃ gadgetLines M' n m occ)) ∧
      (FiniteType M ↔ FiniteType M')) ∧
    -- (ii)
    (∀ {L R L' R' : Type} [Fintype L] [Fintype R] [Fintype L'] [Fintype R']
      {B : Matrix L R ℂ} {B' : Matrix L' R' ℂ},
      (∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
        ∀ sort : V → Fin 2, blockValue B G sort = blockValue B' G sort) →
      (∀ {n m : ℕ} (occ : Fin n → Fin m), Function.Surjective occ → ∀ word : Fin m → Fin 2,
        Nonempty (blockGadgetLines B n m occ word ≃ blockGadgetLines B' n m occ word)) ∧
      (FiniteTypeBlock B ↔ FiniteTypeBlock B')) :=
  ⟨fun h => ⟨fun occ hocc => nonempty_gadgetLines_equiv isAnisotropic_complexConj h occ hocc,
      finiteType_iff_of_partitionFunction_eq_complex h⟩,
    fun h => ⟨fun occ hocc word =>
        nonempty_blockGadgetLines_equiv isAnisotropic_complexConj h occ hocc word,
      finiteTypeBlock_iff_of_blockValue_eq_complex h⟩⟩

end ClosedValues

end SymPlGH.Paper.PrintedFirstA
