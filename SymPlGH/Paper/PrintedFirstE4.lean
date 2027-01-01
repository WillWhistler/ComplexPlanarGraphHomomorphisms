module

public import SymPlGH.Paper.AutomorphismNormalForm
public import SymPlGH.Paper.NormalForm.TypesSheet
public import SymPlGH.Assembly.CollapseCorollaries
public import SymPlGH.Assembly.Separation
public import SymPlGH.Assembly.Final

/-!
# Printed statements of Section 39, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_39_2_printed`: Lemma 39.2 (invariance under isomorphisms of fields).
* `theorem_39_5_printed`: Theorem 39.5 (the two deciders).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstE

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Paper

/-! ### Lemma 39.2 -/

section Invariance

variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K')

/-- The multiplicities admissible for a normal form are those admissible for its image. -/
theorem admissible_mapEquiv_iff {X : Type} {A : X → X → K} (F : NormalForm A)
    (n : Fin F.twins → ℕ) : (F.mapEquiv τ).Admissible n ↔ F.Admissible n := by
  refine ⟨fun h => ?_, fun h => F.admissible_mapEquiv τ h⟩
  have h' := admissibleMultiplicities_map τ.symm (h : AdmissibleMultiplicities
    (fun s a k => τ (F.phase s a k)) (fun k => τ (F.magnitude k)) n)
  simp only [RingEquiv.symm_apply_apply] at h'
  exact h'

/-- The row multiplicities admissible for a bipartite normal form are those admissible for its
image. -/
theorem rowAdmissible_mapEquiv_iff {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
    (n : Fin F.rowTwins → ℕ) : (F.mapEquiv τ).RowAdmissible n ↔ F.RowAdmissible n := by
  refine ⟨fun h => ?_, fun h => F.rowAdmissible_mapEquiv τ h⟩
  have h' := admissibleMultiplicities_map τ.symm (h : AdmissibleMultiplicities
    (fun s a k => τ (F.rowPhase s a k)) (fun k => τ (F.rowMagnitude k)) n)
  simp only [RingEquiv.symm_apply_apply] at h'
  exact h'

/-- The column multiplicities admissible for a bipartite normal form are those admissible for its
image. -/
theorem colAdmissible_mapEquiv_iff {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)
    (n : Fin F.colTwins → ℕ) : (F.mapEquiv τ).ColAdmissible n ↔ F.ColAdmissible n := by
  refine ⟨fun h => ?_, fun h => F.colAdmissible_mapEquiv τ h⟩
  have h' := admissibleMultiplicities_map τ.symm (h : AdmissibleMultiplicities
    (fun s a k => τ (F.colPhase s a k)) (fun k => τ (F.colMagnitude k)) n)
  simp only [RingEquiv.symm_apply_apply] at h'
  exact h'

/-- **Lemma 39.2 (the criterion is a property of the code)**: for an isomorphism `τ : K ≃+* K'` of fields applied entry by
entry, (i) a block has a normal form exactly when its image has one (nonbipartite and bipartite);
(ii) the image `F.mapEquiv τ` of a normal form `F` is a normal form of the image, the same
multiplicities are admissible for both, and the image of the Hadamard part by multiplicities `n`
of the first is the Hadamard part by `n` of the second (nonbipartite and bipartite); (iii) a
symmetric matrix has finite type exactly when its image has, and so has a bipartite block.
Consequently the criterion of Theorem A holds for `M` exactly when it holds for `τ'(M)`, for every
automorphism `τ'` of the algebraic numbers and for the restriction of every automorphism of `ℂ`;
and two presentations with a common code both satisfy the criterion or neither does. -/
theorem lemma_39_2_printed :
    -- (i)
    (∀ {X : Type} (A : X → X → K), HasNormalForm (fun x y => τ (A x y)) ↔ HasNormalForm A) ∧
    (∀ {L R : Type} (B : L → R → K),
      HasBipartiteNormalForm (fun x y => τ (B x y)) ↔ HasBipartiteNormalForm B) ∧
    -- (ii)
    (∀ {X : Type} {A : X → X → K} (F : NormalForm A) (n : Fin F.twins → ℕ),
      ((F.mapEquiv τ).Admissible n ↔ F.Admissible n) ∧
        (F.mapEquiv τ).hadamardPart n = (F.hadamardPart n).map τ) ∧
    (∀ {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B) (n : Fin F.rowTwins → ℕ)
      (n' : Fin F.colTwins → ℕ),
      ((F.mapEquiv τ).RowAdmissible n ↔ F.RowAdmissible n) ∧
      ((F.mapEquiv τ).ColAdmissible n' ↔ F.ColAdmissible n') ∧
        (F.mapEquiv τ).hadamardPart n n' = (F.hadamardPart n n').map τ) ∧
    -- (iii)
    type_of% (@finiteType_map_iff K K') ∧
    type_of% (@finiteTypeBlock_map_iff K K') ∧
    -- the consequences
    (∀ (τ' : Qbar ≃+* Qbar) {X : Type} (M : X → X → Qbar),
      SatisfiesCriterion (fun x y => τ' (M x y)) ↔ SatisfiesCriterion M) ∧
    type_of% @satisfiesCriterion_complexEquiv_iff ∧
    type_of% @criterionHolds_iff_of_matrixCode_eq :=
  ⟨fun A => hasNormalForm_map_iff τ A, fun B => hasBipartiteNormalForm_map_iff τ B,
    fun F n => ⟨admissible_mapEquiv_iff τ F n, F.hadamardPart_mapEquiv τ n⟩,
    fun F n n' => ⟨rowAdmissible_mapEquiv_iff τ F n, colAdmissible_mapEquiv_iff τ F n',
      F.hadamardPart_mapEquiv τ n n'⟩,
    @finiteType_map_iff K K', @finiteTypeBlock_map_iff K K',
    fun τ' _ M => satisfiesCriterion_map_iff τ' M,
    @satisfiesCriterion_complexEquiv_iff, @criterionHolds_iff_of_matrixCode_eq⟩

end Invariance

/-! ### Theorem 39.5 -/

/-- **Theorem 39.5 (the two deciders)**: the set of symmetric matrices of algebraic numbers whose
problem is in FP is decidable, by a total computable function on matrix codes, and so is the set
of those whose problem is #P-hard. -/
theorem theorem_39_5_printed :
    (∃ fastTest : MatrixCode → Bool, Computable fastTest ∧
      ∀ (q : ℕ) (P : Presentation q),
        fastTest (matrixCode P) = true ↔ HasPolynomialTimeAlgorithm P) ∧
    (∃ hardTest : MatrixCode → Bool, Computable hardTest ∧
      ∀ (q : ℕ) (P : Presentation q), hardTest (matrixCode P) = true ↔ IsTuringHard P) :=
  ⟨DecidabilityStatement.exists_fast_decider SymPlGH.Assembly.Final.statements.2,
    DecidabilityStatement.exists_hard_decider SymPlGH.Assembly.Final.statements.2⟩

end SymPlGH.Paper.PrintedFirstE
