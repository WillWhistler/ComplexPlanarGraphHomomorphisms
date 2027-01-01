module

public import SymPlGH.Paper.NormalForm.Criterion
public import SymPlGH.Paper.NormalForm.CriterionRun
public import SymPlGH.Paper.NormalForm.CriterionRunBipartite
public import SymPlGH.Paper.BlocksHardClosed

/-!
# Theorem A by its criterion

The problem of a presentation is in FP when every block of the support of its
matrix is an isolated colour or has a normal form whose Hadamard part has
finite type, and `#P`-hard otherwise (`criterionStatement`). The problem is in
FP exactly when every block is (`hasPolynomialTimeAlgorithm_iff_blocks`), and
`#P`-hard when some block is (`isTuringHard_of_block`). A block meeting the
criterion is in FP: an isolated colour by Theorem E, a block in normal form
with a Hadamard part of finite type through its sheet and Theorem C. A block
failing it is `#P`-hard: with no normal form of either kind by Theorem B (1),
with a normal form whose Hadamard parts have infinite type through its sheet
and Theorem C.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ}

/-- A block meeting the criterion is in FP. -/
theorem hasPolynomialTimeAlgorithm_block_of_blockCriterion (P : Presentation q) (x : Fin q)
    (h : BlockCriterion P.denotation.table (supportBlock P.denotation.table x)) :
    HasPolynomialTimeAlgorithm (blockPresentation P x) := by
  rcases h with h | h | ⟨side, zero, h⟩
  · exact hasPolynomialTimeAlgorithm_block_of_isolated P x h
  · exact hasPolynomialTimeAlgorithm_block_of_finiteTypeNormalForm P x h
  · exact hasPolynomialTimeAlgorithm_block_of_finiteTypeBipartiteNormalForm P x side zero h

/-- A block failing the criterion is `#P`-hard, and so is the matrix. -/
theorem isTuringHard_of_not_blockCriterion (P : Presentation q) (x : Fin q)
    (h : ¬ BlockCriterion P.denotation.table (supportBlock P.denotation.table x)) :
    IsTuringHard P := by
  by_cases hf : BlockHasForm P.denotation.table (supportBlock P.denotation.table x)
  · rcases hf with hi | hF | ⟨side, zero, hFb⟩
    · exact absurd (Or.inl hi) h
    · obtain ⟨F⟩ : Nonempty (NormalForm
          (fun a b : supportBlock P.denotation.table x => P.denotation.table a b)) := hF
      obtain ⟨n, hn⟩ := F.exists_admissible
      by_cases ft : SymPlGH.Paper.FiniteType (F.hadamardPart n)
      · exact absurd (Or.inr (Or.inl ⟨F, n, hn, ft⟩)) h
      · exact isTuringHard_of_block P x
          (((F.comap (blockEquiv P x)).fp_and_hard (Q := blockPresentation P x) hn).2 ft)
    · obtain ⟨F⟩ : Nonempty (BipartiteNormalForm
          (fun (a : {a : supportBlock P.denotation.table x // side a = false})
            (b : {b : supportBlock P.denotation.table x // side b = true}) =>
              P.denotation.table a b)) := hFb
      exact isTuringHard_of_block P x
        (isTuringHard_block_of_bipartiteNormalForm P x side zero F
          fun hft => h (Or.inr (Or.inr ⟨side, zero, hft⟩)))
  · exact isTuringHard_of_not_hasForm P x hf

/-- **Theorem A, by its criterion.** If every block of the support of the
matrix of a presentation is an isolated colour or has a normal form whose
Hadamard part has finite type, its problem is in FP; otherwise its problem is
`#P`-hard. -/
theorem criterionStatement : CriterionStatement := by
  intro q P
  refine ⟨fun h => (hasPolynomialTimeAlgorithm_iff_blocks P).2 fun x =>
    hasPolynomialTimeAlgorithm_block_of_blockCriterion P x (h x), fun h => ?_⟩
  unfold CriterionHolds SatisfiesCriterion at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  exact isTuringHard_of_not_blockCriterion P x hx

end SymPlGH.Paper
